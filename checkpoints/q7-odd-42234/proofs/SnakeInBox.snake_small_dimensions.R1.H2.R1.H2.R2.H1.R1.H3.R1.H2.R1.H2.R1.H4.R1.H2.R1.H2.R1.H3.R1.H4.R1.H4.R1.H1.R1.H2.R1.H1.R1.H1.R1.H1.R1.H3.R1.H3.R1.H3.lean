import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 17249018081) (lf 548883) (lf 548883)) (node (lf 1342104577880981547) (lf 16912449553) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 44535120437257) (lf 1585320401323032608)) (node (node (lf 83417800140907063963435012) (lf 3506473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 126456320278586) (lf 1532083) (lf 1532083)) (lf 100949364644900102929465414) (lf 1908841)) (node (node (lf 120409073885339) (lf 3359063) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424628740248) (lf 972895731106496662) (lf 139104127639757)) (node (node (lf 1859751) (lf 57349) (lf 1859751) (lf 1859751)) (lf 140200551833775) (lf 123709890977949) (lf 25233924200))) (node (node (node (lf 92369178460297) (lf 3383707) (lf 92369178460297) (lf 92369178460297)) (node (lf 4094042157) (lf 136349643374616) (lf 4094042157) (lf 4094042157)) (lf 128107668906181) (lf 9445746396616225063072)) (node (node (lf 47832447000599) (lf 3424567) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (lf 12396644407632502292496) (lf 16712016103)) (node (node (lf 12684861595) (lf 3473761) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 136903762026697) (lf 13503584176538450182190)) (node (node (lf 99517413531813) (lf 16643981317) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 9298167940976811278492) (lf 1024107))) (node (node (node (lf 253969) (lf 3293455) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 139649252048936) (lf 1433647) (lf 1433647)) (lf 129207314784459) (lf 130307766132963)) (node (node (lf 1253401) (lf 3391811) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 123159932829786) (lf 3825655861) (lf 3825655861)) (lf 186922681532436) (lf 9150634525732254580904)) (node (node (lf 6375858207) (lf 3391851) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 122610379350171) (lf 140203773485231)) (node (node (lf 15503532199) (lf 15704342535) (lf 15503532199) (lf 15503532199)) (lf 125907840344261) (lf 105785658228184424664121374) (lf 141304224653501))) (node (node (node (lf 1187977) (lf 3522841) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (lf 14027432133) (lf 1612349146718330950)) (node (node (lf 101715094446217) (lf 3457353) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 138553766936676) (lf 3825541145) (lf 3825541145)) (lf 52232641372183) (lf 1071985919098699946)) (node (node (lf 2214830105) (lf 3506553) (lf 2214830105) (lf 2214830105)) (lf 4228341815) (lf 68725987057755) (lf 17248919729)) (node (node (lf 89462576903014139050622984) (lf 14227767313) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687883331) (lf 140202699579599) (lf 141304358756543)))) (node (node (node (node (lf 303109) (lf 3195139) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 92369177608216) (lf 12550774955) (lf 12550774955)) (lf 12101532530700077006856) (lf 141302345490649)) (node (node (lf 117108525703317) (lf 3178801) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387141674337476628) (lf 139650460008506) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 16040730831) (lf 66527500755017)) (node (node (lf 119859250954395) (lf 3490135) (lf 119859250954395) (lf 119859250954395)) (lf 11584834534455803985946) (lf 119311441764553) (lf 15906676909)) (node (node (lf 1351717) (lf 11274616837) (lf 1351717) (lf 1351717)) (lf 1144019321196298398) (lf 139103053766861) (lf 206716307046456))) (node (node (node (lf 368657) (lf 3293449) (lf 368657) (lf 368657)) (node (lf 7315365933) (lf 100066832859176) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443769540) (lf 15772475619)) (node (node (lf 47832447049751) (lf 3391803) (lf 47832447049751) (lf 47832447049751)) (node (lf 1396146674501730326) (lf 128657088397396) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14027432137) (lf 136904835915945)) (node (node (lf 14832378013) (lf 3391845) (lf 14832378013) (lf 14832378013)) (lf 4094124085) (lf 123709622395033) (lf 17114718443)) (node (node (lf 1026919682631073957) (lf 10200743943) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1613893) (lf 53332690034775) (lf 1040475))) (node (node (node (lf 1302673) (lf 3195157) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 116560312827956) (lf 7449485359) (lf 7449485359)) (lf 1679437) (lf 130307766132933)) (node (node (lf 84626873552489231146975240) (lf 3195205) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825655849) (lf 136354072559706) (lf 3825655849) (lf 3825655849)) (lf 117112149942421) (lf 131407546245347)) (node (node (lf 14966595743) (lf 3162479) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 122610245066955) (lf 16040960233)) (node (node (lf 12282355879) (lf 10200743953) (lf 12282355879) (lf 12282355879)) (lf 125358017413317) (lf 140202833862875) (lf 140754468831420))) (node (node (node (lf 1543675923) (lf 3490077) (lf 1543675923) (lf 1543675923)) (node (lf 3288719401) (lf 125356540198966) (lf 3288719401) (lf 3288719401)) (lf 15906480325) (lf 13208364209916567142438)) (node (node (lf 6789122479188201341064) (lf 3195211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107974313) (lf 138553901154406) (lf 101717107974313) (lf 101717107974313)) (lf 188022327394326) (lf 59930565189677)) (node (node (lf 88521357631641) (lf 3309947) (lf 88521357631641) (lf 88521357631641)) (lf 4228309039) (lf 51133398294557) (lf 17248690353)) (node (node (lf 89464347826477860678565896) (lf 14630469649) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 118211393167559) (lf 9371954918370892693662) (lf 140754602934462)))) (node (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 15772016811) (lf 109961363914776) (lf 15772016811) (lf 15772016811)) (lf 119311039013063) (lf 141302345474209)) (node (node (lf 116558702772373) (lf 3375413) (lf 116558702772373) (lf 116558702772373)) (node (lf 103915996995733) (lf 123158724870216) (lf 103915996995733) (lf 103915996995733)) (lf 14966972615) (lf 66527500738601)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (lf 103916399648939) (lf 136904298930391) (lf 139104127590573)) (node (node (lf 55528894341157) (lf 13422362629) (lf 55528894341157) (lf 55528894341157)) (lf 4228358177) (lf 123709890928797) (lf 136904835801273))) (node (node (node (lf 9887797121271134814212) (lf 3244301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218155) (lf 117659019165736) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769480) (lf 59930430971941)) (node (node (lf 100615985504407) (lf 3350935) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 119861129461846) (lf 105015777091735) (lf 105015777091735)) (lf 14430150867) (lf 15638241449)) (node (node (lf 8117414157133615939732) (lf 3539301) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 8265118743802991411352) (lf 16040911055)) (node (node (lf 56628540153895) (lf 12482723847) (lf 56628540153895) (lf 56628540153895)) (lf 55531042021443) (lf 69825498701911) (lf 745531))) (node (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 125356405981236) (lf 7449600047) (lf 7449600047)) (lf 7315529805) (lf 1062977070778040484)) (node (node (lf 10330428900450345598984) (lf 3342661) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279136297) (lf 126458870415456) (lf 66524279136297) (lf 66524279136297)) (lf 121510330671253) (lf 131407411962059)) (node (node (lf 12819095703) (lf 3342703) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 999920078253867210) (lf 17248936169)) (node (node (lf 1035927981531660455) (lf 12080021521) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1630279) (lf 123710025162911) (lf 2089087))) (node (node (node (lf 29138736029715) (lf 3162407) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702697) (lf 138550679928886) (lf 11879702697) (lf 11879702697)) (lf 5436465227) (lf 131407277777063)) (node (node (lf 7969822190145161576584) (lf 3211601) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136901614297257) (lf 139653681234026) (lf 136901614297257) (lf 136901614297257)) (lf 119311441748167) (lf 13429788191944845393964)) (node (node (lf 1008894837821472912) (lf 3441021) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341855) (lf 68725987057741) (lf 1153052362329948336)) (node (node (lf 128105521160357) (lf 15301640209) (lf 128105521160357) (lf 128105521160357)) (lf 117661570236615) (lf 53332690051105) (lf 17249067261)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 123155503644696) (lf 1417261) (lf 1417261)) (lf 128106595147913) (lf 8302034753247350751392)) (node (node (lf 30238247673875) (lf 3506485) (lf 30238247673875) (lf 30238247673875)) (node (lf 846777897163571348) (lf 136352864600136) (lf 846777897163571348) (lf 846777897163571348)) (lf 1712209) (lf 15638257893)) (node (node (lf 6241624093) (lf 3342687) (lf 6241624093) (lf 6241624093)) (lf 105015911276699) (lf 136903762043033) (lf 61030076833871)) (node (node (lf 15369314469) (lf 15033171973) (lf 15369314469) (lf 15369314469)) (lf 1441185969646010416) (lf 139103053717661) (lf 136904768684216))) (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (node (lf 12684992677) (lf 126455112319016) (lf 12684992677) (lf 12684992677)) (lf 12175256455500821782594) (lf 1603340847951945764)) (node (node (lf 100066162573463) (lf 3473729) (lf 100066162573463) (lf 100066162573463)) (node (lf 828762948696850582) (lf 128657222615126) (lf 828762948696850582) (lf 828762948696850582)) (lf 1744981) (lf 16712016073)) (node (node (lf 6375612447) (lf 3457383) (lf 6375612447) (lf 6375612447)) (lf 4094074909) (lf 1794139) (lf 140203773485287)) (node (node (lf 88859811120685952419553286) (lf 14630469639) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 55531042086981) (lf 52232909938767) (lf 8389369917))) (node (node (node (lf 139273) (lf 3408153) (lf 139273) (lf 139273)) (node (lf 11745452199) (lf 138550545711156) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 1892455)) (node (node (lf 119307280507029) (lf 3342663) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120639541) (lf 139653010145376) (lf 8120639541) (lf 8120639541)) (lf 972894631594852500) (lf 1071986469458690250)) (node (node (lf 1318945) (lf 3408249) (lf 1318945) (lf 1318945)) (lf 1135011022429913244) (lf 999919527894007962) (lf 17248936113)) (node (node (lf 57727112241189) (lf 12482723857) (lf 57727112241189) (lf 57727112241189)) (lf 56630151028807) (lf 140202699612375) (lf 69826438225983))) (node (node (node (lf 29139004497941) (lf 3375401) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (lf 5302214727) (lf 1071984270166999206)) (node (node (lf 10404368998033204142098) (lf 3424597) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280857) (lf 122609976631447) (lf 15906726061)) (node (node (lf 1466533) (lf 3359103) (lf 1466533) (lf 1466533)) (lf 105015911309471) (lf 105181121517887267174711324) (lf 1859763)) (node (node (lf 8560081976655523119240) (lf 15704342545) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1646665) (lf 12986944728738600452128) (lf 17249067233))))) (node (node (node (node (node (lf 1161964988953313284) (lf 1157564759124410592) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 11745468587) (lf 16912621692) (lf 11745468587) (lf 11745468587)) (lf 12101532530700077023300) (lf 123710025212121)) (node (node (lf 83418980732527781374738436) (lf 3522857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 128655343566906) (lf 1482805) (lf 1482805)) (lf 14027448523) (lf 66527500755045)) (node (node (lf 120409073901723) (lf 3408215) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424628641944) (lf 999917878962077846) (lf 139104127639725)) (node (node (lf 1466539) (lf 139269) (lf 1466539) (lf 1466539)) (lf 140200551833759) (lf 121510733455565) (lf 206716307046456))) (node (node (node (lf 109961364504713) (lf 3178761) (lf 109961364504713) (lf 109961364504713)) (node (lf 7315267629) (lf 138548666662936) (lf 7315267629) (lf 7315267629)) (lf 128106595131529) (lf 15504023779)) (node (node (lf 30238650327059) (lf 3473719) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307581975) (lf 123159530176596) (lf 34638307581975) (lf 34638307581975)) (lf 14027448525) (lf 15638257865)) (node (node (lf 14832345243) (lf 3490145) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 119311307448473) (lf 13503516619794991923246)) (node (node (lf 125905692598437) (lf 16912449541) (lf 125905692598437) (lf 125905692598437)) (lf 5033730115) (lf 9298154428528259072156) (lf 1024091))) (node (node (node (lf 385041) (lf 3326223) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 100067638165556) (lf 3288719403) (lf 3288719403)) (lf 129207314800843) (lf 128108474425541)) (node (node (lf 18143619768341) (lf 3457347) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813353) (lf 125358956118106) (lf 31339772813353) (lf 31339772813353)) (lf 1531274456545656852) (lf 1925227)) (node (node (lf 10805829787) (lf 3195245) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 121510733439179) (lf 140203773452495)) (node (node (lf 100617059377319) (lf 16643981319) (lf 100617059377319) (lf 100617059377319)) (lf 125908377215173) (lf 105785658223678075989245982) (lf 141304224522429))) (node (node (node (lf 1319057) (lf 3162395) (lf 1319057) (lf 1319057)) (node (lf 16040583343) (lf 117659958689846) (lf 16040583343) (lf 16040583343)) (lf 14832771277) (lf 1612349146718330918)) (node (node (lf 119307280490633) (lf 3490121) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120639529) (lf 139653278580836) (lf 8120639529) (lf 8120639529)) (lf 188022797295686) (lf 1941613)) (node (node (lf 53328528777241) (lf 3539321) (lf 53328528777241) (lf 53328528777241)) (lf 4228341807) (lf 53332555816989) (lf 17248886993)) (node (node (lf 89464347826477860678582308) (lf 14228267092) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687948871) (lf 140202699579551) (lf 140203773386943)))) (node (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 15772000427) (lf 98966247473176) (lf 15772000427) (lf 15772000427)) (lf 114912455614661) (lf 123710025179297)) (node (node (lf 117110136316053) (lf 3211569) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387139475112755220) (lf 116561655005256) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 13893198023) (lf 66527500754985)) (node (node (lf 119859250970779) (lf 3539287) (lf 119859250970779) (lf 119859250970779)) (lf 105016045559987) (lf 136903762043093) (lf 16980484301)) (node (node (lf 29140078370853) (lf 12080021509) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 139103053766813) (lf 141303956185305))) (node (node (node (lf 630801) (lf 3326217) (lf 630801) (lf 630801)) (node (lf 11879686315) (lf 102265856147496) (lf 11879686315) (lf 11879686315)) (lf 7969930299079227113608) (lf 1892579)) (node (node (lf 84022336846697872777953286) (lf 3277117) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437260579666835849238) (lf 136353669906516) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15101206733) (lf 128108608430249)) (node (node (lf 12684861589) (lf 3424613) (lf 12684861589) (lf 12684861589)) (lf 4094124077) (lf 136904298930329) (lf 16040943823)) (node (node (lf 1368103) (lf 11274616839) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 53332690034767) (lf 1040443))) (node (node (node (lf 1433745) (lf 3227925) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 117659824472116) (lf 3154468903) (lf 3154468903)) (lf 5167996997) (lf 128108474179749)) (node (node (lf 10330320810210796666888) (lf 3227973) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825655833) (lf 138553095848026) (lf 3825655833) (lf 3825655833)) (lf 121510599237829) (lf 131407546245323)) (node (node (lf 10671579287) (lf 3211631) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 122610245066907) (lf 17248936173)) (node (node (lf 15503581351) (lf 10201735192) (lf 15503581351) (lf 15503581351)) (lf 125358554284229) (lf 123710025195679) (lf 140754468700348))) (node (node (node (lf 1812127763) (lf 3195173) (lf 1812127763) (lf 1812127763)) (node (lf 3288703017) (lf 126456051843126) (lf 3288703017) (lf 3288703017)) (lf 15906611405) (lf 1612349146650951718)) (node (node (lf 7969714099905612644488) (lf 3342667) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107974297) (lf 139653412798566) (lf 101717107974297) (lf 101717107974297)) (lf 1540282755446259734) (lf 68726792429645)) (node (node (lf 123705863954585) (lf 3375485) (lf 123705863954585) (lf 123705863954585)) (lf 4228309023) (lf 53332555767885) (lf 1153052362330144976)) (node (node (lf 101716705222823) (lf 14630920282) (lf 101716705222823) (lf 101716705222823)) (lf 127007486189767) (lf 9371950412022486253726) (lf 1153061708313116862)))) (node (node (node (node (lf 581639) (lf 3326211) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 116558433779736) (lf 129205167055019) (lf 129205167055019)) (lf 128107132035271) (lf 123709622460577)) (node (node (lf 116560313385109) (lf 3391797) (lf 116560313385109) (lf 116560313385109)) (node (lf 103916265447573) (lf 125357748158536) (lf 103916265447573) (lf 103916265447573)) (lf 16040714439) (lf 57731139051561)) (node (node (lf 6241394717) (lf 3211615) (lf 6241394717) (lf 6241394717)) (lf 103916399648923) (lf 123709622509721) (lf 9298226494919463764140)) (node (node (lf 10773132750418941878276) (lf 14227767301) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 4228259873) (lf 139103322218701) (lf 140754200363224))) (node (node (node (lf 1286289) (lf 3260685) (lf 1286289) (lf 1286289)) (node (lf 11879686309) (lf 119858042454056) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443753096) (lf 57731139018789)) (node (node (lf 118208171548823) (lf 3375425) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (lf 14698586323) (lf 136904835899593)) (node (node (lf 1302559) (lf 3359079) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 9150593986187843240088) (lf 16040911023)) (node (node (lf 56628540203047) (lf 13422362631) (lf 56628540203047) (lf 56628540203047)) (lf 46734412161093) (lf 53332690001951) (lf 13946306041454304903226))) (node (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (lf 6241755205) (lf 1044961022799544484)) (node (node (lf 10330428900450345582600) (lf 3211591) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279136281) (lf 128657893703776) (lf 66524279136281) (lf 66524279136281)) (lf 990910679573217476) (lf 131407411962027)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 999920078253867162) (lf 16040927441)) (node (node (lf 1384489) (lf 12080783412) (lf 1384489) (lf 1384489)) (lf 47833655337027) (lf 140202833862863) (lf 8523735135))) (node (node (node (lf 46730922074131) (lf 3211559) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686313) (lf 139650191573046) (lf 11879686313) (lf 11879686313)) (lf 5436465223) (lf 128108608413863)) (node (node (lf 7969822190145161560200) (lf 3342673) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136901614297241) (lf 138555109113976) (lf 136901614297241) (lf 136901614297241)) (lf 119311441748119) (lf 15906726117)) (node (node (lf 1008894837687255184) (lf 3473789) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 69823216672815) (lf 68725987057693) (lf 1153052362061512880)) (node (node (lf 128105521225897) (lf 15302008932) (lf 128105521225897) (lf 128105521225897)) (lf 126457663258823) (lf 53332689952801) (lf 141304359002337)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703019) (lf 125354526933016) (lf 3288703019) (lf 3288703019)) (lf 119311039013061) (lf 9445746397716005191840)) (node (node (lf 47830433718291) (lf 3522869) (lf 47830433718291) (lf 47830433718291)) (node (lf 828761849185206420) (lf 138551887888456) (lf 828761849185206420) (lf 828761849185206420)) (lf 53331750412361) (lf 136904835916005)) (node (node (lf 85837127663781805736280084) (lf 3375457) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 123709622493385) (lf 61030076833839)) (node (node (lf 12148121765) (lf 15301640197) (lf 12148121765) (lf 12148121765)) (lf 1441185969646010400) (lf 9298167940976811344076) (lf 1153058409375531192))) (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (node (lf 15906218149) (lf 128654135607336) (lf 15906218149) (lf 15906218149)) (lf 12175328519692063703115) (lf 1603338648727093284)) (node (node (lf 117658348617879) (lf 3506497) (lf 117658348617879) (lf 117658348617879)) (node (lf 855785096552431766) (lf 136353804124246) (lf 855785096552431766) (lf 855785096552431766)) (lf 51132995510293) (lf 16712016041)) (node (node (lf 2080595991) (lf 3506535) (lf 2080595991) (lf 2080595991)) (lf 8389107765) (lf 12765570287955624935450) (lf 131407411994831)) (node (node (lf 10847144912193109417990) (lf 15033171975) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 97926090784102505085681668) (lf 69825364451415) (lf 68726792364093))) (node (node (node (lf 270353) (lf 3424537) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 139650057355316) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 61029942616103)) (node (node (lf 101715631349911) (lf 3375433) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339638497305) (lf 126459138850916) (lf 31339638497305) (lf 31339638497305)) (lf 990909030104334484) (lf 1071986469458690218)) (node (node (lf 2214846489) (lf 3424633) (lf 2214846489) (lf 2214846489)) (lf 1135011022429847708) (lf 1810525) (lf 17248919785)) (node (node (lf 26940786663433) (lf 12483436602) (lf 26940786663433) (lf 26940786663433)) (lf 56630687899719) (lf 122610245099679) (lf 1720444884026638398))) (node (node (node (lf 46731190542357) (lf 3408169) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 119859250413626) (lf 1482931) (lf 1482931)) (lf 6375989319) (lf 1044962122311188646)) (node (node (lf 10404369013426501156891) (lf 3473749) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614182553) (lf 122609976533143) (lf 139104127639781)) (node (node (lf 1859749) (lf 3383707) (lf 1859749) (lf 1859749)) (lf 140200551866551) (lf 123709890978005) (lf 1728691)) (node (node (lf 8560118005452542083208) (lf 15704662122) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453701) (lf 1585320401457348640) (lf 17249050873))))) (node (node (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 102816082665643) (lf 17046683665) (lf 102816082665643) (lf 102816082665643)) (lf 12101532526851584983048) (lf 141302345490653)) (node (node (lf 83418980840616371454885892) (lf 3162411) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 136351925076026) (lf 33538661720085) (lf 33538661720085)) (lf 14027448519) (lf 57731273498697)) (node (node (lf 102265185861787) (lf 3424599) (lf 102265185861787) (lf 102265185861787)) (lf 1116994424494424216) (lf 999917328870719638) (lf 16980484325)) (node (node (lf 1859755) (lf 1187845) (lf 1859755) (lf 1859755)) (lf 860289795624386718) (lf 139103053766869) (lf 25233924152))) (node (node (node (lf 109962438246537) (lf 3211529) (lf 109962438246537) (lf 109962438246537)) (node (lf 4094009381) (lf 139648178307096) (lf 4094009381) (lf 4094009381)) (lf 128107668971721) (lf 15772459235)) (node (node (lf 47830836371475) (lf 3506487) (lf 47830836371475) (lf 47830836371475)) (node (lf 1396149973103861798) (lf 125358553464916) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027448521) (lf 15638257833)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 136903762026649) (lf 13503584176538449985582)) (node (node (lf 125906229469349) (lf 17046683653) (lf 125906229469349) (lf 125906229469349)) (lf 5033746499) (lf 9298167940976408625308) (lf 1024059))) (node (node (node (lf 647185) (lf 3522835) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 102266661453876) (lf 3288719399) (lf 3288719399)) (lf 119860593524939) (lf 130307497681093)) (node (node (lf 13745439023113) (lf 3490115) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 126458467762266) (lf 31339772813337) (lf 31339772813337)) (lf 119311307530389) (lf 7449976939)) (node (node (lf 10805829783) (lf 3309933) (lf 10805829783) (lf 10805829783)) (lf 95509714816837451367415836) (lf 121510733439131) (lf 140203773452463)) (node (node (lf 127005338443943) (lf 16912449543) (lf 127005338443943) (lf 127005338443943)) (lf 125908377247941) (lf 123710025195735) (lf 139104127525053))) (node (node (node (lf 1450129) (lf 3195163) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715651750) (lf 119858981978166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906513101) (lf 13208364209916567142438)) (node (node (lf 119309428007061) (lf 3539273) (lf 119309428007061) (lf 119309428007061)) (node (lf 8120639513) (lf 128658296356966) (lf 8120639513) (lf 8120639513)) (lf 1540282755446259734) (lf 68726792478821)) (node (node (lf 6509830173) (lf 3187075) (lf 6509830173) (lf 6509830173)) (lf 4228341791) (lf 51133398294605) (lf 17248886961)) (node (node (lf 89464347826474012186542088) (lf 14362001425) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 98530627489893313900199942) (lf 8265145767599913156766) (lf 140754603065566)))) (node (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 100065759117336) (lf 129205167038635) (lf 129205167038635)) (lf 119310502125765) (lf 123709890961617)) (node (node (lf 117110136348821) (lf 3260721) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464596172608667668) (lf 117661166649416) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966972619) (lf 57731273269289)) (node (node (lf 1286173) (lf 3391835) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 119311441764505) (lf 16980484269)) (node (node (lf 55528357437477) (lf 12214255621) (lf 55528357437477) (lf 55528357437477)) (lf 1144019320927797406) (lf 123709890928845) (lf 141303956185273))) (node (node (node (lf 630813) (lf 3178765) (lf 630813) (lf 630813)) (node (lf 11611234469) (lf 109962437656616) (lf 11611234469) (lf 11611234469)) (lf 8560226109437932765320) (lf 1925347)) (node (node (lf 84023517438318590189256710) (lf 3244351) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 138552693194836) (lf 105015777091763) (lf 105015777091763)) (lf 15101206729) (lf 16712016101)) (node (node (lf 14832345237) (lf 3457381) (lf 14832345237) (lf 14832345237)) (lf 4094124061) (lf 136903761928345) (lf 16040943791)) (node (node (lf 30239724216359) (lf 12080021511) (lf 30239724216359) (lf 30239724216359)) (lf 55530236715075) (lf 69825498701915) (lf 876635))) (node (node (node (lf 1695889) (lf 3277077) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 119858847760436) (lf 4228243495) (lf 4228243495)) (lf 5436448837) (lf 130307497435301)) (node (node (lf 10330428900450345598996) (lf 3260741) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639543) (lf 139652607492186) (lf 8120639543) (lf 8120639543)) (lf 121510599237781) (lf 130307900334251)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 122610245001371) (lf 16040960209)) (node (node (lf 15503646887) (lf 11274616849) (lf 15503646887) (lf 15503646887)) (lf 125358554316997) (lf 123710025162959) (lf 139104060407996))) (node (node (node (lf 1234000593027235859) (lf 3227941) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11215841098488869093392) (lf 128655075131446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8707854109071898132676) (lf 128108608643271)) (node (node (lf 7969822190145161576596) (lf 3440975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614297269) (lf 136355146301546) (lf 136901614297269) (lf 136901614297269)) (lf 1540282755446259734) (lf 68726792429613)) (node (node (lf 725166411895472272) (lf 3391869) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341879) (lf 68725987057749) (lf 1153052362330144944)) (node (node (lf 101716705222821) (lf 15033171985) (lf 101716705222821) (lf 101716705222821)) (lf 127008023060679) (lf 1843297) (lf 140203706269886)))) (node (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 15772115115) (lf 117657945423896) (lf 15772115115) (lf 15772115115)) (lf 128107668906183) (lf 141302345441441)) (node (node (lf 116560313417877) (lf 3424565) (lf 116560313417877) (lf 116560313417877)) (node (lf 103915996881045) (lf 126457259802696) (lf 103915996881045) (lf 103915996881045)) (lf 16040845519) (lf 66527500509225)) (node (node (lf 4093878293) (lf 3277151) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 136903762043081) (lf 1957999)) (node (node (lf 11611218085) (lf 14362001413) (lf 11611218085) (lf 11611218085)) (lf 4094042145) (lf 139103322218653) (lf 140754200363192))) (node (node (node (lf 1417361) (lf 3293453) (lf 1417361) (lf 1417361)) (node (lf 12685025453) (lf 123156577386536) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 59930162274341)) (node (node (lf 118209782161559) (lf 3408193) (lf 118209782161559) (lf 118209782161559)) (node (lf 855785096552530086) (lf 125358687682646) (lf 855785096552530086) (lf 855785096552530086)) (lf 14698602707) (lf 136904835899561)) (node (node (lf 2214846487) (lf 3408231) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 9150593986187843141784) (lf 17114718415)) (node (node (lf 10846928735012546469894) (lf 14227767303) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 55530505183301) (lf 69825498701903) (lf 2072701))) (node (node (node (lf 113261375897744) (lf 3277079) (lf 113261375897744) (lf 113261375897744)) (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 1062975421309026468)) (node (node (lf 88520954929301) (lf 3227975) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825639465) (lf 136354475212896) (lf 3825639465) (lf 3825639465)) (lf 8117540287063797563540) (lf 131407411765419)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 851282596235411612) (lf 999920078253801626) (lf 16040927409)) (node (node (lf 26940786663461) (lf 12214255633) (lf 26940786663461) (lf 26940786663461)) (lf 56629748359235) (lf 140202833862815) (lf 8523735103))) (node (node (node (lf 46731190509587) (lf 3227943) (lf 46731190509587) (lf 46731190509587)) (node (lf 797232803100295312) (lf 109963645616186) (lf 797232803100295312) (lf 797232803100295312)) (lf 6376005711) (lf 131407143526599)) (node (node (lf 1269787) (lf 3375445) (lf 1269787) (lf 1269787)) (node (lf 101716973658265) (lf 139654620758136) (lf 101716973658265) (lf 101716973658265)) (lf 122610110881991) (lf 16980484331)) (node (node (lf 1368229) (lf 3506557) (lf 1368229) (lf 1368229)) (lf 96114251522628260181950494) (lf 68725718556701) (lf 1153051262549885104)) (node (node (lf 6789194545579406164104) (lf 15435874321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 126458200129735) (lf 53332555735073) (lf 17249067257)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094009387) (lf 126454038577176) (lf 4094009387) (lf 4094009387)) (lf 128107132035269) (lf 9445746397716005126304)) (node (node (lf 30238650343447) (lf 3359031) (lf 30238650343447) (lf 30238650343447)) (node (lf 846776247694688404) (lf 139651399532616) (lf 846776247694688404) (lf 846776247694688404)) (lf 53331750395977) (lf 128108608659657)) (node (node (lf 10805813403) (lf 3408225) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 136904298930389) (lf 69826438291535)) (node (node (lf 15369347237) (lf 15435874309) (lf 15369347237) (lf 15369347237)) (lf 1441185969377509408) (lf 8265136760400524181660) (lf 1153058409375531192))) (node (node (node (lf 1679533) (lf 3244303) (lf 1679533) (lf 1679533)) (node (lf 15906349229) (lf 136350717116456) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 1603340847750348836)) (node (node (lf 117659959230615) (lf 3522881) (lf 117659959230615) (lf 117659959230615)) (node (lf 855784546461073558) (lf 138552827412566) (lf 855784546461073558) (lf 855784546461073558)) (lf 186923151433796) (lf 15638012073)) (node (node (lf 4228112407) (lf 3539303) (lf 4228112407) (lf 4228112407)) (lf 8389107757) (lf 122610379350227) (lf 131407411994799)) (node (node (lf 11745435815) (lf 15301640199) (lf 11745435815) (lf 11745435815)) (lf 97926681079912863791333380) (lf 69825364418639) (lf 1711436585126035516))) (node (node (node (lf 401425) (lf 3473689) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (lf 14832738507) (lf 57731273252903)) (node (node (lf 119307280507017) (lf 3408201) (lf 119307280507017) (lf 119307280507017)) (node (lf 66524279119913) (lf 128658162139236) (lf 66524279119913) (lf 66524279119913)) (lf 990910679573102740) (lf 1071986469458493610)) (node (node (lf 53328528793625) (lf 3449251) (lf 53328528793625) (lf 53328528793625)) (lf 1135011022027194524) (lf 53332555817045) (lf 15906709713)) (node (node (lf 26940786647049) (lf 13422362641) (lf 26940786647049) (lf 26940786647049)) (lf 47834057990211) (lf 140202699612367) (lf 141304358887647))) (node (node (node (lf 46732801155093) (lf 3424553) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 123157785346106) (lf 12550856883) (lf 12550856883)) (lf 7449731143) (lf 1071984270166769830)) (node (node (lf 102815008792731) (lf 3490133) (lf 102815008792731) (lf 102815008792731)) (lf 833265998702641304) (lf 999917878962176198) (lf 130307900350669)) (node (node (lf 1400999) (lf 3441023) (lf 1400999) (lf 1400999)) (lf 140200551866543) (lf 123709890977997) (lf 15168323762)) (node (node (lf 8560118009301034123400) (lf 16643981329) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 40136939708425) (lf 12986944728738600452128) (lf 141304224751841))))) (node (node (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 129204361732267) (lf 17046839422) (lf 129204361732267) (lf 129204361732267)) (lf 12101532530700077023240) (lf 123710025179345)) (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387141674337476644) (lf 138550948364346) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14966989007) (lf 57731273498665)) (node (node (lf 119857371906203) (lf 3473751) (lf 119857371906203) (lf 119857371906203)) (lf 1531963) (lf 123709622509781) (lf 15906676941)) (node (node (lf 1017911383730471076) (lf 10200743941) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 1144019321196298414) (lf 121510733455517) (lf 206716307046456))) (node (node (node (lf 237585) (lf 3227913) (lf 237585) (lf 237585)) (node (lf 7315234853) (lf 98967321215016) (lf 7315234853) (lf 7315234853)) (lf 119311039013001) (lf 1876195)) (node (node (lf 47832446984211) (lf 3522871) (lf 47832446984211) (lf 47832446984211)) (node (lf 1396149973103861782) (lf 126458065109076) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15101206735) (lf 136904835915977)) (node (node (lf 12684894365) (lf 3375461) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 136904298930377) (lf 16040943847)) (node (node (lf 125906229502117) (lf 1187847) (lf 125906229502117) (lf 125906229502117)) (lf 1450199766641705027) (lf 1826911) (lf 1040491))) (node (node (node (lf 9961593105864873607174) (lf 3178773) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228259887) (lf 109963242962996) (lf 4228259887) (lf 4228259887)) (lf 128656686547147) (lf 125909316706469)) (node (node (lf 18143619768329) (lf 3178821) (lf 18143619768329) (lf 18143619768329)) (node (lf 66524279136309) (lf 128657491050586) (lf 66524279136309) (lf 66524279136309)) (lf 121510330785941) (lf 13355938164705535279146)) (node (node (lf 12819112095) (lf 3342701) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 121510733373595) (lf 9372022478413690945710)) (node (node (lf 127005875314855) (lf 17046683655) (lf 127005875314855) (lf 127005875314855)) (lf 116561924391109) (lf 123710025195727) (lf 140754468831452))) (node (node (node (lf 1712273) (lf 3277083) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 123157516910646) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 1612345848116068390)) (node (node (lf 119309428072601) (lf 3162443) (lf 119309428072601) (lf 119309428072601)) (node (lf 66524279021593) (lf 136354877866086) (lf 66524279021593) (lf 66524279021593)) (lf 188022797295638) (lf 59930565189709)) (node (node (lf 6509830169) (lf 3219847) (lf 6509830169) (lf 6509830169)) (lf 8523341883) (lf 68725718605909) (lf 15638077617)) (node (node (lf 89464347826477860678582280) (lf 14362484822) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 98531217785703672605851654) (lf 9371954918371161129118) (lf 140754603065534)))) (node (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 102264782405656) (lf 12550791339) (lf 12550791339)) (lf 128106595147973) (lf 123709890961569)) (node (node (lf 98966516727957) (lf 3309873) (lf 98966516727957) (lf 98966516727957)) (node (lf 103916265447603) (lf 119860189937736) (lf 103916265447603) (lf 103916265447603)) (lf 16040714443) (lf 66527500738633)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 123709622509769) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 12482723845) (lf 55528894308389) (lf 55528894308389)) (lf 4228358193) (lf 139103322218709) (lf 141303956054201))) (node (node (node (lf 630829) (lf 3195149) (lf 630829) (lf 630829)) (node (lf 12684992683) (lf 116559507521576) (lf 12684992683) (lf 12684992683)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 84023517546408279781031942) (lf 3309887) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 139652204838996) (lf 105015777091751) (lf 105015777091751)) (lf 8265082710607389065360) (lf 15638241481)) (node (node (lf 14832607389) (lf 3506533) (lf 14832607389) (lf 14832607389)) (lf 8389107771) (lf 9150593986187843240136) (lf 17114718439)) (node (node (lf 56628003282983) (lf 12214255623) (lf 56628003282983) (lf 56628003282983)) (lf 46734412128323) (lf 53332690001999) (lf 876603))) (node (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 123157382692916) (lf 7449468967) (lf 7449468967)) (lf 6241787981) (lf 1062977070778040516)) (node (node (lf 10330428896601853558792) (lf 3293509) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 125359358771296) (lf 31339772715033) (lf 31339772715033)) (lf 119311307415701) (lf 130307900137643)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 120410684874907) (lf 16040960177)) (node (node (lf 127005875364007) (lf 11275477032) (lf 127005875364007) (lf 127005875364007)) (lf 1026937276964864197) (lf 140202833862871) (lf 1153060608667254972))) (node (node (node (lf 1220629) (lf 3309861) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 136351656640566) (lf 11879702701) (lf 11879702701)) (lf 1695823) (lf 131407277777095)) (node (node (lf 7969822186296669536392) (lf 3178833) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107875993) (lf 138554169589866) (lf 101717107875993) (lf 101717107875993)) (lf 122610110882003) (lf 13429720636300764741676)) (node (node (lf 1008894837821505680) (lf 3416479) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341871) (lf 53332555767837) (lf 1071986469257216176)) (node (node (lf 128104984289445) (lf 15033573472) (lf 128104984289445) (lf 128104984289445)) (lf 127008023109831) (lf 53332690051153) (lf 141304359002361)))) (node (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 119856968712216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119310502125705) (lf 9445746397716005191888)) (node (node (lf 1237015) (lf 3473717) (lf 1237015) (lf 1237015)) (node (lf 846777897163571364) (lf 128656283091016) (lf 846777897163571364) (lf 846777897163571364)) (lf 8781650092566125297862) (lf 13282196222757233557544)) (node (node (lf 6241361941) (lf 3318163) (lf 6241361941) (lf 6241361941)) (lf 105015911276715) (lf 119311441666201) (lf 69826438324327)) (node (node (lf 12148088997) (lf 14630469637) (lf 12148088997) (lf 12148088997)) (lf 11806195463340117327904) (lf 139103053717709) (lf 140754200232120))) (node (node (node (lf 1679505) (lf 3326221) (lf 1679505) (lf 1679505)) (node (lf 15906250925) (lf 125355600674856) (lf 15906250925) (lf 15906250925)) (lf 58829040083011) (lf 1603340847951945796)) (node (node (lf 118209782210711) (lf 3440961) (lf 118209782210711) (lf 118209782210711)) (node (lf 855785096552530070) (lf 126458199326806) (lf 855785096552530070) (lf 855785096552530070)) (lf 119861130461395) (lf 128108474212521)) (node (node (lf 4228128799) (lf 3424615) (lf 4228128799) (lf 4228128799)) (lf 4094074925) (lf 9150593986187708924056) (lf 17114718383)) (node (node (lf 10847144907794660253702) (lf 14362001415) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 55531042054213) (lf 69825498701855) (lf 8389501021))) (node (node (node (lf 1187857) (lf 3375385) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 136351522422836) (lf 16040468655) (lf 16040468655)) (lf 7315628109) (lf 1062977070777794724)) (node (node (lf 101715094462613) (lf 3260743) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 138553498501216) (lf 3825639449) (lf 3825639449)) (lf 990910679573217428) (lf 129207851638955)) (node (node (lf 8191210140627843104918) (lf 3375481) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429913260) (lf 990912328639266970) (lf 17248936145)) (node (node (lf 22542605918217) (lf 12215001142) (lf 22542605918217) (lf 22542605918217)) (lf 47834058006599) (lf 122610245099727) (lf 8523604031))) (node (node (node (lf 46732801122323) (lf 3309863) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (lf 7449747535) (lf 1071984270166999238)) (node (node (lf 10404224882845128286226) (lf 3391829) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136901614280873) (lf 139654889193596) (lf 136901614280873) (lf 136901614280873)) (lf 122610110881943) (lf 15906726093)) (node (node (lf 1400997) (lf 3539325) (lf 1400997) (lf 1400997)) (lf 105015911309487) (lf 105181121531399715726917660) (lf 1859795)) (node (node (lf 8560118009301034123428) (lf 15436226662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 126458200178887) (lf 1585320401457348688) (lf 141304358969569)))) (node (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703013) (lf 128653061865496) (lf 3288703013) (lf 3288703013)) (lf 114912455598217) (lf 9445746397715736690848)) (node (node (lf 47830836387863) (lf 3408183) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163456660) (lf 117661971955796) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396576851988690042896) (lf 128108608659625)) (node (node (lf 10537361557) (lf 3440993) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 123709622493337) (lf 69826438291503)) (node (node (lf 15369412773) (lf 15704342533) (lf 15369412773) (lf 15369412773)) (lf 1441184869865881632) (lf 9298167940976811344028) (lf 1040509))) (node (node (node (lf 112161730035856) (lf 3260687) (lf 112161730035856) (lf 112161730035856)) (node (lf 8707709976289488486564) (lf 138549740404776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509478091) (lf 13134568226422339960868)) (node (node (lf 117659959279767) (lf 3547567) (lf 117659959279767) (lf 117659959279767)) (node (lf 1515577) (lf 139652339056726) (lf 1515577) (lf 1515577)) (lf 186923151433748) (lf 136904835670185)) (node (node (lf 6375596055) (lf 3309929) (lf 6375596055) (lf 6375596055)) (lf 8389107741) (lf 122610379350219) (lf 140203773485263)) (node (node (lf 12282306727) (lf 15435874311) (lf 12282306727) (lf 12282306727)) (lf 117111747322053) (lf 69825364418591) (lf 141304224653533))) (node (node (node (lf 663569) (lf 3490073) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (lf 15906480331) (lf 61029808136231)) (node (node (lf 119309428007063) (lf 3424585) (lf 119309428007063) (lf 119309428007063)) (node (lf 66524279119897) (lf 136354743648356) (lf 66524279119897) (lf 66524279119897)) (lf 1761367) (lf 1062978719843958954)) (node (node (lf 6509830175) (lf 3473785) (lf 6509830175) (lf 6509830175)) (lf 1564735) (lf 53332555817037) (lf 17248919761)) (node (node (lf 57727112224777) (lf 13422960712) (lf 57727112224777) (lf 57727112224777)) (lf 56630151012419) (lf 140202699612319) (lf 141304358887615))) (node (node (node (lf 46732801187861) (lf 3457321) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499315) (lf 125356808634426) (lf 1499315) (lf 1499315)) (lf 7449862223) (lf 1071983720075411622)) (node (node (lf 120407194837147) (lf 3539285) (lf 120407194837147) (lf 120407194837147)) (lf 1116994424628740264) (lf 999917878962176150) (lf 130307900350637)) (node (node (lf 1466535) (lf 3506559) (lf 1466535) (lf 1466535)) (lf 140200551866527) (lf 139103322218715) (lf 2039929)) (node (node (lf 8560118009301034107016) (lf 16644186232) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 57729796874309) (lf 1585320401457250336) (lf 17249050849))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2c18f4c4d84fa0ada625c1e5131131260058009000e00145d482ed0f2e1e5428e85270d02264c4c884c111ee205c43d88dd03ca311e202898907b6071c4ce4c458e6a129c3b84c438ba62dda620c6ad0f2530fe2608992987b09dc17682b69877225c0f28c39903621fa61bc711007d30d639787e698672564618c96f12d930be2858798985b142c3cb44138a221fdc2e7861f0a0612143c9841307e530ae0058007098130a63508792984f12c42804c258a2a1e4a611cb231121308635d8bf2983f12c428385cf09fd3076004800518372ec40f24bd997b221fa5f1c68317c53066152898393062272608c4b31821305e6048286982b262c609c28b181330244494c118af6154a607c81f1135303639787e49817178c39b80549813205c4ac8784980f1e1c602c95912de224c1454c0384ee0ba415c4c01903a23f25ffc4c117fb24b44a988fa97f70a2c5fcc8fd17ef249444c4bf592de23da5f9c2f70f312fc65ad889697df14445d34beb97d62fb60b3899897d712c428384ff0b9e17144d287a9132d2ece5d9840497d325ec4bc4be78cc22f965cf895697c7002c004863b17c32dcc3c34bdf8bb214125eec3d90cc12f6e4708bd992a6257a5ebc7f70ffa26945eac79f13452f4e4c787a513452f464bc8983904226064ab87848377260c4c08047037620f443ac95510e92f3e3568794979b0024003828a976b0fb45da4bb1976221fa5e5c3c308652f2634d8792978f25845e2c405178720744714bc18df61f225dfc7fb0f252ef61f184e308fe19825ddc3ed0cf52ee641e88d592aa23522dcc5b907c6138a5dbc3d10cc12ed625885090a012ece4708bb19036257c3c34baf9042255c3c34bad8e5e1dca5d5c78716e32dc44494ba5801600145d24ba984ee0bb415c4ba790021e4a5d2c40508e610225d1c335050d2e8616181b10516199c4488b9f92f624ca5cec467007d2e6e1db863a97331fdc2958796970f11745c34b978962142c27f4243848608025cac6530ca211a4384803e9727194c3288469078d2e0e2498b8297231d142498054971f08543704b8d83821aa433d4b8b8e4e1b825c1c26300a92de63fa87e48fbf117c118803e81fb03f456987a10f4e2b5c56c8b7916322e0c3ef8b7901fa2b4c3d38ad90f422b5c3d68ac113de0d3c1a6803f1716155421e8b7f0fd92e2e07e8ad30f422b5c5c187df0f4e2b6418787f10fd52e261078324970703f456987a115ae1e9c56c89ef0f5a2b043ef8b4f06fa2d723efc0fd15a61e9c56c87df13de1eb45608737169d1f7e5bc80fd15a61e9c56c87a115ae1eb456089ef17061f7c5bf848f0aaa0c3c3e54b8788be1f1a5c2c77b0626154a5c1c0fd15a61e9c56c87a116fa2b5a5c0c20506412dfe1bf837d00a92de61408b7896fb1fc43f44b7981fa2b4c3d08ad70f5a2b042c489ef0b1600fc1a687a715b22de418e8231167d2de607e8ad30f5a2b044f787a715b20dfc1be8055169e2de25bdc6270ef92de63d08ad70f4e2b645bbc7f116eb1cd43f24b7392522dc64b7895896df02a40538b6696db0a943318b6b91462da64a9893896cf06cc588cb1100052d9603784be96c70dfc2f187ec96c301bc1454b5f8fe21f925aec7f10fcd03f610a80fc96b7206c4964b5981420a9a5abc3b709792d560d882a496a7139c25f8b2996522402366c6cd0ef92d4637a86d8969f177c2ee8054969b205c4498288969318a43be4b318e521f9a597c4bd1653208447a443f8006064459440fd93de03f459787770ef20c8c21f8b3115b21e7c3d48ad715820d3c1a68557166b162401f4b31887e03f4597877906460c943bb89ef06fe0df459880550dba2d2c56b87a3158217742ac443f81fa2cbc3bc8323064a27bc59a8ad906fe0df402a843f08862d22597c0fd168227bc5978ad9169e2cc437086db01fa2d2c56b87a31582110c02a837d16992d3e5978ad901fa0dfc5a6c28106492d2e1a78b1696932b043d18ad7069e0d3401f4b2f81fa27bc3cf87a915ae2b045978b3516830a041914b358f3e2b5c1a78b34965f1b7c58b834f0b160c8c3bd855681fb27bc07e8121165e040c3168b3916622b643cf8b3515ae2c5c5994b398db61b8411e845f007d2cbe07e812113de2b0459c87a3165d2cfe3f887c881fb27bc31680fd02060404140831d167e1b6c3708b1708862b5c02a879f16812d1e37a86da81fb03f4083812315821e8c56b8b458dea1f3207ecac10f462b5c3d48ad90c5a27bc07e8b1716792d0e12f818696830df456c4b3f829a27bc13180550e7e123c56c8b330f3e1ea456b8ac102022c5a59ccac10f462b5c59989ef02420d3401f845d16712cf639486da967706ac0c4818696732b043d18ad70f522b6459bc7f10f8d2cd64f7879f0f522b5c560834d088200fa599c62d0dbd2cc63a0873f00a920ee41d880b8062202c4174b2f962e2b5a596c80500052cae0018b29806220144b2882c964f0a94592c957164725ec44e4b1d963a20e2590c70d007d2c7e385803e963b25944774b1b90420f6c499866096331fc43e54b178e061c0401f4b15888617742a84b1387da13f2588c0471012259c41d4b0f9076011a586c81912e12c2e0e0867a961302d42804b0787da2c160e3867a9607022c26c4b0181160a6a57fc2e314512bf615f829715f70b3416c8a4295f3047c0828049007d) (q (ReplayFast.packedGroup 6 0x34f60b380d08ccb019c03280610a16149435d89e713961dcc0fc81ff07b61c540d582bf05e219944eb89390142206c45182a89a771964033806500c2013435e877303f210b40ff871503560f4415f8665126620844ab878713fe14541fb4d398e2a34de0d586629a6b0b6419482869a671c545ae4bad80ce01943f88bac9a631d1c3b84d2f905a00c2696c2bf0f0d34ae2ec89e69a53019c03286e30eea1cbc340866113ed34662d385ad1a31349e16f87849a4b07f40e389d69a4714b44e58d2180fa12fa68fc68f076e18da68eccd30c6d346e3fc8a069a3315444f54b2d900e2cb268bc3db09c5345668789609a271b8c3ba4d1180ca33aa687cc01097d343640c895b0f09342e03e82889a130edc683c63717fa12f2682cbf10c71239e4b288e686b3116c1e6435786b200e41ab4d038966154a680c7cb0f9216645904c938956324a67fc1c703f933f63998cfb839619e267ccb87088933161f78cc499ef11ac01f85950e2533d623383c699e733cc5488511151933ce28a8527156533c623383cc99df1ccc3b94ced8e5e27da675c035006e019c389877499d32a743498ae299cf1c144f94ce58c46194a671c2db002e034a670cabf0a162aba66fccdf152a1a4c51c4cdf8d0a1a1c5164cdd896a15642a8858b02092cd62c58b3499b70fac33b4cd9895a1882613c50d184d335e351867899ab0b643c24cd396e61e02668c2cd0f09333e4ac8780999b06fc15c4ccb92fa332662c8780998f254c4704cc58e6219da661c6a50cf133060d5867e997f30fc6154cbd839a0ae265dc5a90bf532e63978678996f06ac1524c9997ea256261fc8fd0f0620744b04c15847200fa4ccc1bb130e268460a82bf19321e544cc8796982b26840dd8987193200240038c3f133232d44c5828b1126205c3cb887b05e60bec4c68c15131132d617c8796987f002c00480071966262c1458899103a1e4c47e8c3e99670be43ca4c3f8a4a30fa64cc9a10fea3262658cbf5098526662928999132532be410890109c532b65e2866699471ca45bc4c15801200143408c1498a71ae43cc4c5192f6249a482c95d1209312659484e2988f25ec4804999985623ec40d892d1331305662981e497d708e414d4bc5973e249a4ccc6810d5a2f120ddc1bb13420b944cc4bc5992e266a4cccbc5014226340dd89a1012e00240038c150f0a311c4d280c1130a001c002895912c2205c40e88f710be30ac069899302ce26645f58c5107060dec1c089a300aa263c3f985d30f5e1f9439f899e988f002400387ab0f3e1ea43d3898f1346265c4cf8c15001600241a5878512b2205c47b89291856264c2c287cd0dc61bec31e899a983b0694358865098271c341a887c8963f0d4c1a88b1e97db0f6c3304beb84ee261415b82bd05d206ac4c48021183a1a5434886811322266c28d84ad17952f5e312877c978b06ec4d082e5132a06ec4d0809717892f4e2c287cc978b1e140058007000a25644b08817103a23dc42f84c101a62fac4c94ba58012001c60948e3834a1ac4312887f8de61942421c919102b011c40a88428377025c65180a1013e263443f898b05ae263443f898b11c600240038005051606ec4498899102e207442c88fd01a630ac4c9851d17d921fe4718bc5175206ac00380051892266443f881b10ba32aa43fc87f11c2311a471c009000e00145e9898b05ae0a2c449881710b2034c0b38bd6837726340dd81671332056463f898b0016002400380050f2e1e4c63182f10d0226444c48ba503d221ec4408817103a224c47b88e3051a102419d8499134618842ad858f0986264a5d2c6810012001c1ca828d112e1ab440d899b125a325a0ddc005000e034c42e881b11c221fc4c6800b00121e5c3c98c6305e21a044c88989174a10140f281e904d20f6c0dd4ca98ef21b6a653c87903c9328e04b899519460b2c4c682d705c2262c4c481bf1751328e6548ca71332144465189a50f52265c63bc4b518ed32ae0b380d29953329c5ebcbd71331329e0058009000e00140b380d310b2205c44988f712520a2c260898b132612c42858b970a02124413d877d0c56189c4ce83f31336325c62a86871311329647b896f1239328e4c285cf0a061e4c3f487e5170619bc0a3841299430bb43cc4c9f8e0e00fa64ec96303ca220e40f888299371bcc3b7487d92ba21f25eac6bb0f312f4e61e8bd5134a0dec3f78bd2993326945eac7fb17a9325e00580090c7532561e1864e99271c1c3ba4b218e162c82586cb0d11292f1615f800b000a0b5c170898b13122ea40e38795133a1a0435f899119260f6c5e2893a99271a040d581c70d7e26744c88c9187b6199a625c1c70cf1311e0058009000a2ea417681ab0f2a1a0462581e5188e2642647c27d06f60c7a646c5e119171d0c3f24c8987da19da643c0d3190b217c40e89610f09302e3f38c0b0fd1320e12f80549903206448f4c7f85da1e5a63ecc7b1169312e00480050d021afc6254c7b92de224a63cc6890f0d31de2e284fe98eb1aec3ca4c7391ba31c64b7892898df2c8c43c4c6d81a631ae4b08c69924a217a633cb9f1235319662b878298c71ae43c94c618e2e19aa62fc3bf09a5317644e8c5b92f622ca62cc81912b5218e4b2886298af256c4ae88b698ab1afc5f9486592ce2192629c1b10d422672628c7a50f3e263c1bd89a4989f) (ReplayFast.packedGroup 6 0x1bc6c7809b018e034c0b3816113de146c4ef881100062014403882d00621b9c6b9c3b50c6d20461d683d30809031e31989cf031e35ac33889fb1aca27fc4078691057e1e1c4b0881d10be01bc6c7895b1032247c45b818d002e077406389df0a3627bc6b9839d1a660d7c4fd898500ae1ed46c885fb0bfe046422780311066204445587af068936462d385b116fa281a6c7c2bf019e033400b89df0a36059c4f74d6b901e35944ff867109be18cc4e78691031e274c0c48d6f13960b9c3c3895712c2208440e889d10be35ac14b829f04ee01bc4eb80a10552075c0674d8d84ee275c6c5c0a11b0b0d841534d718ffe1f1a6b7c06300c20124045829b01d209dc05f4d679a6627ea407cd650ce218cc4e7818f13a623dc0c489fb0066278c6af8d6713de203c6b8829b076e277c2948090901f27ec31989cf031e274c6af818900661e84501880f1ad6024414e4d6b93f618cc4e78d61831e274c3d08d611405359e4f18d5f09be06242f685331ace12fc037829b101e34ca6b3cd5f0ada280c6b3880f81ca35aa338c633139e35944ff818f13a624a447b89fb13ce19c42868d8513c61b8c3728635140612f42ad8d610f9919c64fd8d33031218cc4e7818f1aca279c6b7880f006602443384d7d8ade12fa696c55b0f9919c64948d650c66273c0c4818f13ce35bc40789e313a623dc3388d2d13dd19c64ff862f00ce0194031804b0092143c4ef8d1f076e1b8c25e855b0ffe18746c58d130ee213dc2e7828f06961b041c583030ce20af2696c9fb125235944ff8633139e1a440c4818f031a279c6b7880f13c635fc4e582bf13a6269c4c280571a5a256c4b08819103a22dc42f8d8b064e35f41a5830300e601ec4ed8167054200c41cd839f105a0d940ee880701a2213c0574d8b853a09dc181480f9396279c4e789ff0d2212e4284850713be27bc696895b12c2206440e88b7123e217c407830290a71b8c3e6480f802e0afc4e989a7130a015c150827702ce034c068806f00d20a74193839b073e04f413480af109e214c403880f108e20f40428047022e126c3004d898362199a6b7c9fb1ade34ca6c3c56d13dd361628b850d13be360e68f89e29adf18cc4e78d6513fe1a440c789d311ee06246b789cb0a2e14344ef89e3076e360c03784c09b07018c03080e9053e025c05a834b13ae276c16883610f0e2c941534d6f8c66273c6b289ff0d22063c4e988f703120b9c6b7850713de360c193834b1afa276c037816705361e2413b895b13ae20641b088b70735360e4fd8d5f052d35f61938d729adf03040c789d30312278c6b783271afa01bc6c0c27b053535fe37383b90c6d35f63488d7313de143c4ef83b7098135ce17381670f12256c4b08819103a22dc42f839f03ba034a6b7c03301220a7a6b2c633139e063c4e9892911ee06246b28d6f1ae535ee2ad84bc9ae727ec6b889e30a42277c3498d729af31a843fd87949aef22746bac97b10ad35ce4fd86370dc61b945018d63099a357c14d4d719abe1304037829a9adf1e3c3c88d130c6e1a4c4ef85211ade278a689c06700ca344a6b7c9fb0c5e01942608d5f00de0a743d789db1adb0d2c6754d658c66273c0c789d3031a23dc0c489fb006635944ef85210a4e14b44f189ef13960ee41d88d69097e15b450180911abe35ae6b0829c9ad3269c4c2805700e601ec5954d659ab6279c31989cf031e274c0c4862f00ca0edc4f1851d0a4a27bc4e580171aca0afc3c7879105da33ac4eb80a102ce034442b8821113a0aa415381b106da27dc5d68a069acb18bc4fd8037006a35946af87131acf358414b4d6593f6357c14d84cd1a66358e3fd87c69ac30d2c6a04d5f84f235026aec7a70f5e281c1bd89da9ab7145428589df076e278a319c63313ee27ec31786a51ab3353c6a64d5786da0aaa6aac16100f20332404c9671011354e0b2883b9076011a6a8c0a109d1353e0338065006e00d43978bad0e261dba6a4c225043e0e7a319c9fb1a9218ca6a6c7a7140d35263d38d489a97057c1b5839c9a93281c3f88d338f42280a332c2f703fd18ce47b89fb0c66199437186e50c6a280c69987c69a8f20844ab87809a6723dc69985851a8b1eb44f54d3b80f20a22699c55b097a278a319c18900ca018434086830d0a18cc0ff89ff13be0bdc290852d13a6278c4e58b0180fa1302332c929031201940308637075234ec4ef83b713c619944ff8d33057e07d45808d4505b2274a6a2c2bf04ee0a6c04582e513952c0615f89d7058e0b4c0bf8b009a7f0b344eb4b0193a62c044e54d3393f606241d48d3b13be0edc4f1866513fe0194030878712ae256c41088191266247c69981f50356198c33387150e2e0f6c1fd8a0713ce141c28689ef13961f942d381670bfd34ce4fd8189075234ec4ef83b713c619944ff878712c2207442f895b1032247c45b8957104224cc44e83ad0c5e019c0328037006a34fc38a87170ee2281c3898d330cce0f6c4f385070a1a27bc4e587e706be0a944eb82e906f6274c4ed81671a870ca41cd4d338e2e281c38c87150312350c6a287171a66281a6a2c04b00920d7c1c28d4513a60d2c13c87cb099a0a726a2c9d7134e261402b828306020a9c2868b6f13cd350e3f3837b1a831ebc4ed4d3f8cc20f441ed83fb07fa279c25885070a1a27bc4e581670bfe03442d380970a09))) (q (q (ReplayFast.packedGroup 6 0x256a319c04d009200dc01986330c0a17a43f785a48c6718cc3cb4b538afe22d63cf8a028c6717ac4f389e30b4e156c0318061057e18cc3028b5313a622d44e580eb05f601bc4e7879313c6279c62489f3031e0a2c687889898931acc34d89df13ee0f6c62484be916b2d4c4e9807d097e23d447d8821103624044968dc513ae0bc44e7879309c622d434083d100ce01841ed89df0d6610ac4f983a9031e18ea5a9cc7f05f20bdc4eb89cb139e02842738901120e208440d88f512721e4c5a989df0d5a2d5c4f94b538d02019c03086a713ee06c425e866707520f442154633857e17ac4f385a70ab601340248037006627bc2f485a50fde1e4c5a989d318fe0be417b89d71396273c050816709ce2404410885701a2005c3194b538f26278c031806100660a0c5a989cb012a03aa5a9c07d097e23d447b8821102e240442c84e70142275c17889cf02ce338c319c6b913bd17ae04b89e313ce169c2ad806300c217ac4e98dbd13fe139c5a9890100de01f441089cb12ae18cc0794dbd93c6156c2d385eb13a6025c4f38dbd139601f45a94dbd80c601840198dbd05e6373e04a80f29b7b012405f45eb8bd6018c0308049017602fc17580f28bd7025c6e789e68a7b0134024853d1b7a17aa6e7c06f16a537362738dcb988e255a6e4c6950f0d371e19489da9b8b02842734dc3806602526e0c8f5014236fe410890109cd36d66da82889b7b14f401b80330b3a173c25b4dbb809601241a58c7f070936e603380650e521bd43b84db793f6031c1cb8da70c72249c41089331b3218bc033806500c200dc3fa8d4f0ee627dc38a866107a20f6c4ef85211a630f342164d29864e0a1a1cbc0c713f634a450386b91a62277c31c8927104224cc1cb4d598b921872675c6b919d6277a694c0c71ab21ae44ef8b9b1a52278a6acc92710421ae435089df1b6627da689cd590d72366468987ef1acd344e6cc8db71ab214844f180c70c5e019c03280611a2618e4493892d1042206c49988fb09820ea421683d11a9e1dcc4fb87150cc136de6ac852d1396031c31786811b3236dc2d387f51a9e1e543f489f7057e0d7c34389cf05e20bdc4eb89d301420a2c61182a699ff019403082f119fd36de3408d991ab214b44e580c70c5e1fd46a7879513ee0afc34389cf05e20bdc4eb89d301420a2c2738db5988e22426d8c7a713f535666ac89de9b5b156c2fb4d5993f6031c6d689e31ab234a64fd8d291a9934c64fd806700ca013402586e31b4e1e2c3508d309a5314744f78db1018e27ec03380650fea1e5435089f707b636cc41089270c721b8c372877114061c5459b8d290b0a24e44f5881b0b52241c2714db387b61fd4480893309c619842d387150fc936c631780c713f6019c032878f0f22344c3b986390e2a249c41089330f4e281c6a78da09ab327ec31786810d0a35626d3c6e51b4d36b61db84c111f6206c496863d17361b943408da79b62280a45ec0c713f601bc45e89cb0f42280c6d389e31b5a14b44ef83b7098223ec40d892d0c7a2e6c3408db18ff6344a6d7c68f19a62e6a6d6c9ff13f6031c45e89cb1b4e01bc3d08a030c5e36b434086831ab335644fb4dad93c61e044ac881711ee24a425f86390ab636b26d3c7a1140614940458523099a27fc4e989df0d1e369c4ac8817125218e46d6c6e31b572cdc6a64da9864e1f326d3c2d90f0d22f645e8d669b4b0bdc3ca4da382ba17fa675c037006a18bc389806700ca33ac3b886a10e2a36865f689f69b3f1e844fd4d2580ca018415f82d31a4936766698638917b36643f888bc9b372dcc31c48bd818222f401987cb099a02421cbc6810d420e5c4fb4d999a9a27ea6cbc1cd0cfd36560e6867a9b2715fc3e54d9185ca1e126c7c4470ab135b6604828c9ad70b943c348bd818235ac6b3481f903e22f26b5c9fb00661ebc4ed834b011d35063a38772916b1a844fb439787b6076638b8660818f27ec0c4881113fe031c6b589cf031e274c6a08279052e0d2c69940c7902227fc063881711ba22d444f8859031227ec15f87911b1e274c17b82ed05f2273c4eb89cb1ada276c1b082a7054a02840d581d903aa075c0d889e713ee144428a8d5b13de277c202816707a20e5c069867b064e01bc3bc829c9adb20444ff89fb018e205c44f8d8f13a60be44e582ed13ae0bdc4e787910f1e0afc42c818904f236444f380a11b2601bc6b6829c9b27033c066801702ce277c29389ee9adb18bc0328d6c9b2327ec0638817113e20444ff8d8f13a609e417c89cb05ee273c3c8878f057e21640c4862f00ca144428a89ef13be059c00b80d300de35b414e4d8f8f221e3c15f818900ca01840c789cf05e20bec0fc89d7139606ac15482a501420d7c1b689e7140e1fa42ec8d449ad7019403086bb03fd35961768277052d3586032806105e207fa408c0c7102e25640c4881113ee357e3418780902320443c382bf059a0b8c6af89d69023019403086810d2220444e74d5f939e23860328061038e07d242fc7170cc520460ff8633857e1e12063c9fb0c66273c6b080c6901f198c4fb4671854a07541cc40c78c66273c407818f13a606244fd80c71396022c33840c78c66273c0c789d3031227ec06386719abe0a72063cd6513fe19c431989cf0d2235ac15f878712c2207442f895f10362384407818d125227ec4d3898500ae) (ReplayFast.packedGroup 6 0x1c543978da09c630284717c3db09d138b65f387809c571a643274e29812e03a2713c9eb1c4b1e8c5014e238b523712710c705167d374e03380651ba537ae6f587889c3b1ea45034e198e2a1dc2708c1670bf631243c44d2585ce34944e74e098d021a245d689f69bf30d846b7c2cd054d319e4c182a69247249449145a1806e00cc63387f90b41319e3fc8037006616942598c671a8b0a043be4c67940625b63168d9e904310ac4ef48198e521fb240bc06300c20be42928e048d9b059c6e286059c3217ea29ece09140637e46a2853d0ab6013402486cd0c0a1f843ee87f50bca27fc259853f0a8220644eb82cd0f0a256440b896d10421e944ed8279064a06143be4821940600d401989d306ba0cec3de87a10f4a1b8c4fd89db0db21de418f48198b4e38246fc86cd0fea27fc2ad860513de351464089cb009201342f285410a7a12cc3ee87e11032280c01a803305d635ba40cca0313ce32044e58035006620644ab88211202319c6b7c35d191e33ae3d289da98cf09dc15b896b812e139a40cc06700ca00dc01a8e150f0a33543b782e313a6273c13b8d6f0efa069431687128d9b38245018df91a8a279c29e85a70ab6019c032803500661b344eb8e1d13fe319c34086ad0d7627cc4e78e211c2225ac4b88821103224cc4958ceb0e521f9c3b8837b0dc60d6c40d863913a606246b24e218a7a382450183270676274c1768c7f04ee133414c4c6780ce01943c987950ee61494290851d05e21c5439789cb13be27bc4e789f702ce0f6c34685fb18ce198270eca031c1a387270fc6890f01387603380650ee638544ac881712da384419789db1c2f0dec3f346cd8ab614f46a289e71bf23824501806700ca385c4ff8e1b0ee61dc470a8959102e25b4708832706760cbc3d087a313a6276c4fd89eb04f212cc2a086cd0645386e7068a029c2f280c7068e169c33311c48d4e1780ce01943b986810d421aec35c89f7139e277c0d882c907b61f9c333835f0da5385634087809c271af44e74e1180ce01943de87a10dc6383e4fd87290ee138363948d9e9c171a043c34e099a8a14f402680490b0a163c2f24e0784f20c7a702c08b01e5380e3c289fe9c03280c6ffc79f140d37f619789da9a8b35146fcca071bf222d26fdc06300c202d417980f09bf314f402680490b0a163c2f34df786be0a926fac35f0fcd37ce03789789be3227449982a50cc60d7c38a87e69bdf21f448f4deb80c6018415f82cd05ca275c4e580b50a1a03c2613c0b5184d371e04589ca9a8b00cc01b85cf0bb216843f88db91a8a27ea628c2ff01160c0a4bcc3a909b1206e0c786388da724e440d88a30549168e628889c8a7b00dc019853d0b46173c2ec859c8b47168c29e89e30b4e00dc0198a071b8e27bc2ce84b50a7e15046cc8deb00ca019c37a87710e2a379c2ad8def104225e43ed835f06ce0db44ed89d704fa1df436983249bdf1a0448d892712ae1e044ff86b90d761ab44ef89cf13e60edc2fd863b02ce063c4e589d31bdb146465a4deb9bce1bd43a88de98c5a1b626f3c6f500ce01940308de50e2a1c9c3ba89f70f861fec4ff8de712f220844ab87810f0a357c34582bf05b227cc4e789d3034a07fa6f3c7db0f560d7c1b689db13ae09f418f4de580ce01943b987bf0edd378e03380650ff6378635087729bbf1b8c31b4bb99772011a6eec06700c20fb435385150861376e0b385fa9bb301f41454dd18362198a6e3ca070a7a17143d489ea9b831aec4e748a192ba228249bc95d126d36f60c7828717e22e6a698c6f50e8d345603e882d9a2a1e1a40ec6290db117ae05a80f08b4714f401b80330b4a17142d1453d8bd636f42d3853d103a17ac6de853313c627fc297804913ce169c2ad806300c200cc13d827f012a274c05f80e919aa019c030895712b2208440b890111ee138c25e83d1075210b435e82fe903b278c4f3855b00c601840248033103a09ec13f809513a6275c05f80e9139620b4298481d8f22207429681791a61363638286509a63277c3bc89e713c601340bf83f1172619ec4f9880713ed207615f89e313ce272c298881d13a609dc13c89d713b637143018d8c903b0afc691807d11ea23f4410881d120222646e2828913ae09f46e3482d9b82348a301c909124a229229ec53d0bd636f42d3855b0efa180c4ff862b10590e5e3408396905b189c4fb89e313ce27cc40389df10231ae4402480787b60edc2718b29097920160338061009a00dc1fb8d308c671fbc34086870f2a273c6dc82fb05ee344c4e5807d13a5180e4f189e713de0194030877f0a5e180c66a87850f02274c15f82e3059a1a044e789d703fe07f40d281c71ba1180e033806112ae25644ad8821102e206448088f71252247c27384e3097e12f42fb85fb00d20f441d483a1089a0594216862d0d0227ec4d3898500ae189c00189f3100a20444038639105a1ba401845eb8a7a278c4f385a70ab6019c03180610c0617ac31989ff1baa1e144ab89591042205c48088f709c612fc25e83d100de0ea4075842b1396277c6e2807d07b60edc4eb89d313ee27cc13b8dd78c461df26eac06300c20afc17280f11395374e34087730eea1cbc3828dd193ee1a0c4f94dbd93c618cc4ff85eb0b4e156c4f7806300c232044e580f101d60afc0378d0f9a2a1e12640c2e502ce1e142fd8c499902)) (q (ReplayFast.packedGroup 6 0xea41db853313be1a8c219482f93ee19b470e858513c60ab42bf89ef13fe156c3c08e5112b2256c4ab83a907720edc1d8896f12ba25ec47b8893123e240425f882f0b6234c4503482f80de277c06089f7134e019c031806100ae261427184e70bee17ec1e8809700d211cc087842d01d20f9c35582bf11a6273c4b3882f109200c40408e5f831636ce19b82869a6314f46064bbf8cda38742c289e309be0ab42bf89ef13fe27cc4d38057130a156c3418bbf0a6603046988d5f1ca225644af8957076225bc4a9897b11ee24e448084bf0cc22ef433384e909c6093c5b780690b66357602380ab107e253442a4d31855a27fc4f986831a62351e6a389009a6319b41e88e1d0b0a0ab426f857f0ab614f44ff89ef177e14bc4f9868313c6019c03280611abe39444ac895f07520ee44b78953085a24a447b8939097e34c450387f11b721af44fd80c7139e18e437187710e2a198c0d889d71aba1fa2698c9ff13e6357c4ad895d123e0f841f185b109ce17dc03483f9134e015c4c2849f165a23ba691c4bd17fa18ea5dfc9f313c61a0c32c84df00ce01840268e5107520edc4ef83f708552cbe3f787e4855b3874691858513c60ab44fb866d1c921fec4f98bbf1b722cbc319c6331b6d2efe70e8d230b0a278c72489f30ff619b42bf89ef055a27dc2ad8a071a6216c435c880713bd2cbe70e8d230b0a278c72489f30cda0ab44fb855b177e1a0435c89df076e2cbc6d94de78fea1e4a691c53d1a46280a6cfc6b91c69348e3cf8a071c1a2de2410c06700c20f441ed882099371bcc6cf43978a861df2156c3970a7a0ab464d87ef19b9326e1cb8e1d055a326c2a28e5f13de19b43508a070b62379a64dce1d055a161464d86a1072e18a4336855b0efa278c31484df009a00dc1e6827f13ae09ec4e98e7500ce0184219842d0a5a348c1e889cb11ea3a1e050897b120213a2156ce5f0d420e5c3368033006e280c2d28e870a421e641568dfe9d0f18a426f804d1ceb0fc4739c7270ced326e1cb86a10b43019c032872719350ab670e83970c5200cc01b8e5f0b4a12cc3be853d0096012439c87e50fda168415683849cbf0e5c350806700ca1c9c72f48f992ba23e272fc8010ee5337639c87e4872f1a841cb89fb177e34ca495c27d0ef90e5e4fd83971a6522764ae892a872f19b41cb8e490cdf353c6cc43978d360e5c4f9466d9c3a279c44e89ff0cde146425a8cdd0efa14f43368505009209fc05c4d759c9227fa66ec9e70a7a22744ff8e1d0cda19bc73a85850ab618b425a85050c5627dc3bc851513be14644e589e3009200cc0268037088e02e40488cdd1cfa27cc6ad8685018e18ec496895311f6130c03e89d305da0d2c14c4933850239ca336c9e71cea22744ff866f0a2a013433683f28cdf39d444e89ff12661fbc70e89e70a7a12d402687e509fa1e4c3378e86926738744f384b50a7a22744ff84fd07a213fc04b8e750b0a278c2bf89ef140e397c6fd89cb04fe1df431689fb0c563a244fb87970f2631fc38b82bf0d02274c330807d1266059c6ba80cc9d1322744ff87fb1ce9216e4ae885a9cbf281c44e89ff1cea1fec4eb853d1c3a279c25a889d13fe39d427f84fd06da1e5c3c9866d0d020afc4eb83d1012e01244fb80b905f6273c0d882a71146254c49c8e5f0cd13a1e35c83f29ceb280c73a8e85850233aa73ace1d1406279c25a896d0ef9237e4ae88de913b279c73a889d1c013a0e38b8dd09cff1eac4ed4e7593ce39fc44e8a071c3a275c25a853d1d06141404b8e75059a319a453c8bf114d3a0e44e866d1d052f9e5f38d5e9d0727dc1e88e1d0b0a278c025804d0ab63a0c38a87470dea3a14166878512b2257c4b7895311ee24e433084bd0d060ea44f986250c9d3a164fb83d10d0238b2741cde50d021e044af895312721a044fb83d1009a199c1f98e138362384a336ce1d096a14f402680370cda1df41408e730ab2111c37a87270ceb060c36d466d8cda19d46f24e6d84ee39b2740c62b1add39fe4f3889d1b32387425a8e7b8c5a35be13f877c913b387425a853d0092013401b8e7b0fe236e46e98c0d0fd21f944fb835f0e2a1e044af895712a625ec49c889d0cc20f442828d6f06f6111c66e4d6f812e35bc4eb4e7b9406383473d4e7d84fe2dea73dc53d140639e63f287a50b42276a72ac6830d1227cc4ef85091ca939de4e580b513ad1b5e36b83249ceb0db44eb4e73809200cc0824e7184ee1df2737c27b0ef939b63be817b053939ae0b386009cd3063c1454c0d8fe23032733c3db1ccb138c3308e6396d2241a71ac06700c20134713c3f708612ebe5d789329c3b389c4f58e1d0f5238d45034e1d9c4e38744f54e6180ce019438a87170ee21bd44fd4d3180ce0194025804d1bca34c43ba4e5f80ce019438a87711bc61bd44fb871713f5397607589ca9cb7019c03286e30dca1dbc39389fa9cb306c400b81e49cab1a043448e549caf1a6c33c4e559796277a70ec7f11c392f2e03380611795394e07989ca9ca31e04727cc9909793936026803702ee111436f4e4b8d5e3252724c70500ce01943fd8e478d5a1dd2722c4b109f9390e31181a50d3e194a720c8fd17ef2fdc1444c3f987e12f271fc0a1059637141b68e3d8c060a9a71dc3270f9138e61538b6f054938de1668786907b20f40234e359b7238ce3d689fa9b43) (ReplayFast.packedGroup 6 0x1dfc26f82a51be2228c4bd8953124e246c49c8667194e2efc3718b21025e0f443408eab0f9634042ad812d14922a2c5518d5b0c7e062414f829d0f220be43bd80b90a01356e1fd85f6994f1eb431b8b1f876e2a3a209c6ad15861ec453f42178c7a2fdc5bf835f11363a343fa8eab00aa178c1c1814702a21f9420987151ab63a2c1f985030a322c7c75c82170d021ab45348adb14363a5c51b42179d1a1fd444d8eb903a21dec3bb8bf70c7a01542f18ca31d561e5415f82fd1d6e1c143868a6915b62a4c50d8a37042e06c400b868d030e37c40c4897b194d3ae63bb86bb0f2a0bdc52887051d3f06643284b1f97ee18f402a85e30fea328c5bf889b163e1aec3ca82f714aa3a663d78a44963f2fdc31e80550bc63a340a887f51d563a2c1f985030a321f9438a8b97028e104c1c18b7f06be337c58f8aa714c2284c5178e9785c22db60d88b6c963f18f43fa8eab1d1a37945fb80550bc61f946518b1f1d2e337c0e8877b0eee356c74f8749167e04bc2ce803d042e3a640c34e9f99be1fd43ca82fd1d3e3ade59f877506a209d274fc7c50e161674096829d1d33062469183b7152e1ebc53a4b1f8fea2c7a74bc7f50ab62c7e59b87cb0e921e5458f82fc9d171fd42f1815117ee3a347558e8a98e731cc20246d38d1a06c436986609bcb2fdc31e87f50bb212d43f487e519461cdc02a814d0aa623f62ac8589088d226e7468bf70fea3aac31e889b0bb212d43f487e50e6e01540a88e8a91372fdc31e87f518163a346f288fd17ee1fd4755863d16fe226c59f87051d313a365fb863d0fea1cbc6068c290d421f9c2f184f5190619f26f2cbf70c7a1fd437a8729167e1f9c5bf8e9e91fb2fdc3fa863d11fa142c6f28e9691fb2fdc3fa8eab0c7a23f43718b3f1bca226a47ecbf70fea18f447e8de59bca341e39b892d86fa1f9a47ec7f51d563a5c44d892d0a321f2c35d855b0f2a0afc47e4bf78bc22dda47eceb51a0e3a341db8685097a2a0450e88fd00fa0ca45fb4eb594ee3ace3d88aa09a0f341c1db8e8d9d1a2a3a758c2710e6e1dca496ce970a161fd4755889b167e1bd437187cb0ab624b43978c0d0d4213d474ec62b0ced24b666f892c9d2f1fd4755889b167e1c1437a86e30f96156c31e87930d021aec3a487e50bb2340474e892d9d263a5c0c78639125a254c47d83291d5f29dc5ab8a749d3b29fc1948e9c9d571454631489b9d3e1cdc39a87290c7a1fd444d8eab0bb212d42c487e900aa3ab60a68d8e9d57226c09787f50c7a3a7c39a87370e5e3aac01e80550bc61fa40a3815108262e5c2ce4eab913604bc14183549d53063c753c3b71a4534c6356865691371fd431e8e9f09be2cdc38287490f2a1e4c15f85190a22226c2ec84b50fd2154c0a68cf38242041244dc77f0f6a34c4394889b1d321cbc19383b719e62b145688a1d0aba01f472084bc9d4708d41aa4d5b8e9a356a74fc63d0fea1f943f385cf0bc2178c74f87950f26146428a8ea305e20e1412a8ea58eda1dcc38584ae9d470a0c75082fc9d3f1fd431e87e70fca17842f185cf0bb21a0435686b90d7636ec74f8ea18702015274fc327070a09543b886e30dea3a7674b8e9995ba1eb45614e979d260b5474d4e9394661eb451d4e598962142c26b4dbb8eba356e25784630f8d18f63fa84df006600d403280670cda39246dc8b370f9627cc1938e930c7a1f943f3877306aa137c33687cb009601246dd83850f2213dc2778277057224a60c0877c8c7b1b8c3fa872f0e9227dc3ca8793057e146428a8d5b018e272c4ef86850c7a24a4496896f12a621ec44b828713a60bdc17689cf1cb2275a749c7f509be19b43e58327166e1b8c72489f31b720d2c4e98e930e921e543c982bf0a1614646ad80c713c6272c31e807d1262303c1444e939c9227cc03380650fea1f9c3b9837b0d021aec4eb89cf05823a6a6f2c05516fe178c3f44cf38fe22cdc3a48795057e1e4c3a786e3064e226c34283b71b7a18dc493892d12f6254c44b8289050e01f40c48a0900460bc40fc8a0d035637c244dcb370e160c9c39b87350e5233cc5088b2100fa04841448e9311362a3c45f855d11fe12fa698c72f0e6a1cdc6988de51d2e2cdc73a8e990e921e4c2858b21069e29e439487af15713a6e0c78e8910353a6655d80550962135c28485e307e61fa40a885049d2f1ca474b4e8b87e614126f2c7291bca3a2c74bcaa9166e2c841a78e958f5e29da749cb4f1d1f111c2aa4e8b8e521cd47458b370e1612cc2238b210242155a745c7150e5e1ca459b8e751d1613747478ae516420d3c748c7af15013a3e748851d0a422c841a78e8f158e1ebc53d4e8f9d1a0f6c3428e650b521eb45694e8b8e2a1cbc3948b370e161d243718d3107523a2c5e28e8f0f263a4657687ad159120e64b288389d1f39e474685210f5a2bb2746c7ad152d3a2e57387930a420f22744cbf1050d2f161ed8685178939e65648521151d2f163308bc50c6d39d60958b209bcb1ca456e8b3716420d3c3d78a7e9a631fc43fa8af2977f2cdc3e58bbf1a622c84258812b06a6135c2858a569a632c7c5254bbf963e29224adc9f71292281c4178a030a7a1cbc73c4949905e22d247bc965129120be4f9853d177e27dc4178681181a379450388938e4e36c2417c2ad13fe38742bf89f70cda16144f184df00ce01842ad8e51105e)))) (q (q (q (ReplayFast.packedGroup 6 0x11e41f3800311b13e0e2b58f81877212f27bfca4d0b52292a7bec7851ef70b8c16c8a269ef33de416882dd14853de651382c71451249619489249eef1eac3d48a7a9eeb3dd47bb8ac10b762aca7bbc5ad0b622ac27bacad9157e16a45664f73840e1b727b8c487092210c27b7c361065e0e627b6c2151d7d3dae20d84210edd3da605084ea9ecf3d9c51482e714193d9e16982d114113d9653686e514d13d8e56c856115993d86571869114813d7e64f803f1ebb0f1432a4f5b84ba09840c34f59839619fa7abc2151df61b6a7aacefb0db13d4e35186769ea31e943d08a829c231a447084f4f89220fda7a6c7a31e971e845634f459e8a3d2657886e515c53d1e0a781049e8b18dc5714f43917a27ca7a0c6e50c6d3cfe5208aeb1b1229ca79ec62d1cdd3cee3a8875b0db13ce63d28f378f3e2a2279ac15301753cce2738f318c060aa2797c153017d3cb613d877d02f60a5a795c27b0531009603080249e533ca451482cb14113ca617082c914193c9e25984d709a6023478f81050aad3c9650b80a114c93c8e0c184450dc13a6e26c812d09a525be02680490bc9255629e858312a925a63d187a514f5259e537817d056925960bb865492ab14fc2c388ed007d254e1e484d2929b14844a1c6a70f31249616a8917831e0a1a486c52112131acc3cc48ed8db208c437048e982ce0b841cf48d7888a1b62466c18d0c7123163438e9a91630ab46b1401b80b2006a00cc0590031007602c801c8037003400d4019801a006200ec00d003900c64588030800722c4001482b916220aa023c917008d20a648b8828906725344194813929a204a461c94d11ad23064a688cc911b2534446480d92aa2032436c95510d9212e4aa884a904f255441348bf92ce250a454c96711d1221e4b3888690d7259c435484992ce2122442c965110921c64b28870909f2594427483f92de20fa434c96f121921864b788a880db22fc0364845917e218241bc925106d046e492811a9083249448443a792a60e9a3d9c9690f6512064768480874f230c1d3483f91820e9a41bc8c5074d046e434811a80db211403640479082011a419c83f008d00c641b8030906320c40184813906600c2001c813000520364068002971f18b45c74c6785a6319a6dec6931b7934263428d0896df003c5b74b6780222d9a68ac2df1a2939360bd8e4c9b3f14846cf4d5585ae3552770c2fb1dc13a9613f8ea4989f09e4627481b8d0e206a790c7f11ba533f63158cfc974b0b1c5d240ad801e02b25c5c629171509b602e826c8107001c0414085800e02120c9c009032502be00780ae8157003c05541b7802206da0dac011036906e600881b887cb004c1f243e780260f9a1dec00b07790eee00583ba971b18ac5c6401b800a006a00cc0050031128602f84a0893f017c24f401d800a0072040c007010125ee033897a9bf714646fd45a18d3216826dcc7f11b7133fe3548cfe895f019c257427580ca09d20b6c06302d905c6031817082e7018c0b942438436090a0b7c06302dd3c7e22d84469e3b1ad43cc4c678142319a78dc16705ae0e6a78cc12f0b4a3c5e01e835c9e2b110c36f4f1387de19fa788c6f50f913c3e22186d89e1b125424387729e171db424487749e13007c2184f078886125a782c4b509f93c0e1628b589e03007c079495d850e22564ae8894928325bc4a04eff8782195a77ec14f063d3bee37b86f9007d3be6106831c907320e40234ef78b9e1fa277ac65f05493bce128824f05493bc603c834305113bbe7668656906b00c448b88349ddb16ec2714eeb8ef60c7a774c56115413b9e3b684650ee520264048002919f245c4674ca999520c72772c031077620c4465c95511953b8e1238245054923264b388c89dc31afc296879c9dbf05fc0be831c9dbb156c2fd4edb8142284a76cc52d0f313b5e116831c9dab1c543f64ed39b9a1e023cdc6bf0a2a1e6a768c49f163b2c740234ecf842a0c72766c189050d3b2e2ec87ec9d9312d43be4ec790ae0342762c10302ad3b0e35a87949273254c38a89390cd13b061e0864e9d7f0c9418e812116713af637d86da993f1c2464f4ebb8f9a3ae63ad87ca9d6f071c15a4ea5839a0af274bc4b30b0a1f2c6818e3d8aa208f40908b87007d316e71e8d50871305440aa8b96870f0e24027838692030b2c0b38dc50736316c4804e938d120f6c3c08dcb09d536563158d949d1b0fc424284930edd3a2e1bc8b829be316642cb803e9bcb164c2ca803e9b7716bc2ff847309c5302e01d803d06a92fde3418783177f2f943334b7f85360a5c095809092f71194257489b859218f61b082a488271aec6d2421797ee18f43fa8c0b17ee1fd4755863d042e1cdc12a87e50b9e3a9435d821704aa1cdc3fa863d0fca173c5fb8eab1d4a36ec3b886e30d022dfc6f2889b1d1a104c4bd8a53152a2c841a987cb1a02156c6848aa692f71fd431e8eab17ee379410b873704aa0e043f285cf1d4a36ec3b886f512f629b43d68a6492f71fd431e8eab17ee37945bf82170e6e09543f285cf1d4a104c6dd87710dea2efc541897b14552efe3fa863d1d562fdc6f28b7f042e1cdc12a87e50b9e3a942098dbb0ee21bd45df897b194f1ec45634bbf8dea3a4a4bdc2c90362085c12a87370fea18f43f285cf17ee3aac7528dbb0ee21b8c34085a70702013c1af8de51136) (ReplayFast.packedGroup 6 0x143c58950a98d421e62853c3a90979428e2ad8da8a0a30b840b3839c86630cc481f501989a63fae22d83c89b1b0d9c82c413b8d3a04ea198d0510f563fac57b87fb0f56290457a8f9f12b231ec80c87ab15ee0cc43d58a4115ea3e7c4ac8c7b0e0a34d40c490a30f5e3e1c57885891b19428e69a81890e0a0c1c3d787cd15e2302c6c6c6250caa1944338c6af078d0cc63d58a4115ea0b7457b8feb06523f7c571878512b225844b18c7b18d2207c69a83310b4e428c5128d8d1f8e29cc1b086709b1b42442d3832905ba31ec144806f1a6a06243828a071eea16142a8855309b61f3422d8121007e08bc6c690a58f5e2bc26c6ca070c4a2ce43a88d8ca1470ca45208af505ba34d456c80c102ce3c6c474830506be0d840ee8a7301a2025c13f82b686631eac56c8a4115ea2bdc1988f87144a0b7419490a30a1a4254037828916e23e7a851c32905ba343448f8a250972271c4d28ad9157e33544ac895718f6311c144806f209e42542918a9d213e020c4238b2d21430f4c271509f82ca045c2fd433185ba0ca450289c7134a349c640816712b2255c4b0896318f6311c6348923103e34d414485ff073623a4038844f06c20d8c1b281dd066203444288b0f1b7602ba84ec06f09b5426e258850909a5426603480aca12f143426b50958966161426b50938a5a2422586cb0d0511424625884b31ee9423e62388daa11b0b5c80d508b8a321e62844c6a71911250e296894286630b6c19983311015421e1938288a10b14848235071a0e21542841c6f30c9d42064258082a0ff195483ec1770dbd41ee34c86231b1941e61b3907786523c6a83ac62d0ef9214e1938852a0e7005c2025071829e155a837c5ff089e17ea836c11f011d419e8338784a0d71a2c0d88b27964e1e0a834c69d1911419e4b089231f2141961e884069a771bec32a4333866634ea7f5c3071e723faa831c49b07ae101a830c6ed1199417e1b3905aa0bb1164257505b865e41660b3839aa0af274c02a4ee98ada3ba209dc623192903e625884d880d704ec03580f8a0ab05042d78b0ea0a71a1c31d5051860e3ce25d2cc09051126365d2898c9f7715c47dd504f80d2139a826c49b0bfd06ee00380050376033a825c3c30cad412644c8c69019d411e1e184d2a08b12d428c8fc4a08701dc25f504188fa138a1d7c839075e2c3a7f5cfeb207f1eac52d503d80f6034a6d6c7c7093236b281dc7cb0f921c4459a503990722c3c7ec8d0f097a0ee41d88d2f00ea202281bc3b7080940d63518c88a0670edc7285031831a40be41c8b0f1fb2343c03d8073075f34bc1d78808a05b16c4273502b8c461894568871715a53fae7f590298f562bda813cfd91a41338e44c8c691802225c663807d002e0edc5ab8ce30bea1022811c6250ca140863118b92a03f20e4587883d101a34bc7ec83ae9fd73fac7c387ab0f5e2904578901f144a0b6c03e902111323004690855b1f1d4086144828b064e063c5e08ae2a03f1eac3d78af11482407c57a82d5140e0ca450289c7134a0c1c810852d1f262bac8118ae3031e249434388c5112e22643718b5b18021f1c31d855b166a0ee41d88219097e409603f80771655408e5e086fb0c4a1acc3e3865104722cd2810ca0709722a746de8ae317821bec3128c0b0f8e2cd411c83c70ca9407e3d587af15e2290416e878512b231ec4928d3515c6062437d86250ca21f1c32a86810ab60ea4728501d928e1bc280dc3291ff140664928ae29ffb14b47fe50179c8212fa80ac1d70ccd404e28c8f98a02302d4807c51707da1402806c05900ba07a2805c249049e078a803c78512b22fd4803500990722c3c6978fd90772130a803c839107a2c3c6978fd9075e2034802c0771a1d0ebe1d784bc8ce3255c4b18b23103e19c2801c9d7139637ec4f350019c9227ca7ffc5151f253ff635987929ff714b47c94ff980fa3c6c7fbcc7d05113fd6316820b0db53fce1948ff182be0e6a7e0c56f1f813fbe1998fed80fe0a227f5cf87060e1eac3d78a0714822bdc5578af10b0a3a5c3e587c715ea0c9c37d82d51fbe2b8a7f4c1750ca53f8631186f31fc13f9e31286ff0ca93f9600b84089fc7188c7f0c6990ca13f7e0c7869117572eac1434e3d8f961f1c71e85529fb72c5c3e44e978b0a1f2c3e3823d09663a5c7ed86fb0e1e00fc090812b0aae136c7eec48d1e3d3f6e2c287cb0f8e08f42598e971fb604ac01f8b871e8f3d1c2ab4fdb8966161426b84db0a423e0623483c88acb15947c04fd98ade15ac4054fd7998e21725fdc07d17f634827eac56b1f753f4e3788031128d3f462858c289f9f142c3c94fcd93ea26fc41d4fcb831e37ca7e4c695152537ce6388c7b0c7637cc1454fc7896214347e2c0b509fd3f0e0d78b109f8305942fd4fbf89321dc2463c839118d3ef628684d29f7712742fb4fb98e0a1daa7dbc0b5056d0cc6198818b050d31062858c409f6b0a2419387ce9f6732bc4ab4fb1825e16727d7c17517253eb603e8fab8aba12fa7d4c49b10753e9e35686509f4b211c0414fa389260fc27d0c6990ced3e7e16e87849f3b1a0431c4f9b8a4a3e6617987969f2f1a843ca4723929e1c8a7cac36114e53e4e35387929f23017c02d85fe9f1f1bd43e34f8d8d4219da4f5c9eb00a93e2e1de800311a13e2617987949f0f1eac3d88acc9f0b1b8c3e344798026)) (q (ReplayFast.packedGroup 6 0xa6c14b86510ca604ac2349259847a00fa92bc81512a12d0e31686cb04762d0c75f52558d522fca929cb9f0cc1493e258924ea4a3189c32a524f8a16134a926c46b025e00fa925c2792259492692285951bca2c84923c34d0f9149163e587c7069e2c82921cb1706a61f2a920c4ad0a36185a91fc6a5247b071433c4d738dd635ca91dca870c7a29c291cc1cd0cf11ede63d8c3117ea0b6419d920720861e8460b87b71fda1bbe113843f08aa00c44a386ee99830a9438a8cc0a26312cc8988d02994b01fc7e08ca5097d48de4e58054a46b0b0415252338ef648c615a82b9245f054405d511f8866447c217522d8256023a915d22b054a0a9c0d880a1143948ae5aa8ab6a453108467a5227806a00cc1bd8354a44b1fcc6ac434183220d02911c3a109c548860258049009a12cc27185a913d5487e02b8985204f01f40b391ef01a6409c412801c9ab3019c0318d58a43b2c64501521b825e048c19052198a46023a90bc52301d5485622d8444a4270b948a652119a1a22da907c2c7175543a623a90e8a41b18a433f520b8b7e0dc43ed52098b6217da903c33b0f7910fe1dc83b1087d48160b6861ca4032ef41f0843b106d47fe8fe9201201647fa901c4e908f6139a900c8cd165547fe7e18b0f03c6088c405500b835e402c33151fd831a2caa8fdc0a10199326664c84c0a3f30bc463a4bff80fa2ffa8fbc6290e7a45628fac327182d47ce39c87e686830d0460b51f1829602ea3a6c74d0c3945fe3528c4a97ff0edc5ff917ea3df0cdc0c8828ca3db0f6c8f5c5a909c547a605b91e78bb613fa8f2c33b182d478e135818d03c5478634383db076e41ca8e8c01723a1477e1a18079051947761d6863aa3b7126421651d9835607ea8ebc57f0f8d47560b380cc8f6f1edc72851d3965a00648e8c3d508093e162ad8f850c6d473e2d484e6a39b0edc8e5c56d0979439635490e4a3931a443c051c78aa2125436c51c58e7e17743f651c38fda1d443f451c183560af2714ce2909d109161268245073134ee3128d3aa37f11cc25051bd97ea2d5a8ddc167190246e63008475093d46de1ed849ea36b0d7c61a51b386960a728d8c7f50fd146be22b84bca35b1fec61451ab900230a28d4c7db054a197c27151a7866e0a1c8d2c21f073101b603b806ca3470ce40b2919681f3143407c51a1866e0a228cfc21306494676453896319a1466e131838ca3330b041b580a9054d062e0c58b2a9fdb0ce47f651978f0a465662b839aa3271e1c8c8cdcb1a2d350e16083611a85463e3ff8d92a31b20e4444826ca317051405f5189867601f42b69016a30f16bc826518598d222ea8c1c7970f261aec17e4e4180fa39046904e3b8dc638ea671c07d19c546060678d77055145fe0c78693173545f634c8ce4a2f70ed42278402a2f31e148bbcdcb09d145d62c291738966136a21cc81311550e8e1d1843887cf23541f351718152139a878c07d21e145be28680b8a2db169c3f64ff386ca3fca088c39d02220e628b5c7f30fc945a6226844f0979459e8b2839b0226043c25f51658232458e08a84bea2c3145c27f515f8b921fa28aec80b027e2c3a8adc1911b65456610986daa2af0db4152515589760a2a8a9c727206945463988678a29f1a446cdc18f1b361e0a8a6c167073622dc62c8d909c3306c4152889f114631c461c8cc716d218dc0f384090cc61b8c13384991c31452e07980ef016605ba671c18f19c60a2a8a4c519228f0bec3cb51458362078a8a1c05107e5450619d8916a27f18743c586189b6b01f46da8dc4a27b03cc077814502dd44ee0b38d21194a17ea89ccbf9097944de03f913587720ec459551339b8a2ca46905131891a155a305c17302da182c0a387e8a25f05240b7433d8dda0cf43de46ff832218e237ec6ff0dfa00fa896c08b053144ae01d80390e2544a6193829ca24f13a4892ce630ccd448e0d880a107b61a3400b8d51120e242c61c8845114e079c06883930555448635c8432a23f12141fb511d87c20f8c588511b86a20d4c01f4b9d8f921f1c1a88353173930563e487c70ca204bc60a51198f5a2bc288bc34d069e37c401f84690f8d44563d08af0a2271e8c566511186522312887c0a1144944360918322a2170a9c5a6cb4d113d442619d828884970c7c11783248403092c1005107834a1942882c33f02c20e7a881c2a721ce0dac41c510186f60c7287fc0fd0f6229f287ec1a50dfe1bf414b829b025600fa87dc7a521f303f453e50f793de0152739c6291ce543d617682b4a1e7004c40590eaa1e30cd42b39016a1df15b468750ed829602e2875c47b21d3050458750e7854e093415450e5838e0bc40fd50e380e20a224aec33b05ae2572870c6910f05437e1df909a9fbf0b747ef50dd8e4e19e286dc50109220fca86cc3a909a5435e1e28e2aa1ab017c02c840913b9434e3718638a1a31ffc3e550cf80fa349c866cb710511432e27390c99b961e12863c07d019d412603b880c9333001c0028999179a41244c350c581a2430e422890a9a170b5c68550c1881e0f2285fc4b30af6135a85ec48b07e142ee0068011137a42e60c781e4a16f018c033866d0c3930de3878c36a16b40340c789f087670ecc20150b1a162018c033853d0c4142ce2c784b109ad42c603180670c3d42be00990ad801e13a2855c03111e541a631190689627) (ReplayFast.packedGroup 6 0xd2c7934d1da4de1b241d4866f13fe19044f9896d140620bc0628a071e422cdc3718d1ca4df190436483a90cde27fc4f9896d140649bc4fd80c725021e9c7908a06a5031e0493fcb730c7549be33789ff006e190436483c90a12146c21083a913e625b4501882f0eee019c032804b0092013431489f71abe1a0c4ac8c710c6e1b8c93f8a070bd21ea44f5926f0edd49fe4b68db9140549f684d83f6a4f71bd46b846c992da280c320882f0eee1b2293cc5851c3936ae0338061078610b2320c6230c4a25b4501864100ce0194025804d0e0a1dbc3ba87f10e8d190633789ff0c4627dc31289fb12da280c03380650d0219043c0895f16d21abc4ef8dab0cda0f6c33081d90e2a281c3f887709b5718944fd896d1b56280a667c4bf17ea333a939c3b713bd46465f28784a16f0cd414443438686305a855d1910f011b2626986c909b536c60258049009a17246d3c7a313d5361e0878d4da156127a6a0c8f1093d34ce0258049009a15b42b389ef0b9227aa402c04b009201342ec85cf13d615844f7466f8cde27cc31289fb1c9234ca337cdb1055a00dc317866f216e1b263168f428cdf19bc3178db113c61b244ef851510211b2633789f7100a36c436489fb1b6e279c28889ef1a8222c450186e51ca535064fd862f006a00dc38982171a991b2636486bb139e36c43c583b70cde27dc402806700ca35043b886e30dea18dc501892f1ca62f0c4f785110a56279c8f089ca9a831b246d8878b055a1ca43a48a070f8e22d2364c66f13ee20146d8806700ca35044f38db707b6361c38a87290d92399450387750b6220044f74d8780ce01943b787730dc61bd44008d091b0e280a6a0c66f13ee36c403380650a2227bc6a08da70ede1b8c37a8e531405369e03380650e521b245038e5d0ee935066d8851113de19bc4fb806700ca012c02689fb1b4e394c50187fb042e3502337c62f0c521a8433748059b62201429089df0d0a49c631589f6900b1a043178db10c5627dc34289df0a2a2012937c6d10aa149b6193828ca16f1ddc29083c909b539763fd88b49b6336c43fd87f51c0134660338063009a00dc2d3861913de346431684469a331ddc68c4db19cba281c45a8e5d140e0ab43e386f51b61397685889ef0f261a041568777006e30a435686b913ee27cc4ef83c909a6278c1db8e5d14061f1c10b86e30e92279c31b87e5124e169c4a44e5d9c1e394e2b68d089c1f019c03286e30dca383a6e6c72913f5349603780d296c31474293895313c6277c1ed8b608c672be44fb821713ce392431989f296c30edc271863716a731c44814af98e5e378a4a9c9e70b9e42da264c4b30ef9113e0328061038e0bbc0fe40c5899227dc0628699089d2086031806105d603c2227c0c50d022d4c57c89df099227cc4ad878112b231c45fa844f012e018c03083b70982349403789d301d6272c05089d704ee1e7c3d58b9b1406276c0c491b2818b13244fb80c50c5236c2062caf913be13244fb8b53012e20843c28957188e257c6638c3912b22fd45b089f312b61a3c72980c5089f278c0258049009a00dc3d489eb0966254a062c097134e018c0308057130a0edc27184bd09820f441e9806f022e413c07589cb014203144eb8409089e19ec0d581c7139e47f40f24b6196c222d25e5c3a90c9d2d8638284c913ee2d4c04b88210f0a256463d8bf500960124026864f0ca20ea40c48bcb20ae34944f18b6100960124026909524dd34960318061098201bc03e8e5c9797067c328482180c601844104b5395f2277c26489f709be0194031806100922f2c5a987810f0a1a5415f8d25139e272c0fe80f1038e02fa5a9c04b009201346e685bb0b62394c4f58b5313dd49a605f80f08b4316846d84bcb899227dc34c86810992256c7298ed295f313244fb86a309922be44ad8e5313ee137c0338061006e10c421983d1079a2f2c7d9cfb30f094366371876e9ca7019c03185a70b6218644f74bcb80ca018c030804b0092013415f8d25139603c407980bf0116073482b81fd05ba273a57cc4c913ee019c03180610d3a2f2c218843313c60f441d48af9120621045fa896109821e1403782bf1a4a394a57cc4c913ee019c031806109c613a42d385b1012e27bc30c855b097a2fd44ac878510430afc0788d2513951326033806110422be44ab8c47099225244ef84e307a21abc2184949988e345a264c94909912be626f87810cb2019c030804d0d021a2471389de904316c44f78049009601342dd89eb00c6169c0338b530c31132693489ef0b6227cc93489ef1abe255c623895918e21a0c57c89cb24ee436403180612442345c273882113be025c2649216a1b3436431d926d0cb2137c0c789cf195e0f6c4ef86bd1c6949a693490b095f327cc6af8957188e1f4426f8049009a17a493b927124e643640608d5f12b231c4341804b0092013431b86e30f5227ac45a8035006e1f346818af9069641b293bc03709c60f3441052758aba15444f5527389ae49c60258049009a12cc937c7a913d549b64e9926b8116135a934c7ff11693416349818f1a0a2492933c34b04f20c72932c95716460aa405382a5027a257c5b486631de64472931c7d70b811bbe3d08c3117ea15b425e904300fe1bbc3de5261842a1b7a92cc29b052e04ac92c525f84f20a5c92ec347069200fa92dc27b0c4e))) (q (q (ReplayFast.packedGroup 6 0x27fc6e9866f0dc642c44e582e50f0e256463886391b72031a3ecc66f0dc6019c03186410c3a169c858852713be1f6457c89f71c9227cc3428b608fb319bc37a8d988d930e2c61e466f8f8e19062bf8e1c83b3312c4e7413996462d62065c2cd1baa0b9473b4003a4e225b45018641105e000c50390d90c8227cc33789ff0d06347406540038c8227cc33789ff0d06032c3c0895918e21b2433789ff0196239c4b68a030c8220bc4f9868303b2278c3c08003027227bc4b089231f821f644ef851713960b940258049009a1b8c3e683270f56276c1a590cf20ad1f6609c89ef0c8227cc33789ff0d0607644f180cb0f022584491895918e2000c4b68057130a2e6c68f8fd5018e089c80e41398c8227cc33789ff0d0607644f180cb0f02256463888e712da280c417850f13be347c3718d70819725b450180cb13de1ffc85840cb8196239c32089f30cde27fc341865903b2278c4b68a03105e1ddc0258049009a1e044ac895718e22c8c09c89df07e62e6c68f850103121b8c04b87cd0fb202d44eb88d520ae0b1c153836d206123564b68a030cde27fc1a58df913b51f66193866f13fe07644f1864113e61a0c3c08963103e000c473896d14061de40258049009a272c2f389d306962dfc4ed82bf1b1a3204503855d0bb227aa2f3c2df219d04e633789ff03b219044f986830f02258c40f895f16d2256463d80cb11ce00dc1e6896d140620bc3bc806700c210cc21583d109f6199c0d585e70f9a1f6446a82b9027123564e5832712da280c3378779057e059c1cd835f1e4e0af44ed834b06011f66193806300c2012c024804d01e203ac15f806f05260a2482b45e78c8227cc33789ff0d0607643c0895f16d200dc1e6806700c210ac1e886610196239c27d843300c6179c4e580f101d607644b68a030c8220bc019809505263ae22f3c64113e619bc4ff81d913c61a0c3c0895918e21b8c31c863707620ee45fa88e700960124026862d13f61c5c35e8a07139e17640c689eb1ad23eaa065c64112da280c417806700c618644f780cb0c8227cc33789ff0d06239c3bb84fd07a20764033878112be2da43338037079a0184026865907e610cc7e281399c26275a065c9cb12da280c320882f000619bc4ff81d913c61ddc0258049009a00dc316844724ea3202001c5a711ce19044f9866f13fe1a0c32c81d913c61ddc026878112b231c400189df17360fcc09c84fc800719044f9866f13fe1a0c3c0895f16d2000c06581390e2a19042d3896d140620bc68c8b5f140d04e632085e713e5032e2d388e70c8227cc33789ff0d061ddc33083d10bce13f2001c64113e619bc4ff86830f02258c40f895f16d2169c47387771b3a000c333866307a21f6427e40038c8219bc4ff89f30d06367437181d913c64a041d883f9128e1e044b1881f12c231a44af8b690b4e239c26f8777134e015c4c290590cc20f4423d83e509fa236446a85170a1e20ac4e589ef027220f40d78003003a01cc0b380ca827325b45018641105e1f34193866f13fe050409c82e5073543663718b36a0b325b45018641105e1b8c3ec8d1920632cdc50347d992da280c320882f0dc61f34193866f13fe145c28789cb13de2cdc50387d905ca41624a3c64113e619bc4ff86830f02257c5b4895917ea169c47386590eee019c032804d012e04fc27f850507a20fcc20a86610cce145c287871508fe093c4e589ef128e43646ce4947835607644f1866f13fe19044f989a700ca018402b8985031207e44e782e72061239e32089f30cde27fc34181d913c6269c02b898513ce1e044ac895f12ae31c45fa8cc716d2311c5de88e713be2e6c68f83b707b6345c11384bd0982198433384e922f6045c127915c91cf013432c83f70c8227cc33789ff0d0607644f3878112ae311c01b83cd00ce018421588e7012e139c32089f30cde27fc341878112b231c44b68a03105e251c3e386e31b8f1bd469fc0c70c71251e3f887ff140e16c44f748e78ef2239c15f894703020ae24a3c66f1a7e27fa473c64113e619bc4ff868303b2278c4f3878112c6207c4ac8bf512da280c4178057130a06046e386e30f9a0c9c47389d30696276c79391670732088c4a384bd2502115c063901d80621b0c80e49479b8e25b45018641105e1b8c3e6832713e619bc4ff868303b2278c3c08963103e0d2c4ed8f270732088c4ac8bf522ce251a793c77906be0d8415e89d6928f07644f1864113e60ee44b68a03105e1b8c3e6834b13b6015c4c28031128e1ebc37848e792da280c320882f0dc61f34193866f13fe239c60b4deb84460e62473c64113e619bc4ff868303b2278c3c08957188e257c5b4895917ea25844d38057130a031c31a82270d8612f4260845700fa01fc03b89cb106234bc294880d11ce27bc2ae92009b8f19044f9866f13fe1a0c68ec78112b231c4364c6390bcf18b406341d98c5a27ec68e89e70bce19044f9866f13fe00dc36483c924de019c030843107da27dc34183d103b22da44af8dea83b319044f9866f13fe1a0c4b68a0300ce01940ec8661140e1c543f887728bcf34744f3877712da280c320882f24de135c01b86c9079219bc4ff8681081e13f435e89cf0bce2d6c4af878305ba0b9c6e389d28bcf49bc36483a90c8227cc4b68a03105e012402686370c761b8c0c787c70f9a2cdc4e987ff0bce) (ReplayFast.packedGroup 6 0x10343c284db12ae311c910494d90a61f446cc8cff1b7e25344bf89e2929b214c4498681160e279c6cc8cff139e1a4c4ef804d009601246ee9057129a0bcc4e5863f13de16c489d807d0ada280c6f191ad0e4e344a4a6c63f13de16c44a689e30f2a250c3fd89cb140615b489d4ddd85da39743ca4d9990a6224c3408d98960f1a0458389ff1bba36664fb8687139e0bc46cc4ddd960e27fc67f8ddd139e1a4c4ef4b078d02000c34886830d1e273c4fb8b0713bd37866fd863f13de012c0248033009a09f413b89db20ae023c1b3908d1cb2278a449c89306ce276c429835f04fa000c3be827d0006012c024804d0f3e280c3d487a713d627ec10a83250a9e1bd436f4dd58c7e27bc4f3900302ce371a69bc2d7231125fe001804b009201343d4877d113b12cc4f548938c7e27bc44989f71a6e27fc6d889e70b621f6c4be897f113a23e442d887d112a241449b892317da198433183e307c206ac4ef89e713ee37546cf89e29bab277c31f89ef0b62214c31789a700ae012c0248985009a12e481680971f8249dc5d4852d20ae272c89d82d716c2026c2b591ff243d36c66d888529ba7000c4954dcf84ee43d26e3c63f13de012c024804d096a12c44f589e30b5a15742fd4db18006012c024804d0f561ea44ed8bd113d534de429863f13de000c0258049009a34da449c8530c7e27bc001804b0092013444989cf19fe27fc69bc78112ae2fa469b4893916a214c6d8897d18b2472444989fe9b7f18fc13e82770662276a6d8c63f13de000c0258049009a34de3ed87ab0f5216c44ed89eb13ce2f4613e8ec890a7275c5e889cf0592214c5b689f71b6227fc870895717d234da5b6c2c906da1a1c5b64db1916a224e4498de298331fec7304853983227dc45a87151bc627fc4eb8bd1139e0b2434888b50c5e20bc0258049009a36c482b818f229e214c9074db18f561e9c4ed89fb06962d1260cc9d7116a2f444e782c906da06c473087fb183227fa69fc327065e3b3c4ed4bd180ce01945e887151a7e27fc35d8e5d0ee5366603280611b1b07fc0ba81fc9a7f275c5e88715059a1e144ab8b231a7e27dc38b89fb116a000c37a86db0f5608544ed4d598c7e019c03287730ede1bd44014d3f80061a9433c81ab22ad2f464eb8d3f13fe0b345e88d3793ae0b341b6804b0fa201241c6863f13de18bc001804d0f3e1f6c3d387ab0f52280c2d385b113f6276c4f5882f0dea279c25a85531266085493386db063a415c393832713ee1a0c3c1920f12be06245b48d37030d34fe15687a713f61e7c50187fb1f1d34ce28684fe8227044c1cd48d580de0a2404589d28c7f235431f48f791ee34ba3ecc04d006e12cc2228b8e8c7f18fc501806700c61f6430e8d330b9237fa699c049009601344f5863f1c491f663ec89e30af638723ecc63f14061f646ff4d1ba34e20ea64dc06300c200cc6e747d98ff21f62626c2cd055530f61af8c3c92a70dec62647d99a661f64858852b13fe14a44ef8d1b0d02254c4fb8699206627ca4a9cd330fb242c429489df0c7e280c4a98c9a9a6718fc501806700c6156c699861c9937019403387710dc6342464d89f29a3b0b8c3c349538fb242c429489df12a60f6c68d86810a5627fc033806300c21c5473286610b4e24d449d8b690c3a2fd4420895f0ab613a43c384bf012e0afc03780e89a3718fc501806700ca38343b94d1980ce01943978de08fb3272c3ec8d191b2227fa68ccd19140e235431f8a030096012402682ad1ab2369a421c69b0f291f6646a806700c6346c2d3861d055a18fc50188d51a32281c68d85a71c3a34744eb87d91396255c6238539164617b44ff82d31085346e4ab8c471a32281c46a87d9139618fc5018dc513ae346c68ec7e906f633aa68dcd19140e18fc6d88a029a3318fc45a4ce7a3c20f6c65788da923305f419245c1902a24642e04c3d87320dec6fe4b61813e16fc2734b0588fe41024b6c091128f067c14e4843934e015c0508dc521ce2d6490181411086498a3ecc8d50fb1239e2b384bc91ab18fc501879f1a351f6631f8a0312a637fa337c279053918fe3ff863e8c83062431c463f8c82019c0318061216218742d3866f0dc61f644ff88d5057e0b944e585130a52147c4f389df13c61c1437a89f3018e3d0c1db868f01d218fc04b8dbf124d23563ec89ff0cde1b8c85888e713e623544f385070a1e278c4ef83b70d1e1e1c4ac8c7112d9235632088d50f96281c4a389d315f30d2c73f49478fb227fc4f9866f0dc642c44c0894713c6146c4ef868f0f0e25646388dc6928f1f644ff87850fb227fc03380630c8218742d390b1188e139c3e583270cde1b8c4ac8c71128e0edc347896d8c7e1bd4063494792c231a44ac8c7b17ea269c02b898513be14a44e5809b00fa3484260828d076210fc0c788090226209400e80d291ab254c320922500ce018c30e85cf0fb227fc33786e32162000c46a88e7128e0b3417282d913ae272c4e9851f04ee12dc3be494793e63c842d3878712b2255c6388b23188e138c1e88d3f23e61ce490681ab039a0d7c15289d691cf1c1433748d98d3e2c1246ac66f19ce1f644ff89f71ba6254c320806700c618742d390b111aa147c28d89cb13be0b948c948d593ee254c32087d913fe19bc371806700c618742d390b113c6235429489df1a2e2d4c68f48d58fb2)) (q (ReplayFast.packedGroup 6 0x17ce490863f13de032c50380c10c5e000c03280610e5e22244ff85f30fe2280c172878912b2255c6388bf5188e1f644e786a51a9e19dc6258e5b07a218e40c481ff060209ec5d98bb5a39a278a5d9c8ad16912d866a486388fb324842f980cb140e22244ff82e50f12257c61c895917ea1fc4501872f0372005c0f2818f13a62d844f187a50f42276c4fd82790fb22d225b0c63f239a27ba2f9c0cb140e22244ff872f12420fe40dc862f0006019c03280370ee61dc435286e3139e0b9c00b85f30cfe2f840bf87870792257c61c81e51b06256e0658a070c7e0124026895b096212cc583c5e50fc917ce00b82e7124206e41e885f313ae2ecc1e88921076e2d844f1495b8c5e19644ad8b0709a52d86001878712be255c61c8c4703ca22b40c78e7113a517ce1e8801705ce248431f89ef037218bc32c895b0f0e257c4ab89611872331c6238c6903ca101c202818f0be60ea41db89d313ce278c25884d304f62c1e5a480c69243032c503868f13fe22263fa8d188373032c5038003035606e43408cb8837306e44eb82cb0c7e27bc49089df0356000c444867f0cf20f4435286a1139e27fc0d680170f0e257c4b08cc718d2101c202849b075a34f44d38057130a027404c8b108be702847b485f301a122b631f89ef096248844f3488981961cbc50348758f8e280a0dcc0cb140e1cbc0dc89ff0356000c3508678837324844ef81b9002e032c50382e50d1e18fc4f781ab0c5e19644ad81670f1225644b0896318f631a440f80d1012e21d415e835f06f60e6c4ed8327065e487243ac04b0092013413b827d20ae24944ed41b984fe01340258049139e2c1c82b80cb140e0b9449089df0d1e0a8431f89ef035619640b3878912b225844b18c7118f631a4491881f16c20af404b80d11aaa2ed412681b910e221d444488ad183205041ba83291a6a0e7c6a4826c98331a3c31f89ef00ae26142ff906f080220c40c8863a976b032c5038b610c7e27bc0b380c1009200cc83b839b13b60c9c18f8107017612d46e94b618c7e27bc1af837b20ee276a583c1ab00ca018417486a503f9248600180cb140e06ac45a48d78006032c50388b58e5e335a429c09701422ed44f346c983123672227c3c909b907661548c6f03c9032e429844f019622d4065885303b2279c6fd82ad000600cc4e786c909623964738808e8d9307644f380cb0c5e019c030803713c61b244ef8515079a4482364c63f13de032c22786c913ee3064501856d0e2e27ec42982a103b2400c15689e71bc21c54001804d006e34243718811096a235a408c0030ef91b2642982a10196076480182e113ce2c1c2278715000642244ef8017076e1b2420283d11f191b2631f89ef10a60a8406581d92006059c3e8804b0092239466388451242034c0688dd500fa025c6e986c913a5076622780cb0e2a07644e5881113be32b44e78d5913c62d8431f89ef0b62339a656c81113be032c227871510a6019c032806119fe0bc44fb868507b61aec6b0876f03fa062437181ab195a18e26acc0cb1022277c31f89ef03b2272c0b385b109be113c1568715139e0b8400b86931ab227dc38b8c1907b627ec5018caf1166215c46d905f01a610144ed806f07521f6426d4d598006013435083f10ced204626f80cb089e1c5442988111ab2367a45accff13ee306445a481189be214c22780cb0e2a18bc4088d5980061a9c91c41d9889e032c38a81d916c327dc6f188b483b3214c06582f30c7e27bc2d884df089e019c030804d0cb2306450181d913c615b440389df0a5a1ae471341d98cb2137c0318061009601240268525102e367c3cc80f301e2415c4ef86bb00de025c19d83db139e13ac16a818f120631ec14640cb8c7e27bc4ff81d913ee1a0c3c089611246255c623895f18721f4422787150e2e27ec6ac871f0e3a269c02b80cb13ce16c40628db11bba17fc6e380c10a6a0fe424f88ef16c220e26e3c63f13de032c4f385b113fe07644fb86830f022584491844f0e3a1c7c3e887150e2e27ec6ac895f1872255c62380c51b6237742ff85fb00ae26144e584e31a2e197c4ef849f0a461af447889e3139e371c7ec4df9934e015c40a88f3236e138a6eec6830c7e27bc4d38057130a05940af88391a5e138c32f83db13be1af44e78dc785c6478a6d8c6830f0225844918957188e18fc4f7906f02ce272c27183db13be148c4f1856b11270ee472840cb8c7e27bc4ff81d913ee1a0c3c089611246032c44989ca9b33115c22886008197113c0ec89f70e2e27fc42980b51b32032c6d84d9990a602d44ff81d913ee1a0c28b850d1b32277a6d8c6830f02256463d8c7100c6018402b804b0092261402680eb01e2208403782ef20ae47bc4e7818f229e414c146845506720cec7e941d983b236c44f34dbf844209b26cccd9913c50e4e1c981e29b330edc3c0895917ea13041db885300c601840258049009a01bc07482eb05de415c4e78d13831e4a024bfc2eb052d224e0b38dc7112525362da904c9127214c3d58dd313b507664ff80c50c7e137c429844f0e2a07643e888930d4a1a8c6df897f0a5d224e4ff806700ca1dbc6ac86e3018e36720ecc0030d021a440ec444f90a618fc4f7862f0006224c3408b0713ce25344ff86910d061a3c06289cf13ee256c4ef844f1896071c4e585330e4e19ec17288bd07a2) (ReplayFast.packedGroup 6 0x277c4e781c11169020e4ff80cb140e020c3408f2117c1020e4ff80c71406020c26a89cf05c61e240658a0712ae311c59184d5139e0b8c0dc89cb00960124026863105d6275c40789f70f421e8c4fd89eb0d921ee2417c003100a1df2407c1b1101e2fda410c08b0539203e1e881b112ae2c8c0658a07134e015c0258049130a01343d19265055227ac4f380970fb312d45ef46318f4a276c13c80cb140e255c6238b2312be2da426a89cf05c6269c02b804b0092261402687a10f4627ec4f5863113ae1b243dc89f70362198c5fb82a50e2a0d7c3f592651a551ee600187390cfe1f941e885a70bb2138c4f346c983560744152835f23e518c60658a0706f60ad43f391f303561c5440744d5916206e44e582f50c620b344eb878112be2da43d289db0d921352318c78912b2257c4ab8c7116d22c8c3d289db0372272c17a863f13de22c4032806300c218e40c481f5035613544eb82a9012e03a4037808b21de278a26ac06100ca07d40d580cb140e23841bd89f70fce1c5433140838c7e27bc50188b10372272c4d38057009601244c2804d20ae0b6419d8d9b139e1e044ac895718e230c463d8b23188e18e490381890322156c2b685710ae620146978031102618dc14489e311a221341d4806f0106135400080690a1a0eec4f3920309d2440c1ed89d713ee0bbc47040c7818e27fa2f9c1bf0569031e2f989f70196281c5d686a313be0194033872f0ee21b8c35289cf1b7218bc4178d1d12b231c431b8d1f0c720ea44f180c709a61dec4ad45f38cb2032c5038db90c5e20bc0dc89cb00ce01843c0895912be31c45b4863113be1f1c37186370c720ea4063842b08660f442f986bd0cce273c40d81b113a6275c05a88208c63032c5038db90f02255c623895918e218bc41787c70dc618dc68f83a913c61f6445684b107b6279a0dcc88b10a606e43408be0837322744298a030196281c31f89ef037227dc3188b5b12be357c4ff892f12461e843dc89fb02ce17ec490c5a7194522764458853140622c43188b5b12e6000c0258049009a1ef440287a513b61df413c827d20ae275c162889c9163032c7078a06913b0134025804920ae032c503863f13de06e44fb863116b6257c4298a031abe27fc156888b1262207c6078927134e015c4c281670676462478d839f21c60a244f1835f048e0dac0378e590fce279c38a911d24a5214e3188b5b12be06e44fb885313fe1a0c6b548538196281c317882f111618c44988c0f037227dc0258049009a1f1c3e586e3064e214c6dc889d20ae0a1c46280c7139e1aec6f3489d8196281c10b89e71b72222c317882f0f96214c3188927164606e44fb80c10696104c4ed89cf0d0e36dc63f89d706c248aa445c63116b6257c0dc89f70196281c6af87f513fd201631f89ef00960124026856d0ac222744f14631837227dc0658a07116224845018631100a1fd44ff86831b3a1b944fd896f11163cf44e948d784f21df2445c2e523ca280a402ca030196281c7078f9d17c118c60658a07037222c44908a03183225bc31f89ef02ce000c02b804b0092261402686310efa31bc82b818f03220b5c19d8cb9195a156c2b885731016222c64488b7112a235c4998553100a169c48289e71a1a27fc8508d9f13bd32b619d863f13de1ca465692069973012c024804d1b4d32b64ba89771246207c1cd835f22da17ea4b7c63f13de012c024804d096212cc4f3896f13d616a46518561190227fa637c27919d518c60658a0718321ca44588003009a00dc37186d90c62274c2228003096639ba318c0cb140e24845018e0f0fea27fc31f89ef0c621e044b1881f12b231ec17286eb0dda059c02b8985031e0cec7788c6e99130e6c1cf824704d931be1cd839f1016091c445826c9833359c490c8b1037227dc0658a070c5e18fc4f7804b009201344178db90fe21f1c371892113be1a1431b83a90fb212c425989e713d617942d487e50e2a399a490c0cb140e1fc4317882f0f8e1b8c6dc89f71242031c29089ff0d0618e2490c9210196281c3f8862f105e1f1c37189f700ce01846f384331c6a27fc1d48e550c6d2486317882f0196281c6dc87f10f8e1b8c0338061009a1a0431c8637018e0ea493e842a916318bc490882f0c7e27bc4f180cb140e24840dc89f7116227fc17286830f0e2584634895f16d236e44fd8d7f00ce018460c89df18de18e431b80c707520ec4219842b0d7a0f444e78667119a075c6b48caa98df032c86c8a069833278c0658a07124222c44ff90d91a3d22c60658a071b7222c431986e31832379a490c9e30196281c50189210fea383c5f08c198d021ae4939863697c3032c503862f00ce01943b987291a2124864f1863f13de15b40dc89f700ae26144ff8d5f12b225845fa892312421bb43758be1101623c45ab91ba97c30b9403d8d0e924318fc4f781b913ee357c4b0892312b230c45fa86830ada015c4c28e530c7218dc3de83b9044a12fc03d880b11e246ea46bc9a700ae261416b833b21c63bc459548538fde0afc3ca82e11b8117ce02683f6837317cc4ef86a3124206e42f989df0196281c060862f0e5e18fc001806700c200dc6448533079a10ca0dcc5f313be06e40e688d6837324844ff85f313be06e44294bb392ae2c8c154485393ae0b2c4298983055124860658889140d1f662698f4309b5))))) (q (q (q (ReplayFast.packedGroup 6 0x36843b7869913ee0f6c333863f13de16840628a030f02257c5b48957188e258c40f808313e6019401a80671b421dbc35889cf0d3227dc1718cc7089e0ea41ed840317da101424d803308a2093c0d881db13ae30f48b68e931bf2057c09e839c8b4300d403380650d021a24676876e818b00d422783a9010627cc72489ff018a281c59b8e090ab649e472889e2818b020c4f98e49006a0fe406285a115f21f322d0c9ff0c7e19b493c84df12b5031604189f31c9227fc2d0878112ae2c8c3e8863f089e0fe4001804b0092013401b905705b203143588699139e0cc44fb89db113a279c4b6892b13ae0db40d8923492db12c41e340c5810627cc72489ff0b421e044ac8c7b006a000c0258049009a19440c48d350f52276c4f580c513ce12d44b640c5810627cc72489ff05b216843c0895918f618fc01a844f07f2137c062852f099625be6d4828692db000c336892b0f9a275c193920e8b43020c4f98e4913fe1a242d089f692b714bc062494782be354a499c08313e6019c0328e4691c3000c46ac0350ca122f616c91e489e313c43c948b1802e0b840f4444f889e20be04189f3000600d4327444f810627cc22786ad13fd113e04189f30d32113a29ec27d06f60ad2227c44f13ce27dc1ed8681010627cc35889cf0a7a275c168878903622efa29ec035010627cc358844f13ce27dc340800300960124026882f113a281c45890570f0e256463d8655031205e40bb88bd14061fc459b8b3f0a7a489c3f448bd9746276c8fa91009163020c4f980350006204244ec63f13de16c48c9482f85c6273a408c19f0ca9199613b80b505d60ae2227c035010627cc001804b0092013432a8179102212d44f58e4d1c6500d604189f30dc61c1401a4063802e30ec6ec405784ee2dfa01aca030067018c417897118b2380c4178977103e25d4491897111f2018c31f89ef006a3a1422789e30ada020c4f9819f0cca273c4f1863f13de269c02b898500660c9c44e829b05f2272c0b388e9097e12f430085fb073609a4135807b089a202c874489d96ca278a019c03311170a5c14e82f9012120be031863f13de00d4742844f13c615b4019808313e61ef4193882f111627fc17c896c91170c9c31f89ef0ada020c4f98d0f00de251a417c083105e27ca031c63f13de00d4742844f13c615b404189f3057e018c3de8327105f067c14b406392e223e415f808313e612fc0378061833e0a6a01ac44f13c618fc4f7856d00c601840258049009a415c01a82bf105e0b54160920705ae273c4eb89711396400c67f88f9120a326c29684bf13ee277c03783db1c5120be026804b0092415c16c89fe806b00d4026804b0092415c22789e30c7e27bc2b688f9018d00d6026804b0092415c22789e30c7e27bc2b68035018f25c490340358f4a276c44589ff009a012c02490571d0a113c4f1863f13de15b444a8905018e348425f84bd139601bc1d489e7009a012c02490570f6a18fc4f7806300c200d4019889d105e03a404b902d140e0dec1ae8edf0569227604189f30006018c030804905e602fc19d80eb050e1e440c48652818f0134025804920ae113c4f1863f13de15b4690888b13fe020c4f989cb0a32031a445c04d0096012482b863f13de113c4f1856d0f0a25646189206911301f41628288905f00cc04a806300c2012464d882f01d121d61408bd68ccb020c4f986b500ca01843324817880617bc68b480f8116201617a829a8ccb069433247b98a4a0bec3cc463386da48d2227c44f00061e94402877c889f012c024804d0966369a156c6990cf106e64828dc481971a6c3cc40c78d5a379c6ff40838196281c04187f5018e020c0dc89cb0196281c31f89ef00960124026863314061ee482b888917c21aec35c89f7139e277c40d892f18020ab42928bb4855b032c5038083111227dc3198be10d72277c50180c70c7e27bc1568e5313c50ab6063804d009601243dc90570c662f8404186bb139e032c503888913ee206c4988c0f031e1ae4156862f006e113c3cb806f057e0a2a3dcc6331406031c0658a07010606e44e5863f13de205c65a89e30a5a15b44ef8d090f7118ce0658a07010606e44e58db9101e205c65a863313c5203e04180cb140e085c4f3888913ee36e40dc89cb00c60184024880f10ea273c3438db71f3202fc075480f8106032c50382171b720ab43e3880f00061df431f8049009a22f46e1879309661d245834875810606e44e5885385f631d2063c083055a1b8c06388b110e9203e13d880e905f146405f480f901e020c15680cb140e1fbc3e5803500660a041aa480f9d0a280a402c28113b51ee644489f6818f020c06587f5140d020e0658a0701061fc406346c986961f3221cc4390689190629184d68c63022c26d40c79406020c3d289db018e1d443ad80030f4227ec26ac2150db5031e06380cb140e019c03286e30dca37343b740c793fe031c0658a070f02256461887a513b613544eb827d06f620bc3d087bd1a7e27ea26ac9ff018e1e044ac8c7b186231c40dc89cb0c7e27bc16684d50f7a156c2b688050c6e278c1d488d509b513560658a0713fe0b34063878112b21e944ed89571646000c193833b13a613544e7880f13ee1cbc33c81ab1bee3b7a26acc71018e06e44e5806500c20bd432081fe818f27fc0658a0700061a0c347869113ee) (q (ReplayFast.packedGroup 6 0x8a46f54f5f844a46927acc107007e05341a68f5784120c727aac2bf05363de27a1c53912d13c9e3bb8b129e473c8451b868b15b53c86341869114713c465708691147d000e001924c9e03000c92c4efd8006497a77dc00324913bc600192449dd3000c92d4b9d80062e7275fc003222d3ae6001911a986f000c61b46fd80061bf2750c0031fb53a5e00190fc982b000c60a4e3d800638f2745c00320753a160018e969cff000c7af4e7780063d5a73ac0031ed939860018f549be3000c6f84c9f8006327a72fc0031d1537960018de49cbb000c75f4e5b80063bea72ac0031ce934060018d0099ef000c67b4b2180062c8259ac00316692e460018b908fbf000c3ef4b9580062e52010c0030041008e00180229707000c5c1403f800600fa59cc00316712c5e0018b169697000c5a54115850e0a2c31d811508aa20c2729c683032218e411482869c9b1a8c3988e4987d619f2723cacb0f522bda71fc72f116a19dc1f580349c6b1a0c31b45eb85de17aa719c6f50db938a600185870b0600fa712c77b1c3b065c14d4e1b8116049c094912d0ef6135a709c3251c2304840834e0f85de3eda706c2d721c538263fc8ef69c0708ec14e4b4f80062d3a700c95b101537fe00181a5220e194c23492589bfb299c0d88ad09bf720047554df9800649726fbc23d04760a7a6a6c5f7213e35326f1c0030fce1f9464681551d41378627e85050a2e02e26eec003069e0d34187803f166a11042aa474d8e961d326eac00322361c1476049f780060ae433d89f70cf1374e0918d529b9b02e427f84b1012124c60aa8efc8b230f6424d840683c70b0c0d88687031e18ec49389311646220c60782a503c60e3c143458d800616342c8803e9b8f0db43ed4dc38b6238fa6e0cdb922262bda6dcc79f0f522b2a6dbc6f5000636e43e4834b1b3e36847bb8db7151136e60018d9f1b423e1c7888db7a23604bc22e8da69b6b0d846d8c2cd1c7136ae42488509b4f000c394862d1ea9368600185890b16446c7ed4d9f8006490c3e34d8380061c147608c149aeb000c1e190470c9e194c74d846b047600fa6b5c1b10d1a199a6b4c48b0889359e0018441007e160407f855297771aac5dd4d6183323d6a6acc7450fd9354e0a581049a9f1a3c1db84029a7f1a7433c4d2b82020c8a68ec3e909f927ce35e89f2867f06c40c9411392c6207c4ac8c31067e044c3de4d198ba62dd2688cbe50cc5343617d8f0099ff02845054ced86622912675c76d045609d2673c1c103f5338e28884fc99b7073c33c4b43800611040808b43007d335e38b8b6c978b0edc5e24cb988ba111a65ac5a90bed32b61608d84993729fc0c78a2a99070b0416a8a2898eb05441c24c6f8ab215440918104987f00e42d24c3d9486282c5228c3b85960d8482d4c199dd22a8c2b38ac097c3083c18e4bdf83860ad25dac07d05ae47525d6c16f02e2049400f80ee969b04ac1ae4a078702281a583c5e115f31cfc3f24a078e821f9a501c2c1014201f40b38b591aee03324ffcb4d16b127ee217843108c20f324fbc151170527ce00f81fc93df098401b49e7816e13fa02ac0030bc60152377c2850ddd277e16d89de93c70b8c70849858d36261237fc6e90dfd167e001811f007d166e2cd803b0b3d1bbe00386ee93bf1a4c67149db801247f221fc009087d275e164912293a7004c88e49cf80223f0a4e5c2dd229d269e1628db4930b41a481049778ef23c8a4b7c99d1f9925b616a911092b70b5472f49338e0e435a23cc68711990e961d2847891c31a1c83048d58e6648fa456c01321d520be3158f588cdb18b493046458e724832227c5072165020e24583f2809b19147c0404b99b600da024c3eb1ea500de0018054806b000c64140338ada30fa001c03713be020c4f986af009a012c02488e120ae19b400182d905ae27fc4bb89ca800700cc501808313e635d44ad844f0066280c04189f3000600d432783a90f0a25645fa8c7b1af624ca336c03314060134025804911c2415c04189f30006275c160866d13fe1e144ac8bf518f622b44f1882f075212f42ad88d512670134025804911c2415c04189f3031219344b748ad809a012c02488e120ae275c160866d13fe1e144ab8c4712b231ec0198a03006e277c04189f300060f0c6d592790ca60f440c488ad213a0a2a336c0330cd918fe42288fe80670134025804911c2415c04189f30c7e27bc001803306761b8c49986510c9e278c0c483a90ada25b44eb913900c925b601986e31266278c001808313e619440c4896d13960134025804911c2415c4bb88bd13fd25de01b89df010627cc4b9c2f3212525b6026804b0092238482b863f1a6e27ba4adc9e3006a24ce01b89df010627cc0018c9491c300dc4ef808313e6067c357844e913b01bc14c466d9406020c80045a18e5e41a2227c08311c227ca062c19f16fd019e19d806585820a1a01bc03713fe00d449987f5113900de06280350c7e019c032877f006e1a042d088030ee900de0628a030cda279c3c0889d12ae2c8c01b83f9089e25b401a808313e6019c032804b009201344ad876f0d621a644e789f707e60b8c4b989d703620aa404b8bdf1b4d25ce33689e7018a280c001803707f2113c4b6892b19d5256e44e80c51c3522760628e008cdb03145018dff006a020c4f9806700ca16843c0895f16d2) (ReplayFast.packedGroup 6 0x1e0a95ec79f25a54ace3399131061e314425986810aa2110c1d487cd25434b5c94ecaf515ee1e045b98f4498a344c408084b300a21774968843d0916120c1e4842108461af427e8c51229b1fe430b4c5186f600fc0b784d718a249a4836819b1df919ce33986b90d5a0f2a339c28100a601441af8681253a189c357864b0d620f1c01d803d08b6118433692c30ce6175c2e3849525421b243e687c7012a0e34193830d030e0acc1578615229a4b1c96792ab9ef61e228a6caf515b228947bd914ca543014c960528995ea2bdc55792ab15b119ce94e92c30d5e0f1c22d866d08c200ec34c86b10c96189c140835f07521a049508ec90aaa19cc18d830f0e2a1d440c392bd251218740ac92b325af4abc969c7a715dd4b163c08ae6a5672bd457b8a5b1ef60cec8cb528983564a249698b6925664b52944caf515ee4a2455752c38d5e177439a8ec90ce54a7602983a90d020f341ac83cb007600f4230866d0842108c35186bd258a1ddc968929d0b8e125496181a90d924b02961c49500a64b0c140835f064e0c340c381d105660abc89792c101e21b2495f92c70f024b3e3d38aeca58f258c40f87a701fa295478d8a1ea57f4b1c52d529d86b24b4434083a9079a00ec01e846107961a8c35e92c50eee19b49508555253a0c6c1878715257e062495792cea57f0a0495e818703564afc9698b690cc64b563cf8ae8a5a7257c9578af319aa296295fd2bf15ed4b462ee873525394b162ab8551061e171c2ee849525894b3e57992cda5022b82965d28115c54b265738a391a262b6a963caf51482344c57152c580a64b0e3e692c184ea200c3b852bf95ea29045718f491396296a95ec05300a20a5c14e809105d60e3295dcae115d228fc53881e314b14ae657b8abd0b622b5a953d2a715694ade56885b1156d4ad6315877ca567217c3348a9707b62ae2958c7171cc94abe3cf9114a55b2b648e58aaea55715b47284ec98c4e0a0476452a9957616c456a52a78b622b3a952c56d159d4a8e14b829d05ea0242950d29f087a400294fc555061e1f32339c64b0c4e0a041e3845b08c2155424b831b07ea19cc0c3529d8aa212cc1e683cb08c2103c24b529b869e00fa94cc41b252f11841e35295820204ac191529396ce0a92730c03f08823982948c2790db61bdc72d8d2b9bf234aa947c15102960c92946c25f07194a2e0a580be9e43063c16a81e4975f1a0c5d786629a2306ac0e681bf15d629047908d1123914a2652d8ad9251229cc0e681bf15d6290434582dd00654a262b682c71c9f393c3c24c7985be31e20aec15d0bf604fc0685287835e4a1638d8662a4cb41043e551b384f246ca5dcc1b112be2da4331847d12ae2c8c93282a9054a3bcc1f2813d17714a0e25991311e3e155a5d2c4db00de2e9293ec72b24f31cb401b52778ee21dac129822b0d6209d2673c19719cd49d628d87dca4e71ce43f6527183322e4a937cf8d0a1a49aa457c4fd09fe0fbc059803686eb22bc1ba40f9811603e2931c6230d3e19e28bdc3ed22f5400e2f19002a3df1fc483050038bc200da6f1c62320051f76311869d1ae901568f785e11bc61f843ee805524c309fc0e782bd09f620ba6f1c72f1bc5497e1c08036a3df47bc3f6916d1d4947be1c0838323dd497608180369def02d428985031dee1f941c18b82a4b71cdc3f64b5d8e6e2d7268ec5091a3949664478c88a49b070c15e4e9b89b23a6c047524989b60364269524585de489a921c6ab1c931d0c724523f8d5648ae1f68d94a44f0e0c05882ba99871cbc66152258c5623528b6c0b722d9488619d839a91b3188c46c521f9be6256290ec2550ee143463e3904121a140f624a815504c600da135cf5f04d607a20b0c161207948363a487c68e671cc43998036a3fb1dcc3b5823704e921b64368830a3eb09dc1748eb6a3df073431580370e863c4a8f2c27705d244028eac8230039473639b9110a37f10148df8408a3771cfc3f651b784ee0ba45ef51a595361e8454b4c6b85ce005c3c48c6b019d46261738017183545ee355867ca2ef12141f84e8d84ea3a322c6c51f0b1a135a8b6c7430e8a00da8aec3e90a05185601280ef01d21854297514f86f61fb26b3c5cb1acd44e639682710edd448e34182c70f0d0ece8b483b2a23b45dc3c0511b9a0e1f9c888c735006d1f163e29110a22f0d2c36491118532021c5905101838e0ae287ec7650eb608fa87ac55d1a1d43ae8758552a1df12cc68190eb8aa20404220803ea1d31ddc0be86e0a1b30bcc1788020a1af142c7224ef9869a3be2867c7f31ded42ce35f852105e21e62858c2e5059a283284ec2e5143d42263d787ad14f541a60df9232a0c334048209058a0bf148435c8de6a0b31f243e385971d7141360cc8652a08f1f2c3e390418e163ae27d1c6791f4619ea81dc211006d3e3625884b315623e343d88a789f871dec0cd835105390d4e81d835106a63f0a81dc77b053a40742638c370f9940c63b1861aa0430534083501d8ef6023414e4ed59daa198a801c69d009540063e68fdb869e0d3401f4fcd8f961f1c1a78c369d7b1ddc75e4fc38eee00fc7aecc371eb93e362588f8d157e12cc3d48ab09f1b12c47c68abd1f571fc47b68d011f3b0d346f84b3b96760a927c6c4b109661e8c5584f6d8fe23bc27b4c37b0a7a1fb415e82ef1e693bee3ff8efa9bd7))) (q (q (ReplayFast.packedGroup 6 0x1d94132532995be2a946288e50987b30f452746738b8e125a158c2b10ce6119c993c6ad265d4a8653482c714a1450e10686de967b39449a742b18ce6119c15883878d621af41e4430b957216c456942b18ce64d6c2c28467070e1344950864b263e1a641e186430af62cf47148587096648a41d4868110064ca48a182b1071a0144081815506164c9a158c02506f205bc1588bc7267e4d46970878112be331c3d39072a2872f449b1914307194ca60299350a54319cc23383c9083a2cf49ad8e290b0a15ec259838707521a04401921d25420e340aa932926d318b46a2430b841a1df436d875506154a861bc933f25414d8e9b1838d02a20554281536386f23c149afc5d7006d4b060cd931e967b4d7c358867326b60e1c9af86431c522cf41c3837b0ce648a49ad837f26be0f0c012857b0b0e05bc26884670c964c7c17f80f326c61614960936795da1e8457952c18d320e1c1bd835f07521a04960895f12ae331c59190730f424d9655e8a5914e23c0c51153638966176405c84fea6bf19cc9ad857b070e161c1bf816f06f60df4714858509a248a4233835f075243041e4842326ba4d8c11c822d0d7a4d7c13c829906460c0c9459216a6c70dec1bf837d06be4c7c9af4f078bba1cfc783535f8d021a8c35e92bb05fe03cc99f935e967b083459e535f9e524d7c9b0c7a115d94d7e3c0895918e24b0c5348adb20d628da9aec5d91e094c7e13c931ea6b719cc9a1d34119e14cee18d8558a64b054401b4317966a0d34745430b862e0c2c11f4387a64a19cc1c384b326810e1e33993430af60e1a914c4cb24510e1e99d93250c8619cc9a08585070e39c4358934586623cde79b8a86a6774c9435693250ce64cec2bd9340a67719cc9a293250c864d0c1e184d109961614714935b26ba1ac49a293250c864b9c1af802526760bfc63a80eea6bb4b9c1c1933ea6b74d0c2598f3d26894d66168906aa6af0cc4544535595b22abc52d913b14494d4e2c0803ea6a34c2c90e534f95524d363d38aaea6970a7414b82eb01214d26096812f05394d1e1749312a68b19cc9959343a64a19cc9a0c6af19e94cf67288a76a6730bac9895325a64a19cc678933926794cfe1058f15806e18b478a533d896639ec1c3533ba6762a1c56b8af314b2288c1949212a6771e9453e8a0f150a291419d9212a67319cc99284670e520f347fa8e28a66f29c45748af320d628fa99ac7a515094cce3d28a7ea663119c1e4521d84c64872997c6b907914cb607582fca64b4c94339932b8b0a4bea994c051029a4c9e78f8558a64b33c43395323954a394456f5321955a3944579531f9bf20a7263cc6d90dba1ddc18d8556978f2bd454e8a4114b62bac55f8a2507b631e400b8bc6a0e72a5c51d8ae5157241cc50f531d88b60f1a98dc23f007d4c668468a22a0e70f6c83949878376261a98bc9d7141d0ac607582b101e54c560298384a62709dc14d531199362912987caef0e2e2ba2986c2f505314c2e20e8461095d4c2638b8e66a60f311c3d39305952e4b5e96b8ae4a6070b641608a6ea14b42943d593018f4e2a0a852d0a515114bee7a88a870f5e2bba97cca8714b2249451f43cf883a11841e7529f807600f41ad4d71881e0f2a339c6731ae24bec01b929f25f14bfe19d8a50a5f34be43398d7125f600dc1be9283061e1f3497752f98ce635c497d803704b6098c25992f90c4e192c1e183c50db63c7c2a88035006e096c313818704fe4bfc1c344f589ea0fc297fc25504c61f842e492fd895e1dc297dc155029a340a97cd29f009e35c425992f90842135c3c69282a5f3013c6b883c900760414941529f8c5a4b9a6b8c6731ae24a7c313864b25f200dc08181550aaa3c7c2208670a5f30a0412f92f7841e061a97ac37d25c70dfc01b529f9ae219cc1e68359079600f494f8155006e0df4107803505024bcc36492f525c6061a97ac7770f9a0c3c2ab52f38cda4bba94fc66d253e1554081803706fa4bba978c7a715b94bbe95792e4a5db47245204d719ae21ddc32192eb879a0d6401d925f9e8e15426b8c67324be1abc6b852e99e721eac54352e784c6096c36d52df94822bd452d82dd14822bac57a906b14e535c6339925f083a0f341ac92a5007600dc08282630aaa1b6496f8557096a17a46b88f3925cb4af457b52e38d7a06a2970d2cf15e94b7e0828555006e095413187e10ee1497e1e583c70c4e192c01d845b24be4a960aa814d0aa9497e01b8035020a096c2ab877b030d44c61c1925e8f1b047c082467380a219cc029878d0715324655f8aeb19222a723c6c78d096619cc02980510bba1544898843d020a047c95292dd8842135a952c4b3254a0f2296dc67f02fe1df2952c6270efa09fc1c2478d8f1a4a9421e8670993332643c052d981de03c409280949bfb37f451a52a580a219cc02992a507154b5e68b8ab8a54b1e34339805116a6041401d867098a34a94552478d8ce61e325a9c5dd0aa91e361ac805300a24b441c54673850219cc2598b7b0ce60ea462886b9079200f422d846125a212cc2a885d7092a169c3369131061e1f341408d4503021a8435d86b900a60144340838d04ea1dc43c682b9012e4af45a952c38c763d0452a92b3831e28ea5a9ca9d15ee2afc57583db1e8a2d4c2754c518ce644c418787cd2566123433686810752314495052c19ef2) (ReplayFast.packedGroup 6 0x18ac46b52d183a24d0c25982b10d9249ac26b808d280a501c22d83bf00461b0483893930cda4b44977540784f237e47ab803ea80b09e4321864b078a39fca01cdf91ead4e4e13c8197006e083c0de8271063a0a4c0fa5343a6864e4aa00c66d27f21b2497753f98b92470a9d8c56d15514e4e0e886c905624ec4336939325dd4fce01b81c925ed4e4e9fc82b103a24ec413c92d127264fcc99788d6a6534ca45704cd7956e28c455c8cd714c54ffe5538a2f1552335c53053fd86da29ba9fdc1030b96155297bd2f7006d4fe60e882b127621b2413c93f525e54fde3d38aed14da0db48cb53f5a726190c0e882b10efa4fce8e185dd0a962e2401b514d8b9245329dec7291cc14ec613c845b06b237e4325831d1c0e4c7c104859ea4bf29fc5158a8103c629720e8c1d1277a12cc9d886b9264e3fac01d846724bd4fc6259939709ad4fbe0e782b4a7db12cc9cb92831e3e4f8e028878ca77b07449d893bb8d720f2a9d8c6ad03a1457e9de8abca02b4ec457443878fee457a0e8c38703a240542c29340a72b28bc44d8a60a02b0e1c34c901524533ce49ca5015a02a4e3a44dc1b11135405615881d124520e1c9a083c3277638a426884b30c96190c1d486810d62405284acbed1535405680a8d6f266d40563c0895f16d2331c84a93e30f4a29d45158a81148a29e41ed88bd202a10129f1ce71053a4f2c14f53bba6ba3b2c24983f2a12b08bc84a87150db63d4284ac7a514ea2a045f68a78902f02c401b41d1a77607448524305955e1e044ab8c4712be331c55f8e5107b6205a0e8c3870d320e1c9dd81d10d621f1c3e686af064e192c32182b10d021d443ff8f3b0db6116c98e822f1d7212cc73f817d024204ac2a99095274a4aac4ab8963188e207c1988a7514fa2a045448a4527c6143427b8305141e0aec6888f1aa7c7169c68b8a78a6372a243d28af6a61704f458751c78a3e49aa0e8c1d125f53e567ca8a8896372a1c53e856d14ed19d60a986748eab4aa457a4675829615520e8c1d1070e190c9f7867483a34fb41c386430cea12cc8e383c52776192c9f1930b0d621a6402781d127c612cc83886af0d02200c93b87150eaa1b5498d8d030bb62c6a98dd31b06ae09ec0c353ef8966471c93c84b3238e4e729f6c3870c8619d42598d6ea4ef49dc36d4b1ba7d62bd43c08b1b12ad4fae3d5879f150d4f8e2e58d0325d6050c3a887530c3919d61c386b10d5e4eec325864307521a0498e83c70db21b7c79d84610e5640ec0c193e9251219d49a25075a0ea4f8c15e531ba5d603fc36a931aa7d3172c2aa81430c394f9e04484d6a38f110c8e353e5a076061a9f1c1530aa94f8653e85b114f14f7e16c8a5aa7bb09dc174829696374ba45758abf16362a729edc4430b8e15429ddcb3727754f662a985570bba3c7a9ebcad117da2a429eac023060207d29e9cab71b8a28729e2d3c5006d4f465518a4f160228629ddd39327754f3e36a820b0aaa03fc01f53938bbe4e4a700ce01161d4f3617f80e8a79709ec17f53c987b635aa9e3ca5f1a2e29aa9ddc2b125f647149dd53c58ef6072415e53c3954e2a7c68b8a8aa78301f464c53bf9f2227b29decab30ada2a7a9ddc729273921b64368192a7730d8453041179932045c72853b7905e00da9dac1b32767029c4e950cda19a1e0a67fccff14954ec62b68ad0a75f1b6412e86dea75b0b1c16f8a0ca7571eac53f53a98f562a029d3ca6914a20b1c14453a3955a29645808a22a74306540c35395a0522a1a9b1c16f242d4d6e3f6841d0aa14cfe0d082969e8f1714722441d891e3c7a1c3d363070e4d6c94f8f4708394a7e3bb84b31f1e0d6479d441da6c64e54210838726b63e3c3e68751083a0efc84a8eb902563fd41aa4d1186da297220ec3591bd10e1e9b183a90d020e1c3bb877b096633c41e683cb06b21a8c35e86d90dbe3cec394872b02ee40ec68885cb083934469d192890ceb4a7c14e806f0f562a1464c8a76870f19d49b183a90d023444233933f07920e1c3518f3d27454e66316820b0dbd34466888f47870e1af401d845b1e8e4dba975c0ff273141d60a5817d057934469b193950d4619d46888f39266d344633a9363272a1a8c210868125d60efc26b827f272e4e8483a87150daa1d4436893a70b964d140468d11007d4e9e13f83bf0d02154c20e859f268a34460cd81871a224e96542939b8f562bd2688c1ab0f02257c5b48d110cc62a02688c7ab1a222b8a83ac3a90d0241d42e5939b27470cc45428a7f14564c445408f7b0f062dcc82953a1a6c64e5421092eb09ae4e5c221939fa4f24e76316903b0db54e6e04693999fea00fa9cbc55126fa155a9cacfeb0d821c9c40e53938562470a83ac5531fea167a33ad3630e5241d43bc8674a7231e3414e5075a0ea4d8a9c7ca85271b1e94579538b8f02255c62393870f4a4e2653a8a791a2e2a029c3cabd270b2ba468b8a9aa6c74d8c85253838ef60af415a938185d63cd29bfc2b5039200da9bec14f0f194dee3d58a84a6f30b349818a42a31703cc8c580eea6ef2bc49bac7a115ed1076210841d0c2d3d965348f650c6d4dce53f93110c754dc61b38a7ea6df3fac1e484670aa14db61b38a86a6d7063c52c5363a5f62cdc9adc58519e14d3e2ef8036a67f15ec6785337950e2bcc51f8a7105a20d8499b532f830a00dc0c087370fce)) (q (ReplayFast.packedGroup 6 0x136a96fc4b31c52136c90c84d2884b1874212861a9ef3074435892ef1ef2189440886252816456401b810319ae0d7c1bc92de9ef33de497781d10c4a4564a0589650dbe153401b815519ad3de697786250d5e1ac40e886811ef22044312940b22b200dc32a81030c4a06240bb86df033a110401f94130502335c94a90ef251e0de40a393cd00c5504e0bb819d007e5046140812f06453de6977862503a220447bc540fa81600da7bcd2ef0d5e07443408f790c4a1e0432a817705631b6c38a82b0a8031dec19242b192be2da43cf82b0a2b31cb48ac53538afa4d4a7bccf7914a62ba431281d10d02500432a8a6b03120cec9074f798d021e044ab8b230d620744312940b280219547bc818902ee1e7c36d8a3f14b229c439681b1241e00dc152832702060d7c190540d81061412a05c4430e561b62a03c57b09a5501626984db011614d2a00c62717a14ffe1258e28987f00f461f4a99a6924d2a031cae7155628f454c8a5714de288416181b100c541c651d8a6d036241c29fccae9147e2bcc9ac8a70a6d708e41ae53418f3e2bca678c34d167d0d665738a3d26d62b7a0e8c1d1268233c41ac53f78e6e1faa9fac33b14ad4fce1b38f94a79b00949e653e9a6421e9499e53d98ef6151412553d79bf209e4445534183a24d041ac53d1945e06c453053bb8f6e25626b1caed1ca22aa2339c4a70ce519c698f8279045a358a158cabd15362fb457441d18562074433891c283a30d642c282b103a24bbc714820d0c5a38a436f8547264d4ec63d28a7ca7230d345c0536b83c629ba075c0eb060519c61ac82b103a2119c9a1867107994d0e2a08e29264f0a0412552e190024fa296bd15f0ada4f5a964ca670ada2982962d3b115a546261988a86a1fb33cc9c85071952e28ec8c48a1ea06340c430c4767847e43f43b3861c9eb70d8453f4f579492063c5174ed794aa2aa45698bb5143d3b3e4ab8c47270d358e6fc831c9a8f2a5c6a392d697c31e8452a4643859a2bfa267c487092a1dc21acc64306b23b3c3218d63099d2cc63fa8d06934f29b455c89a7143d133e59881d1099e0d643218be11fba155c0808f17264d2f86598835903a20ac43e68be1253e0a047ab4be19fba41c497785dd05022f8401b4b318c860d645988ecf8aa2116c9934b3185623afc0e849298fea2cc2321c2b103a2190c4948ebf8cda153466b46d78ef2153436b4d1385023b3a66bc2811dad24a632181d106b243ac10685530206154422182b112520a0418e4929970a08e43168e751eb600da321ccd71252190c1ac81d1099e0ac434092c50b4e3f742ab90712592344c35e83cb0f9a3afc18a87510eca4d4401b85d726864b843c0930712ad4d0e57a93df26854d460de8264a6871e0c4ab8c47153a2bac2d393099a2e2afa689c9290c86133c34083a9257e344c96752f3a5e628e2689c7a715ba29546898a3aa5e71c5c51d52c992524bba962c92903a20a041ac82b1253e082418e834d25dd24a60e88359099e0ac49628b3727b204041408b4f0e6e083c18e835d04de24a413252c586b20ac49ad464386b207443218d44a56704041ae529f8aa2154c22d8101007d41d61b68a6c9ae3040c1924cd786b2074465fc28125692e2694086370dca41ca33acaed15ba295451d8a6d031e483a2a5c491092a19fa297c2810c564bdc0e58036884308240c3435989660d6421093ba88472b8c5208a5b03c629ca210c6ad06b10f3e5758a41153a2afc53989d714490d6625a84b30ef6074426782b107521a0429783cd07960f3c1ac8d71007600f422484210846025465f8b890f8e1f341938b37253e1af477d875103524afc9598f7b0f0225644ab896118e2311c63489230a96040c33a8555064a169c897817d277e03ac83a8987258e4bc49ff8bc719ae4a0431b8117193242bc27184e7044e01a41f08b2a8a9712cc959809502de152a959d2cf257d152e95f854b10bf1e9c52a454b896612d43c0895f16d225645fa89570ef64b2442f84970a960c940be92f3012e0af407592f127fe4b14580818f1411217e3bd877725ee4fcc0d592f1258a217c95952c5a502483c5344b89896614bc1ac81d10cda0ac40e88b8925dd41ce9b58a3e97131dec8e1854b17122d3a65fc4b30a5e1a8c1e5464b997e264a297c1d10c961084259931d096a14bc77d82b10cda12d4259852f27f24bba5e3c36d14d5192e34c84b30c961abc98e81d10cda4bbc3bd93f48c97074477d84b5096607443e687c7099e1abc1e3803b012a118498e864b07521a043368b370d621d4401290730b4e44bc5e380eb012e4bcc4ab92ab258a2a6455d8af526122bb2979c5a7188e139c55c87a7157d2f1e9a88bc6a5a34f1c5315073804a12d42598327012a0fd43bd87770aaa125c08192f727e605bc0d580bf01d63ca425a84b3178e4b8495593f712b2257c5fa8cc716d24f44839885f02ce287276bc2150649133e0e882b104f24d0c267846709a238a46fc8ed7263d133e26781d126861b2425992d105621ae49b78feb25e612cc83882790bba4cbe997877ca5a309e4321877c899f0744364934309664b4421084cf280a3fac9b79401280e50262599392900b065c402540784f21b0433681970d82201429a85d925dd5006158934303a24b4421084cf280a3faca0054058c960f1498f52d183a24d0c25992d12727) (ReplayFast.packedGroup 6 0xcd4340878312c6207c59e86c1031a514c2de5445863e0c7408094568b7b16f463bc79f155916f6340878312be2da4a28895918e2325c256943718ee23842de822298ef1a043c1895717d21eac4af8b6928c251444ac8c71192e258c40f8c4717ea12b4a1b879f022a2964a2f87db20d61c745388c77157a517427391670872202c1cd8135161d16f6a2f811514b1063619a8b3d0d82169ca2685bd24f6063495b84b528964ea20c6c5a724f6063451a85b1146212d4a258f158f5628aa0c6c68105c61e0c93d818d154616c454f84b50b4e511425a86f50b4e1eac8358a7714c209f4a24820d069a3be41918377029a3c52a22c35f06ce0db453b8a6104fa3be4a244d9992c2248c4ac8c7102ce3664300844d1c6906364b1881f12c2248c93d86f5031a017c02d8da980ba27b4300855b1b520e7a0c6c68124f61bd41fc944512b231c423c895f16d2514464b8963103e30e45fa81151bd60634a278a4ea88b49ec340944521f31eac87c544f86be0d9c53e82790d923be459a45bd8b7a4b52a1bc6f703a251522dec5bd1e0b1e7c51f4c77895a143c63b80b724fa3c1437c875b286d16f634087810b7a513419a86c105c6513aa2cc49f0c013c1678283e9273951164af8b6928c251444ac8c71192e2fd42da9444a89f1a044af8b6928c251444ac8c71192e258c40f8c3917ea0fe43cf8a01155a2b5c2da818d044651122dec6810f020cd436084ad289a2cf4340895912be258c6388b69103e4d2ca27945528b21e7ca30945f05c616f2a30c1af0e3e198aa2fc35f26da37e468945bd92be2da4a28895918e2325c4b1881f17ea088ca308abd0b7a517aa30c5a70a1e3c141e887d30cc1517e5568abd28ba16fc8b3883a8447258c40f895918e2088aa2ecaad07724c84a2dc4570c6d5166171945380ba016ca29839ca8af083401f54558dee11042be846ca8a7017402d835f06ce0e7c4ec83271a25513e340895f16d251444ac8c71192e30e4a27879f14b20454556545180260044333544f93a20b7485a544d8b4e0cd459e926d24f64a9c25a944b14fe3cf4198544b8dea5124106834d0c5a0a04689940b22b20c8c0a68036a8932cd4875527b8afe49eaa23c44108d949b63cf8ae0967b0cd4340926d0f4e511c59e92ef0b0a41843ad87ab0d922a0aa03c4b30a36501a9a5c6810752377c0e84b3d94762b9456e899f138227e41418aa90f0225644ab896112c631c45f48923103e4bbc3da90d115a60b8c3d58fc115064d2c3ed871d0e3e2cf41118ff0967b0ee42b58b3c9fe3202c21c8ff1161d4d2e13c834b06be41d49338c4f020205dc9a554478f4e28ec572833515ba267c4e089f924da1b041fc86810f02257c4b0896318722da49778b5b1802207c8688ad30b6216d42db82e315725124554818d0fa6198c0d79446a8931614830909b0eb60742a23d039044737ac23c418d85c616dc2da836f288a20f423c818d044608a441381e911d2006aa22c5b72071510e1dc86eb0c6d43462bf87ff21a149b619a868125de1e9c4fc89c1133e2b7452a8a3b1396063c16e86e30f0607444ac8c7b24da0454554504985ba1bc44a29441106904560c782dd0f062564638863b076231ec4e5895b022a4124145526d8b0a45cc3e6806f24d9510603f8339051950fe0a1943d823a05b2a1dc031244623441dd54398af64902a1bd3530c2d50d62848f04a8670b8c1728a08a8632a0438b8a82a85f274c330542d834e2cd43e6542b8f5629daa0fc7ab14892dee02885cb1d1d0cd619a870516f6192485287050c4a1954a0f87c71d1608e459a54298a462c0a74bc1a50c4a3a5c32a4b0389662c0aa13c505082a13fa9b5c1230ab12eae52382c714bd0cd69b58649284e1894379942910222bdc3588af50de619243408a4114b62a2419a86250caa0b740c48baaa82712cc0469412a8534dac97444a1902a23cc2028407089a1282324c64903a1509e9b592faa84b01f416d80cea847085419153fda1d615543bd86cf06454dae5bd92958de64bba7bcd3fd15e918562b68ad88a8b38a468144a395362a2c2b68a9080c7074432a819f03a219540c485450d5e1ac45bd868102ee067414084a328464dac0809295064a0d7c3f0837b06fe4fe43be8d0305fe12d405f861500c61e847bc542382ee508c1be830f25ea09d45a9873509061dc2a11c281064a5086080936a89470a040e884a306461d8c080877d007e153c2364c458bba2dd22a2cb7b03a21954622819f0a8941c654d83db15793de68388ae48a8b1fe40bb819d1c520a0478c8545064531160e88655033e31122a2c5450ef931163588b7b02ee31140ce8e291e32128e1408323063a04041be92f5007e09d439a84a30ee131162e493530466470c1be837f188a00da5bdc1d11ef22dec3128655062e507e3128751283b05dc36d4317862e1f1aa0bc34d16692dee3138f7903a21a0432a8189282e05dc5bd8a5b15ea06740ba8b350f8e1f343b187510eca0c9c1a7920f007e29cc236843d2832506e1bc8377006d2dee5bd92ce9d0706c47418b6b22ad2dee35881d11ef21954a0b81771df61abc3408281033a05d459a87c70f9a1d8c3a88765069e00fc236843d28320c3ca0d854916f5506e2a984b525564c1e4ab830ba60e1e9c185541985020c94132925ca82f1b240d38b34a82b1e9c57254139c52)))) (q (q (q (ReplayFast.packedGroup 6 0x335c3a48cd3820651520f7c79f03de1a043c08957188e045435e8cd312b231c49c3835f0fb61c543168215171e0a0473b86db088600e4371818d0c72176c0c4803525ed51b637b82b0a8cf017c02c89e507b6101a664c6811991334e6699340a8c3070c01b483f87aa20faa2fd33315c150de255943699a71b0c19a81150d7a1a043cf89a314022b8454d8aad19a60edc6d78781044e25645fa8b57022e115c7e941ef83de4d021acc6f906b107be0f792eea73b0d1c0d08279052d334e669939ca37f00e413c83470f77068495145758dca1bac3dd89f9133e2a5c55483b70aea179c405882511e200648df54558c5a502c9cf41f1825a4d240f8829883df07bc9745435832a082c11f542380321022a08c7a51501503e3d28a76a7b71e9453a41ef8b4e0cd408a86bd0d0207bc37186f9031a1e044ac8c710f3e4e86570939d9536347c556533b82024d4c9fe8d39824e18720f7c33503de49b2158c4410cd907be08a81ef25aa169c0c68359267507be34081150d7a169c0f7878112b22fd44af8b69056234e487584b50f3e4ae269cc2150b4e4e7469c85a4a73b0404a084d3988821b7436f872b0e5a49743bb85589a5709e4695803e85630ac454a8aa7202a2d5a158c20d0c5a0a047fa8d39274107be96a85a7022a1af434081ef26764d4c8758777096a1e0410a82b0a6770834316819505023fd40c38715035606fc9bc8baea1df18b48ac80368bfb1ddc2a1914283df07440f781f3895651520f7c5fd03de07cc77e4359868e09cc1ac45fd84f237e41ac803f0202508a1acc20d034208fa08ac11506b217f437a92ce9ef33ae43e54359822a0d649674e759f821d562fb880b08e623c409243598bfa074408a83350d8251941ac85850f9a45cc09587ab007e0d345424359822a4dec19a86c1022a17f43aa81d128ca0fe48778a571cea3bec56a835904fa3be40aa8377006e110c3958e3318f2083459a4e75822a17f419a86c103a251948778a570eaa0fe493d8ad506b209f477c8e7506ee0de43bb940e86b328f416a8adf031e2aac57389fd134229bc7bc835903622db491a83b90e3a227c4528c7b12460a2c4ad922d89763532877ceb920721f2459a87511fe91d562d3927b0eaa12d49bd9449069a083468982811fea39d41918103233541ae081824b0a8939d61bc8377006e110c395933b0db9368e31682811ce92cf6018880b11e62cf25dbc71d07c6198259ecb0f093e368a2fec11526810496587849f02be17f208ac335167a049408a86f524d9045609283350d822cf408a85bd176e161493d9039253626225dbc335024a49b20c6ce2921dd049619a86c1167a04542de84b3024a161437a81d10f9a40e426991730a4648b2092c3350d822cf408a85bd0d0206345db86e30df21d6c3ae8e5b1c520494310906b1472294c16e8d9aa0d70cd436086210d0241ac9558b7326954b7652289cb1455188671484b32826023496e41258a36188409290be976f4b5459e8115176e07440c683350d8216f4340906b8d861e7c87c89a3140228fc8e4895f16d251848358a5920e651aa835ca3f2392258c40f896112460b8c50089c513460a0ca2f9429144632040b3906f07360464835524184f237e4a224bb783a20cd4a0386c0831b063496a45bd8dee110425483bf0b0611b20c6c3350d822cf408a85a7031a1a043cf87d3147e47244af85bd16d22eda818c219007d267602d805d0739264e8b992eb0f1916f62d3943525710636259851b0af63044920903127b61d6c3a881432739045659e86c3066a1b04340811513ea267451c8adb154e4b543da86f503a2519493d8ad10f0225645fa8c7b0f563e0c540946714a6063c16e89cb182e08a48244115831a0cd459e86c107f21a042de86f503a2519408a899b13e22a9493d8acf0f5629fc4c9929b9fb62d124c9c78112c2248c4af8b6912b22fd42ad8e510bee113494d8d8693130cc453f41158dea0744a32868124f604545178a350f0225645fa87ab1f0628aca338a270f022584491895918f631c44e689ab13121bd43da86c31f820b647298835128a1bc471a8639087e01dc80290a30511045693d86f503a251943da86c30d021eac08a89e1132629dca338a491eae51ae4e582e3239225646388c7b050e256c829833908aa3f4aa33c6f51d7240e413c8db7166a1d4410694671c65045687c86f50f02258449193bf02294a6e38e8f0588e619826c3c55b166a12fc2fd85f70432361a08ac78112be2da4a30945112b22fd47c18c71192e258449187ab0f6a0b8c08a8fc120d60d7c3ea837106da4a6c330855b1e0a51a623985f6a8cf151c19154658dea1104254858908d9518e1988a7ca8a71104a27c4a908d94a6e81c8a45148609f477cd4451df24a6a81cceb90f993c161718b35043240e22dec33524da16f47824c77977236222dec5bd031a0cd459e86c10d0247244ac896118e2248c9a593bf18ee47244af8b6928c251444ac8c71192e25844918bf505c60fe43cf90f9022a29647e08f8320d60dc43ea945f0cc21bdc22084a908da156c2fb84731da141ae4ab8be90f56258c40f87db04461c747f845bd85c62cf419a86c1095a50dc34085bd0b96171c835944d8f3e2802835cc770f06257c5b4945112b231c464b92e90f3e045401b8a59042637e413c945f063a41ac1bb8a708b7b) (ReplayFast.packedGroup 6 0x2a6608a8a8915b20cd45718aeb15ea1a042ad8585166a2abc10c878112b231c48b18a991afe4554340878112c6207c4b0892312be2da44e389a5140a0fe435e8a4105c64a1c66992a702ca0cb43008ed107354a9e697880b107223c40af9458a2c72abc5448a5b06524ada54cc68115ea2abc10c855b15121ed45718aeb153245568198a9c95332b643408aaf0f02258c40f89611246255c591895917ea156c57189c7134a28141fc86bd14820b8c44d8a7315320ee46cc92cb098628940c4806f26712a662ad8a991f8205941968601073611d41b18ed186ca3b4254cc27718e220d44a286f10c72062454c483f8842463c08a8ad915ea2bac19a92a701ea04949ef83051a021d6c3e6430594b61a045718af115ea1e0c4ac8c710dfe31ec4e389a5140a2abc6bf811b0ade34bc3dd86bd153a0edc1828c99096a01dc2a88b2d086a20fa3ddca5b15c6290495f8615831e455208dcaf515e21a043c1895918e22b8c6bf8a5b0dfe31ec5fa89c7134a28148de904302350496364875b1de103d608a8af1066a2b8c57a89c7134a2814340855b0b0a162459a858b0afe2abc10c8ad90f0225646388c7b1afe03d452d93df200a46f408dca9d0d7a290495f818f0762510459540f58d0204545578af50f0225645fa87b504f203d4191822d16ca4c7a07ac11515d60cd45718307155e086457a86810f0225645fa8c711afe0a0c30a827901ea046c3dd86c082370a0c340878112c6207c4b0892312be2da410c8307138e269450283f90d7a2904171928719a604940b2811b073601bc1af8670824b34bc4058ff1107223c40a0812499a71c64330847b1ce918564d28a0522c610e2210c115066a2b8c5758af7199225c49548f3915ee0c9c3d08af115ea18540c686f9047208d41a38a5b27be10846698d0288432bd4340878312b231ec57b87a115e2063437c803d096615ec4018287031e290435e92cf0ab2110c25787710e2a1b445d781ab05021082967c5472731185657b83270f422bc457a8aaf259e4c1c371875b0eba08f472d87bd26761852983caf7064e1e8457882150c5a2e145578af50d02515433686db020611043a88753064a37e40a3837914b618745398ad9241e4a242b68635240d4b3e57b83270f422bc42ad812f1cb64adc6fc845d0cd94ade3408a5b27be1e0c4ac8bf518f62d5c1438a9d031e1af452052a9822a2bdc79c811515ee4abc953c2150502344c191814d02024a6e72d9454999304546648af49a7315fc3e3875d1a722c827b9c57f1de12fc631d8bf100c93afe12d831e97fb2ff440d4e558b0a3404658cf8f0f8e2c8472a8121250645ca64bd06d22e50c4672d872d1ee507be6588958822b0c449678335062207bc08a929b25e2429435e8681192e12cc2c28ef10eb6074436487cd064e1e9c22b8a54992f1e042d389571d7e25844918c4712b231c43da87a7192e27e455493051b5e347c2e28227254d4a6e188833525e20c4494d90a4a54f2b4c7ea86f1237a25142b78834a53707bc3408335022a1af418892a7253612cc68185511c7a3bec0808feb0eb6134c8b986c9011e1e042869306a5371af43408ebf1df61e043d3895918e2325c3da89f915a62aa46d78d1f044e4a6c2b7856b1fa54a9e2ad85850f024bc494dc95917ea3afc3d38b5715513afe3d38a969bbb0ec408b431183de0c446ee8ebf26f549b637a81d12072367c3b194469d7f1bd40e88ebf24da511c3b187c6a4db1bd475f90009bbb045418881ef26f61bd495b8b3524da5122188d2a703de045419a8ddd06224eac37a8ebf05624a6a75fcb350a7e15048a143118d021af495486f503a20c4425987cd0f8e45cc19387630256511c81c803f069a507c22bc2d917490c4636187b50d7a1a0418887ab131e276453a8a770f020edc6d78959022e394463884571a3d0c4634092a90f02255c5f486f506221f6c1af8ebe86231c541888441171d0c4637a83111df20554a2a534196ae347c5cd856f26810c463bc86db06221f32a1acfdb0f9d4aa637a855b166a161429f85410f0225645fa92a922870d3410691430ef20c8a6eed2a703de045435e83350d02377456d8a930f02255c6238d1728962ad2936c7770f8e08543a886da9bbb1a0435e946f24da1b0c3da927b0f0225644b08c711246325c9df87ab21f2377453a8a77076e347c6d78fd528e5377637a87c70f9a1d446ee8da2a4db1e044ac8bf50ab649b4954c7ab1d5d4a9e0f792a7286a49ec9545435a54e07bc2d386f5022a12d4a1a85530aa211047c7875125d65152a1acb3526f64ade13986f5069a50d2953c33503de045495b947124f64a9aa38c5a7289712d4a2593aaa56f169c95b946f8dea074425985851a0615443e687c722e611043a8859f25d60d343c652b78d021af437a81d128de51c493d92b6a8e31a043c0895f16d2331c4ac8bf518e21b0c3da86bd192e49eca3894670fa643e45f68a9f076e36bc68f8f8328e7045c9a05471951a16c4548526d966a1bd42fe926ca8df169c37a84b528de1614681855109a645cc220850d207241b2a37c5a70f0225645fa8c71096a1b0c3da8c9724da1eac53a8a7713b20edc6d78b571a3e045c22bc4572683089c7e952f780be016c300526d8dea51241a68ccb84e650d20f7d2ef03de4d022f9c27f0be507be19a926d25d21a0466581ef1b46)) (q (ReplayFast.packedGroup 6 0x1f92402c3b118ed0d6637b86f91cb609e41a481011a56323c0bb8f01053a021c1814169996203d4182868106b23684316940b02d21af41f9878112c6207c402853726ba09ec0cb94550bbe2dfc8e182bf05d20d7c7aa8aad154629dc82d8a129eab1e044ac81f112c6207c4af8b6917ea31c4795806f053a0c9c7ef84a3202a12ec1ed93291c6a199c6f5824520153cae25f84c109460edc628cc5115c12016043827b100907c68178abc82d303d4394862d0db6502c0bb816904f651542ef8f2b16fd05a636083f91b4203d4394862d0db605dc1ac803b03e232c41828681010e09eca2a85df02d24bac0988553064e12d499c8f5523861e0c1af8957164641a499b8fd5266e1e0c4ac8c31205e258c40f89611246255c623895f16d230e45fa8c7127d24ccc3de86350dda3dca834caa7272a29da817c7a514f1368607a8ed11b41402e3c0896118d242c44c38957188e257c5b48cc712b22fd47ef90150946457ca3394511c5e2fb468b8fd5027e11fc511902f15ad3f7e7728b5728bd3f562b690fa9ee742bc615941126664ec45de9443133a1e948b392a7201628aa1acc359007600e410a8d2a86b307c407a8c7906b23dca63cc1d10e5200fc220944718f21d8c3f34f7383e207443609453007e3b4607a8df78e523fd20f8c0f503e20c163f8830483e332c407a8ed10d8237dc097827b03e13b969ed8a9a9da332c407a87290d7a3b44772812d025e18b4a0586db0db205dc29f829f1e570c0c89891c29b4f11046d34ee5987e368407a4ed18d7a32c407a87291bee04b40978f2b05d618b436d817727960a726fbcc3f1b4318b49de4cc99f222f8c4708bbd1a9932c607a87f90e5217243f24b4ba81e2ab22bbc0890aed2a669008b2c91db01dc21f48e9a72e45ca463cb4b0f9520ae31c843f0c6d1eee41588d08c83291416f8a0e8c2b148c269457789661902200c2d914a50cd625a9068862b12d413b8fc50cca3edc2eb85db00690c166d08d9e848f068401f4223a2f20f845b382a8831b23b40c641dd9bee38a20edc031122215da0c3c2c7054d046e10a8186822b283c3d28a2281eb04542008af501ea12cc2c28ebb064e076c3ad81d10236296c9ef8ba48237100407a85851d76076c3ad81d122e61ffc3b284b302361af41828295280a022c14985d70bb6008c0fa81bd006d076e2c28cb081eb045408d86bd153a074c20083050b4e0cd45718aeb15ea271c4d28a050d022abc1db81db15b236bc3c0895912be25846388cc71246347c7e08fd5044e34bc418882701ea296c64c807700fa474a07ac335022a2b8c575811b0d7a2a7457a8aaf0d020c1420081db15b21e044ac8c711a3e1ed42d3896112463f546d78227134a28147e08835128a1bc436180f52149076e2d390d10b8a4f7c8c98abe8237045419a8af5060a1004360861515b20fe452085a715c62bac4e38a050d020b8c3c1895912be255c4b0896318e22da46238c691246207c9a5811b097212cc2c284db1d76426c269806f064e2afc2918a2502ce484c474906f0bfe034c066813d048e07740ed863b0cc6488c23b88c70775046e19a811515ea100430a811b26ae3b442008335022a2b8c18a8a988237045419a8af508021b0452082e30d021e0c5578ae315d62564638934b18f60fe43da89a5140a03d452d92bf031e272c7ef845504fa046c3618cc920920d7c111411b95ea290434082e30f06256463d87bb02353326a328ef881eb1004182834b024a2cd429f854101ea1c348a1461594822b8c34090d114b60b743c3895921a2296c3ff8c7b124a3dcc5444401822a2bdc79c8681022a0cd457183050b4e185435e8a9d19922bd43c0895915ee2bac6388ee510064d2c4ab8c470802296c9ef930906761e8457884b30bae176c01b82710e5a084c82e8e5b0b0e2e9282ec77120ba1b72200c68115c61af454e8ee509661004a028e2906b24dda200cae30b4e2a7457a8ad90f0225844918ee5096631a407c8a2505ca32040b3855b0bfe45cc03780d308023cf494e4ee5955e0edc9444cc98c2a045418286bd153a2bac2e28abf15ea169c34090aa8c2b045430a931a86870d0c7724615866a1b041fc811514822bdc18285a715c62bac57a89a5140a1a0466492ed05c6247c4ac895f18e231ec5b4934b11c2185456c91551e0a2894a14914114b53c1664081670ae215cc78285fea2ab169c4d28a05155e510c2b68fc10bee3c1640588f1093e11dc782461595ea2b8c976895915ee501c2e385cb006e1a0455792af286e18546fc91548c2b2b8c63d8a4115ea0b8c4e389a5140a296c95f86150f6d455613c943704260c8c695854d02020c427efcae31482063c575895918e218ec1d8895f16d2271c4d28a0514e62ee479f483f8a4649aa210c3d10ccd0c1608a833515c6108441f8305062a0c9c57a868122aa296c9ef8fdf0f064334520895900de31c49a591730d024f7c3c189590d7a2a745fa8c710f6a26945028aaf214a1b0c93d8ad922c615ac9a05155907e108408a833515c60c1418a8ed1a4da429218acaf50ab616142c48eb922c50c1641f8421022a0cd45758305084220fc1a7834d166a3f6c38581d106960cd42598d0325be154471e8315061e040c360843d0ea21d949a88036860b3f6c385834d166a0ac457a834b27be0c1477d8ad8907f10848c7883f1d76) (ReplayFast.packedGroup 6 0x1d6c0e887650ff205a434086c11ae60e9c1cb8e15237e25644af895718e22fd45b48c4718a234ac21b900ba1a23c1e8af87a11e0e2b5a695d1552015314625a8b631d96154c2a8837d063600dc21e8d2a872f03d4259839728090e9e6b986c101ea182c3a8914f0fe21d943fc81690d024de43c18959074e41048aa83971b9a31421cbd14f096a2d8c76585530aa20c6404183970efa13f405c80df01ba05ec0c081f4a2ab4b1457743a781ea1fc4340860b0ea2453c9bc8d7302d212cc68185510206020c8aa83a7086e37366e68782874f1fc43408add15de295416c878106820e9a8aac39709fa453c8b74d7381ea1fc40b486810ab635cc70a895917ea402c21b90d18f422ab454d83b726414106868904122872bbc52a89f91382267c3db8aa8a1a3266c4f889bd15c22a943db8a50a0831e8455691bd153535ce360875b03a21d943a880f50ff21fc430581691c52160c10c8d731c2a258463483a7034237e49ce931f27ba0afc17a8f2b80de38be71787a11c732b5c5388abd1bee288a717ced115710e9e4b1881f12ae311c591895f12b231c41d34dcd8f42268c5008ae9153629c455e83ad92be2da41ed866717da1c644ab8c4712b231c43628e2f0c6e0eb45b743a796d21fe43a887f10d02453c8e1937906be0df41bf8dcd074e10de3d08ae0874f1e844d189c514022ba456b8a9b006e29c452c8abd07b6468c2379199246a06cc71c8839075a0e9c21b8d2e9b9b2b9455c8bbd165535ce2c18e290b0e1b0407a8b631d96453c1af837d1ae603e40d0931f099a37326b9c03708de0864360868126f21e0c4ac895712c631c4591881f16561e842598a7114b20a9c91a8097035613fc286819527a92cae56e8ae515de29544fc89c1133e2b4c54b8a6d244235cc91a81b3128d182e07a8f2b0c162cac2e48eaf8afe4052595c0f51e56182c0b48eaf07f21af486885a70bb21a043c0895918f63954595904122863dec3c0896112464efc4ab8c4712be2da44ac8c7b18e229fc4c789b115022a0c53e8a7914ee264c5158a4526e63f046bf8bbd0dd24a1c73484bb254d2cae3c0895918f639542ad8b350432304c5959143a2861ebc56e51438f5e295451d818f1a692cae3c0896112464efc4ac8bf514fe263c4d88a7d267a29dc5228fc107720ec48218b2aa1a303d4795860b16ee3abc8688169202a2cd460982190d7a3954340878112b231ec3f291c30e6e0d7c8a187af14aa28ec4928adca2873dec3c08963103e255c623895f16d225645fa898f13622a044ec8a8314fa29e401b8a77145629148b38133177a4a1c80350d1896a31dca138c4523861cdc9924eaf81ea3cac340878112ae311c0b48f4f1d5e169c8689304a2832b6c68b8ab4a0832cdc8208ebaa1a31ebc9c44da1966a1c346d050698e6e00da757c0f51e56182c72a86810f0225645fa8169202a156c7574d8f820a363a80ac7e50e922cda757ceaf0f5e402e56e8aa916ae2a5a757ceaf14fd3d3e25a8f4e8c1705a497d4425895a1724212914d0a523114305803b023a3a3a7efc3810fcd3f5639b8f73870600da7aac4b31e9f176463b8c4523861cdc01b85d902a205341cb85589e5705a407a87f125f53c16572899f15a628ec50f88e11e093c1e5748aad177a2b846bf8a01138a268c54d93a1270e0f6c5f683b70dd216cc333824f022e20ea768cad3143e29b46fbc16723f5369e1948456872f509ca06416981ea0e5c3ad81691a0e1ca45a787e491d30df46d14169872e03d4394875b18ee1bd437181690d0231143f285a70bbe4e2c35e89930f4a23a499b4993a5ba29fa474ca07006d1d8e25986d78aa61e3426d439781ea1b5c07a8cb101ea1b5c4748763072e12cc0e880f50e52369c2a994471325369e1cb8ed11c5123a61cb84b301ea3b4471486d721d510ae65885dd095d0f3601d8da6872f0f3435e80f50e520e5c21588e9188a2cdc6d0cb350b1209cc97e48e98afe3e3a215c0f50e520e5c63b842b079a1af4340878112ae311c0f88ee51962169c4744cb18e521f921cbc42b079a1af407a86810fe21e044ab8c471dca0e5c8e185a70bb207c4474c8e918f3345c57448e99a2e50421cbc68102d20f3435e80f50ff21e044ac8c7b17ea10ac3f883570ec607443948397288e51543168ff525d6051c1c193bd02624de40378f2b155a292485b8a768def1e9452e442b81ea1ca42158da2879b03d476883cd166a2cda36bc5df28a90f3607a8169079a51542ef91c307064cdc3d29311117a29121cbc7290c5a1b6c36c8183072d0f3676886c103a203d41e687f128ca2cd4a1a43cd82d23b4407a83cd18f20404a2a837f19ad0f3607a872926a63c641e68c450c434bd43f343cd856203d41e691c308570dfca2a43cd8fc214fca2287791e750c1636b91c282d305a41828e5b0df21bdc1ac862107910c160b481d1060a0d6601c9412860b074425980f5060a00f4220858318f223a2182cdf7007d05a607a872902d21d6c63b875d060a1af413d81970c5a0fd478387e70fca177c01a93e4860b1a0407a830519621ca40b4875b18ee1e044ac8c310dee396c3ae86e30d820d641e68f73266e36841938f55004214cc2158f4f0fc93d5613d80871eaa0a727b9c7e7188a44c26d0cda10f793d56316827b02ee1b843f285490ef93c062fd93b09b431e9458d4c778bb2))) (q (q (ReplayFast.packedGroup 6 0x37e401f831b03421d9a1a0c0f506863954305810f04f23d3c1a0864b0b4e177c2ba86bd072e1b9e1bd911a8aeb1a04360878112b2257c4ab896118e22da46238c69124615d49df899b15b62a4c55a8bed07b63a4c85087190cce025c5b781ab180629a2325c34101ea0d0c72a860b021e09e47a7864b0d7a33c41cbc4370d021e044ac896118e231a49a5942906063d9c8b187a1072d192e34086c10f0225644b08c7118d210dc2bac4b32696501471485830f4206841a3939d263e4f7415f82f5072f01bc71c434181ea0d0c72a810f1e9e182c0b4868115ba2b944fc89c1133e2b4c55c8aef0f0225644af896118e22da4634892326960d041fc86bd285228ec782909d143e23842d985af02ce0e5c2ad85710ae645cc405806f161e03340d784e10ccd0e5e0b3895918e223844b1881f12c2248c6cc8601093e23bc4788839101609a48824341957212cc36094051c52160c0d08347273a4c7c9ee82bf05ea01bc768410f81ea0d0c7a7860b02d21a041cb83410b4e17243c0895912be255c4b08c7b16d2311c49193bf0aea0fe435e86e71656043c56d8a37159e2ad4528928709ce2ef43258aa51f8226f44cd93230bf617dc09a844d1c01043e2e485a70dce2cac2ef85dd021e192e2ad8f6c821f3dec3c0896112464efc4ab8c4712be2da44ac8c71132a192c08789bf14a62a9c56880370dfe35fc1208e7509c5043e7bd864b0f02258449193bf12ae311c4af8b69187225645fa8c7128a22e246bf84e7097e39445de904f076203f42fd85f7021e04d424f91ff11e2289c37f880a97132a8c5248f57145e17ec2fb86ff20a60594226943a932b2adc54f8ab3132a26dc5188d7f1f824a1c23c8cd3254d1b9e3c0896112464efc4ac8add15ca29544cf8a3b18f2063c3da946a8aeb1a0407a8343072e0d042e485df0bba169c7a7860b02d21b0437390691b423db21a0c39701ea0d0c30581690d020d0435e92ab12b22e242ba84250ab6450c6288cf186f6470a2bac60b06821af45c4839701ea05a4340857516571e845958ae097131d9407a4b2ba556256463d8c711ef61e845c489a3138a28045568a59147e51741d886ff204a39a22bac6812556256463d8bf515ba29544fc899f15a62aa451d8c79031e272c3da8f6d1f062cd410c904886830e5c07a83431e9e182c0b486810a721b040e983410bda15d46788b2b086d33c62bf8f6c96572cac3d08a9a96571e044ac90d118e21e844d18a01155a076e9d0945d076e1ba408b81da8aeb2b745728a5513f2267c5548a9715721e046d783b707b625644af81911ac6045c6388bf5198e347c1d9857503b50d0607a860b06821d967b68b350e1a33c222bcadd15ca2b4c5548a9715724c141ed83b71a9e17bc6b143418d020e5c3c08957188e257c5b4895918e203d41a18f4f0c1605a41a08f0720810e5e07a83970bbe17741a1860b1a0e00da1cbc681072e1af407a83431caa182c0b487650e6a4bd48e1439781ea0d0c7aa8e550966182c0b48681165617242bd85511fd6115c70a895f0f422da41cb445795de295419d8456965703d41a18f551caa05a434087811656169c7678d4696571a0407a83431caa3d543c0895f16d2182c0b483410f420e5e5748ae11536296455e8bed05b21c548a78dcc86831e044b1881f12ae2c8c4af8b6912b231c456e8ae515de29545698a9715722fb416c871506821fac8a7835f1a5616bc59543438c160c1c0b480f50d021fc43fc83970b4e17641a1828322be1e044ac895f12ae25844b18c7116d2311c491881f277e46f41fc86bd19921e844d189c515d22b845568ad7157a517451f8fc109ce0b8c9438bbd08f2202c9858ff088f31ba423c4cc98f0225844918957188e257c5b4895917ea31c456e8ae515de2b4c5548a3b15724554a2182e3199212fa8dec6810f02255c623895f16d225646388d47201645068a08a92a2bf09e407a87e10bbe1774259932e9b3715049ff434381ea0e5c2ec85a70fe21fe40b4868106861e044ac895f12ae25846388c7b16d2311c49193bf0dce0fe435e8f7b18f21e844d18ae915c22ab456b8a59157a517451f8b891cd21bfc5de922c98f32bbc52a89c1133e2aa48aa87b68dcf1e044ab8c4712b2351c82084a322be1e8463c434381ea0e5c2ec85a70fe21fe40b48681097238544ac895712c231c463d8c4712463cac1fc86bd06860fe425c84371ef617642d387a11346280456b8a59157a28fc83986ff13964b343739223077623440188339213e0a321a1cf7b18e22b745728aef14aa27e44cf8a3b15724b0c4708d9b031e488c37583429e5734ac767c7a11d9d35ce38c8b6f0ccd34ae4ab8c4726090e5e07a87f10ea21fe430581690d02453c1cb83f90d7a34ac6b98e151e56464c07a895f16d21af41fc8751229e1fc434087a1134627145008ae9157a29c451f82cd0362199c1f08bb8a327257c5b48add15ca27e44e0899f155228ec53691551ac6201616688049e57453c25a8b631d960df401b83e91bc135ce13c86bd0ea2453c3ad81d10ff21fc42598e15285225841818f6718d235cc7959163a2e60a6c0cd8e289ae7453c5b180b9284d34ae07a81690c161fc43a883970d7a1a043b2d14f0eca3146955895f16d210dc3d08ae914b229c451f8dd10d8a272a3b2caef14aa0e9e19d8674872f03d430587510fe2) (ReplayFast.packedGroup 6 0x48ce0c48b9aa45b48a465192faa40312d428a8037029a0544a068558a3ff1e7c56c51d3823e024280aca251a6e296a805c7a514b13d9e69b8a249d5b3cdc7568f391d5f2bdc9b693189d5b3ce45564e8586624d5c6768a7914ee29f450785b12275374e3d290289a7329dc7568a9e9a071e9c5694c7588d6118c3ba49898d1a28da3c8d0fb15ad1e2e95c9386812b018c805809509663a142c2878b09ae340c269811f03a22c5c9f6409580c6402c4c487ef1d5e018c35d809481d3390450c4095a3a6402c0318989165e1fbc3f482630d72085c5bb8025202a162c898838518ea051c04a80e90f224cb2074c79701d214c24c4c0630d5a018c80589890ffa34e24c4c0630d76018c35c80631ece474c6e9851913113d9e03186bb00c61ae47b3918f95023e663d58aea93bf14b47cc498993120cc46768a77145629d453e89df141d3d9e80580630ff63d9c69ccd39231d3d9e031900b0ff6474c340898926ae3d9c198855b14f229d453e8f8f07b616c4a188e649d53296c54e8ea914813d9e9ab833114f229dc53a8f6714f9474e03191bf2015471e55c902d15a546fe3fd8c13166a411a8deca87155a2bdc8c9cad7144629648c5d36d211920164028a22a2c72abc7208a24a2bf12cc2bd851d09a5031613d80c4a2870edc54e510b846608d414e5105831201bc989500b80c64bec651900b263543be62e889aa1a3022c17c8525231541265188a4b05aa36f2820c52b1f31409602b81752465374e25a8dd309fd402e03192fb19464ba27b3c5b1100d3d565408f0f8f4a2ba2783c7ab155d374e27e80831ba53c165548717155d3b4657287a115d13b3e5438a9b147e043c5384ead951629840878a2e9ceb12cc2c28e3c8e1f1c3c2c487c69cd32ddc01b4dd38aa2374c2ac4e158142380616782a89bef2e7c4594dcd86c242326d0c07f11d9359e05380772215358e388819d0ca9353e3d78a3a9a8f29f453b8a45176a283a695cab916b2287a678cad302ce287a669c1a5268d33261668a6c98f329f452e8a791bee283a628c05126292e26229945a96d706849ee4b2b8e7e3c3a4cad3531ace15424b2c0ff0aa924b67ea87e886b72ce4117835a91e3051c0a880f0900b2ab46908a588fd7199c18bc93b1082345a092c7f11ca9043e1ed80f591362dac6b54063821e03d409283170fd617742ef88f1100a189c031874911ef24b401b48f18de643ba402c0f5100a0c5e38283168fd7043c09280f511e223dc402862700c61d2497a87ea91ef03d4087812511e23114402c75b100923c6312872911c31bcc26a43178fe20c5a402c62700c51d9e3848c9f02021512325c6252815049608786af01ea192c2ee85df0b92049438287f1166e2cfc59a8589046a12bc215d0690ee10f3631287290de60f3421592768c97043c32480f5024a1c140ed8b37167e2ddc59a85890b1608e432a877723863ab46c7460b834e38a4a024125821e192407a812525f5170609f85c0824b1ca437981248683340c8b9814d0f19049631289650db5043e07a81250eca043a182cb350e1a491a087c10f01ea04941a08b4f26ce0c143ad8d06860b084c39b837d22b20c1436e4437969e109639b88e8868303d48e180f5024a0df41bf8037068231121cbc44302d24dac58a418d888606321a0c0f5021e04941be837f006e2bcc3ad9361088619b2092c10f01ea04945428341072e2d745a7439783b60c6a1a0c10f01ea04943f88a8506822d3c3f1831b0687096c719853f1f1d0d0607a81db150a0c6e3d78aec83b71fc465841699cb6502a092d38f021f182c1a1810f024a0e5c21b839701ea182c1a085c919e20d0c0878125063605a434081db0d820fe4212855b0f02257c5b487a1134627145008ae9155a28fc53888052641076e1cb80f5068217b43058343021e049418d8f4f0d0214e435e878112b243444af8cc718e215d43d089a3155a076c54d457593ea115ea3389dc872f03d430583410b9233c41a1810f024a0c6c7a781690fa21a0456e8ae513f227044cf8aa915721e045778a6d12b2257c4ab82cd18e22da46239443177a0e5c54b86bd084a28ec2ad81b11ac6199c1d88bb8872f0f6c5f683b71a3e199c1278725022e1bb447b434181ea182c1a1810f024a0c6c7a786810f0225644af895712c231c45b48c4712460e5c35e84570682177c37384370b4e1e842ba412598262cd40924575a77e11644d189c515d22ab456b8a3f28ba29c42738fc1250e11e45de80a910750d0622b83970d7a0c6c07a8343021e0a0c3058341086e03d467886811e9e0c1c3d0878112c6207c4ab8c4712be2da44ac8bf518e211644d189c514022ba45568ad7147e517453882e3250e11e46e88bbd0e2a1fac1af91671fe111663d08abc88af0e5c35e83f906361a0407a83430f0225844918957188e257c5b4895917ea043c7a7860b02d22b7457289f9133e2b4c5548ab9177a3e0c22b85a71992361c0924457872e1af41fc831b0d0203d41a18781021e182c0b48cf10682464a1cbc31b0d0203d41a1878112ae311c4af8cc7021e3d3c305816908ae0e5c1a08436872f1a040b480f506863d3c18d878112be331c4ab8c4708ae2da44ac8c71021e182c80583419eda304c59a431b821e0d0c30580f509660d042e4857b182250e48e3855102060404360816d0c3a1d743a984590fd6)) (q (ReplayFast.packedGroup 6 0xc6c47e9377050603a419886bb03ae40a43fd8f890855075e14181d706621fec8fc86bb085733fc85241d79d5e2b5a074c31b11fa4ddc2ee85df0fea03a43568d051bce1e5455e8fbf0a5a0bec1798ece81d30c6c9bb87f50bbe177447e85a7050603a476e899910a6075c55a83b3951a0ca482441d78b4e4ddc47e85dd0bbe1fd44cc8329085626f456791411526266c4f88a37194a240c483890b07b61a3416a8bf518f6331c5b4881f050e256c1d986671fe634bc12281d70b2220e2215c7f5271616242c58b35095e2c8459f82350855266655e803715c22a6c39b83b70d0a345c3f3890304aa096c97d8c711bbe4172074c7f50bbe17742d38fbf0fea0ca46c389a70a62379c3cb86bb057e266407491411436240c63d8d0a81d34a6407489491121361e5598037142a2d741af8ff8934f1fd435c8795057e26641fc89a701d22b3c50d913b0ab61ebc7c78adc81d30ca494c88911132311c600892309c64efc1f1938b0ab603a47c18d86a7171f1c7c786e312da353a94cc3291a16249450449a78fea0ca48fc89a71f1e1bd43948b3504e61db24d3c7af134d3efe56b8a23006e0ca47fc87371be93c1e1338fbe91fb4ddc55688fd1e0d34163fd86ad25321e4a47ec8fd0d5a4a646f348fd8bbe17743fd85a7154a23f476e8a8b10a628bc68286e30f8e2cfc834853f166a08bc3d78e331551214e3fd88529dbb1ae42968de691fb1fec1948aa30506284c16b816711fa47e451788c5124a1b8c44c87c712463b7247ed3b911f94dee821882aa6ef1ed43d28a7914ee2c6c79c8a7d0b4e44ec507833b0f6a17742ef87f5006e1cdc3f382550702297497d82c126f64ddc53f537b900e29d435c8ee10eda28ac37188c4a6f31aec3b653779ffa0f329b9cd0b14313c2629484ad1e114db603f84be86371d3454287a50e9a2bcc3a68a852736076c18d4bb98d0e2ee26a6c0071a994b5e3da92d6a6d71a245f65363803e4d8a7a1c3071e85409625a9024a4c30e049304d838d5e360a6eac6af1ba94cee3428bec98ef1ce463b862923e632343f285e326754d863ff8c131bca411a9aec7390fee1f942e486290ba61f9c0aa933b806a19fc01b825b0dc24b9c22f8d68a5270a9c05480a72525409e16b90269fe326747f84b3d9f222cf26a6cf911a9938663428e18a5af12e496b52db8dda2d82305c4b30c153fe616b8ff89eb300e499d41099eb20422846c57f21193a0e16a8e82a4c31d1493051178c564b6a635c69518d52d0e13c91168d9f1b3c5a14ca58ade32928e8c68d23a10e5e2ee83968ce300f4338534b89a24fb265ac55d196938fe3518e3ea3470b648d145778b0e15da18ac2eb06290c4601c83109e8f141c7a34d978c56365a9a0c4b11a3934fe3118d3ea67b1a0c3c3526f89be49ba77bc5cf1ded35863138d609cef18b473b4d63860e4fca27ac6271ac5112e24884f480c309ec03043a388960e8a499c623126513e627c8f34800708f4001519786ca057c8cb4d7d80fe35f2997c05b00ba0e7a811c6fb20452a6603f856f202d20de2d9815f0bf510ee420883709c616bc21d48ed80ee3e0c72988ed006234bc4758a98a45b48b472980a5200d1c7e1b7871f0fb54cb63418f831ca62ef4697883926531c6c0d9866286371d3418d53258dde22f2325c6f30c9548b63418f831ca63f4c41551db8fda0adc39b8735102d41f631286fb20f9458e19480649dff06643bb8b929d0b0f448ed47c18f823bfc75c4d39a7a629aa3a6c74d245a02543fd91bf1a723e3c2ad857f211a3aac67f91f91f123a1267fc7fb1f1e15fc8468cff0a5a1e4a67fc7fb1f1e1bd43e48b35237e15fc8468eab046a08e4193855b19fe0cc43ba9325057e40fc3d59162a64b1e7421381fea5331fec74587050f8e2cd411c82351a624a643ba508d8b12162c59a8b210f9208d476bc7751e1612ba69cc74d214933fe53e8a791512283c6e18a5c91fb29845518a9f1492284c83b8c5d1e051d369168b2f0fde1fa41318c4522620e1447e81470afe1d3459b48fda45a46fc0ed8217012a1fbc3c98795057e2cbc3f4826306be0e140a688fd0eee406c67f82bf05f614b469c8ed7150229fc5228a5d1456078c1db8a74a0371c3c3828c149daf34e476b8edb8f5e295276bc3290f5e2b7454b8dbd147534e669c8aa699ff33fc53b8a7d14f229145078a0314b933fe76d8cff054e229463487af1dad3b6e5308a4314ce406c5064cff9c7a33fc76d87af143d3b6e194908d13fe2aca71ecedb153d23f662281db11fa38f2900d2010f254c8e3468a3ea0b72b645128f9514e62904877905aa3274c6479c8a8723262ab2900c7e50fd2311439b9200a64312d431286f30efa05e43285319a6322aba51aca67113628d298dca830f4e2a2298cca5b15ee3d9c56c531593de07f2985c7a715514c2622f864ea60f06949ee52fd8c4a39c2774c19f1dd127fe03e82c513fd34362968d0ca5d3275c51f52df8a564b2a96ec52b05f21e72967c61d287a1552966c6250de641f6327907d0ca14b2e17d879ca58b1c2432752bf85820b2c50552b79bce1fd47c48530a5571fd493b52a9833e2e4a83ed31d20f94a7662887eca1270bec8494cb98aa632e42ac5289a0b649ee62e8d8aa4ef0bb43ca4d8b8596362a936ca53147228745ff8a94a3b306248ec4c5b86c20b2c05083db18b5) (ReplayFast.packedGroup 6 0x4754068478b875210120efc7bd26e64e6c9b989371e6e1ef48ff88cf0f7a3cdc40288f918561e2c68282d5112a216c511807d02ce034c0ef8dd8900b2014467cd0515ad201647c8c2b0f1618bc3bf8d05120a23e495c88052746345c911856b0d2e0ef4467893ea3ff497c8ff5373926e3cdc3de877f06363a2c9c59373125a4e8459887f5188a4de487b492d8d0228fc59887f50d1a31143ca8a9b006e3b742ef82fd125a2de29d0c8f9271634dc8e583a91bfa425476e93998f4248de54b868d147537f659887f5188a4de491b49378f7a24dc9cd877f063603f479b893711f21ef46158dfd24be1e2e682890511421e2a92fc8f923960ea495790958d5a3c3a6fecf37126e1ef49cb8d0511f24e8c504c6ad273124de3bf831b27161dfc18d87bd1d16497c49b8f37141242549d086ad0fea3e246fe8662a12b3b7484a53a191f2472c1d486ad0fea311431386530c9e05dc64f92f5050204041924a098efe0c6c3de8e8b24be225447c8f3718564e84745885b1412288c59887f500fa0b5c5da8c451c72025c01b837b272b040c6b34a09926e23e42b68d372396410c4e48a0907521ab459887f51e1e311450f9237250e04cca17525f8f7a4e5492f939b94b634143cf8a58a4bf4e543de8f372736497c56c8d050f3e2b5a92fcd0511f230ac48288a127561e2e5008af725721e2c271897307c60f8492f8a70a7571ad447c939923954e6e79b93950f7a2254682939b27432b5c50c833b1a154e6e9cb86b511f24e8c9ccc3a91e1e4bba9cbcd370f3e28929cacf370f7a1dfc18d8e8b26e64e2e59887f5188a415c9bcc5df06fe1fa29b9d37326ef1fd42155373912a216c9bc833b26ee4dca9bcca230fea01f416b91f91c714dde35a88f91a6e472c1d48f0f0f42287a79bc7bd0efe3cdc18d5301945e0b5453093d122ad0cd649582f106693a2e3f7870f9d161c3c7ed4f379a0a2ab46c38f36a5c73114949d2f5006e177c3f4416382c617ea93cc15f0bfd49965da90c309cd497e1b682c125254126009800f0022449a76cc7c7282e1f2268dc37f1a1b040c66b47bd8efe0c6c3de83058ff60c1477847bda092346c3de90490efe0c6c76c8af7257a110c3958b8e8f7b412468d877f0636412468685e9029e05543de8af719ae4af26b3c27d1233246415e4d0da092343468dca590f3e296a686d0490efe0c6c76c8abd15ee2b5c5748aad15c24ae495e8d1b14e2506c6d18d0d19ad346e6528a01138a268c1b682c124be156c2b5862d042a499445b897d0e3e1f6c38a871d1cee1b6c01c810127fa0c9c6b3839b1bbe057c4488d1aa4cb0b044508905233248d415393b509c5497e160836d100e497c48f897d0bee20dc38f87db0e3a20e4477849f22d223d45918ddf00024a4a92fc8f9114224148219199246a138c0d989d29db341243dec79f0f79343608192788f7b2bac5578abf15b22b8c2b68d37144a1ef453982f315322a741ed83b70d0a2d5c6918ea911ea23ec0c486bb173e331c6488405035600540fd4a998d723b623decaaf15b234dc512833b0ada28144e389a5157e0b0480b8a99231e247c4b888370f7a0cf468686eb1a5e16bc41c81b306d248d444f8c7b0dde0a1a686c06f100e2a742fb85fb08a205646a68d0d08ee11cc52086871cc9463e5578ad90ada405c50289c711f2225495690839b420a1a824c77f0636361e59887f5188a4d3c6c3503fa5c61fa2814c1030aa6156422e8f19064608542234f378f3e2aba6c3c7f525ea1fa21a1c343148a1d342e491bf1e6d0d0e1a191bf1b0e1d321a1c74d0b9240fa18dc343150a0c6c9cd4f998e0a19446ea942c86370d0c18d8a571f32402c5794d7782ce0b2c6c58d7723f5402e3f88c13166a3efe9328b369f330d0c99a4f0f8c4a420a501c4731a990d0e18d834314a62a048df8f0e86871d3418d8343148a280c8df8a871e723e162ee85df1f31280e52e8a7914ee29f43a685a7237e2a1c58d86cd141e3ce42d385dd0bbe1fd401b88fd0e6e095476e8a0314ea201c53f434386360d0a76dcdc50c06362a1a1c3431ba646fc81f43438e9a17742ef87f51f0a46fc82b88fd0e6e0d0c76d4f858fea1d342ef85dd0b4e402c2098f851f33266401b4f859f0a1e94767cecf15793e163fa8edd0d721e5415f87a5157a28fc5388a23036202847994ddf9646311c8cc89d309c50c6e0748a8506364e6c3d28af3169e1cdc3f887af15da33661a18b5c81d30c6c07485c9231e0c6c07485c91bbe29e4544828327d615fc3fe87c70f9608f41aa812719b229d43718a771a0a1bd453f9431178933663fe8cd89bbf0c6c07485c91bbe1ff42bf87c71d5f1bd48524cd98a4e33626efc31b01d2361e2e48dd299ff342c50d4c2384e24de2501c6ad1ffa25ee3b9897b0ed903a618d80e915023e6455b85df0bba00dc540832915a21e945748aa711fa0d7c1c08a6b14060b0450e8d0510a63b7456d8a391b7a2a524efcd211449269e5128dc514e526661c088fd8fea1cdc3f34591924a308c44d442b85f63b0a074c31b26ee169c0748a79150e29dc53e87fb1a0a29fc2c888fd141e10ac9c48a7512060edc342880718e23e1247eca7d14ee2a243fd913b0ab63e3c980459194fe2a1c2ee85df006e2d741af838114ba280c5078edd10a629d41db925e88571ae44ef842a83af189437992e681d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106628a84b5016a0bcc84583150832140218ac3151cc702d417992d889ef13dca308dfd84fe0ae26e3c2f11d8535768768cb89a6f060415e4bdf84fa0ddc5ef4a2785820b245134ccd85820a9a5fcc07d23012e7e2c58b35186e068c3284b01a1da1562504c23b035125f625a84fd010615424bac23d06b924fe05a8ccc925b00d415c48e18a3212d482280b50bae0fcc28048d182ee0c72465c7a71571026e3bf831b1b0e026c8df88cb25dd233e3fa841291971dfc18d809b105309e4316821510524a44395803702060c8ca368df890531cb410992908f7b1c1c76047178ada1b3234bc039034e2e5232ec4a90859128e35a82f71bfd0ffe13c8df91dfa0a640d38087007d077e32a81d10ca1026e3bf831b1b0e026c55f90930f3e2af204dc7bd0efe0c6c04d81df1d162ba41ff842b8f422b921ffc42505630ac41bf803707571cfc2218b8e856310948e28d0d006d077e5758d0525a9026e3de877f0636026c38a81df05622b6459887f516f231142ef90f685631c5438b902b11c22b4a0efc77f0636026c15881de866b495c39242b18e2a2cc43fa8b79188a4d3a0efcf370efe0c6c3de809b1a0a077c3cf8a5b0d5a0ac419a897111f228248e543358ada481c3718335255d0ac650289c70ada10ac4b8897511f2241449191cb1a6e410c58288370752289484a91ff15e20f6c38d8d5d09d1077e3de809b1a0a1c5457b86ad261e06ee31280e78de65074328409b81361dfc07e831a81371dfc18d81bb27161dfc18d87bd03763a2c04d81df123e22dc79b82b107f20eac0738681125a4b349cc40e78582039c19d856d265e405c82488cb17d9039e1ed8e8b147e275c0d88a230cd224ec49e86ad1bce2cc43fa8841114e31143ca8d17054a00dc06f80e70b4e0d7c76243ab87f20eac340868d256e28a21d5c3db07fe15b441b904917da34dc49a893b17ea210461591cb208613a41d580ab101221421ffc3f9094629c2158c77f06361ef40dd8e8b0136077c4b88f3705621a5c340865d125a15b490387a10dc60ffc3128dfd1dba48da34bc2c112e222dc34b833b0ada481c3d0932f202e1b8c82488291ba2232e49a8c7b173d20a65168a3b0d660cd234bc2a115361acc3fa8edd0a9f0bf43ca42b18f7a06ec79b877f06360ac469b8dfd1dba297c251c6ad256d0ac67458a7106f61fd43f485df0dcd06ee0ef897d0f7a1dfc18d81bb14b616c43cf87a70fb6371c52c8a5506be290c37d827d05623be20ddc7bd01363cdc0ef89710efe0c6c0dd8d0509462bdc215856d240e1e843718af10c4a1ab41ff44a38f3e4c8c251442b95ee29cc2b6920704fa1e843718af117ae19b4221854f2836335a0ddcf3703be25f44b887bd0efe0c6c84981bb1f16371c2b69207153a1e8437186b315e20cd631283fe837725f40dd83351ece2bda19ac5b10f3e1f6c95e8a7114460d7c31286f30c9645649328037012e4e520ddd1ff0f3e232a04dc09b0efe0c6c9c5809b27361ef204dc7bd03be25f44b8891f1e6e1dfc18d809b03760fe4215833487ff0cec32883ff0c9d10ae35a842a866b1ad4682869706691eee3cf8a708d2f3e2c19d856d240e1b8c9578625212a19441ffc3a90312472c5fc8064866b0fe41ff8d1716520cd21ffc6b50b624ae4539827d1dfe2f5c957433587f20cd42b691cb07fe17da19ac6b515ee29c495e827d1dfe2f5a0ddc09b1e6e077c4b887bd0efe0c6c19a81bb0d2e19746fe46979bfa3a2c69b8a7106f60bc42f943358136077c4be891f116e3cdc3de877f0636233c8ea865d02ce0b5c03e81d30c5e1dfc19a88ff108a034c00e8829127e1a5a32ec16705ae01f405091fb24ca215c5918c470cba13a219ac1d30c5e1eec2d8833514e51eee690856b160235f4615816705ae01f47c888d101a61eec9058e632445234642c885718f6311c91183bd11a24684018520b803a1eec411882507c221c4405866b066e09140da48cf8f7a077c4be93a1119d424e68287bc8cbb197427082a8919f47fc3cf8d051195026e3de86b51e6e077c4be809b07f2233c2988de709464e5c97248cfa6ee128c50289c7119e29cc1608bed126a31ec6828f8b067615b480b8b9f8dde0192467c3f90d6a1dfc18d827d1dfe2f5c68292ee894716c4733409b9e6e1ef40e981df12fa25c448f877f0636026c0dd84a311ea2e7c6239373215e16c490584e31f221c7c3ed83e306da497a251c77f06361ef479b81df123e25c44be809b03760bec9d091ff0b621f6c1af84a3120e2da433181ab119e424c52f48cf84fa0ad2465ca7112e62a6a251c77f063606ec8ff85b10e3e482c060862f215e128c49d8bc3119e40b427183e307c220cc41e8855119602ac03b9043098215ac1de53a1a6e6371e2d88dc6a6e7424c54e52e59a0a2bda251d0af03a6128c8ff85b12416138c7c8871f07c6497e023866310ee06d2251c937215e18bc2518d051f172bdc95c8dc6894730ac2b692072396410c22a8f8a83771ad474590931536128c90387a10dc62a5c3128e9e8137074c6c391d500fa0b5c0b3925f11ea23fc5cf8c47108a24dc85781bb176a034c04d801d165a208a92fd39723aa2c041d48d05212a4b928eaca250b62371c8ea442b9bce1fd42158530a3ff2a744b98a72a3ab283419ac627066924de1f08660919f15d44b989d48f7700743dd83bc900b) (q (ReplayFast.packedGroup 6 0x1dc41a493530fbe4fea05dc09b20820bb4812805702f624aa01cc09b0796024405d80390ea61d2412e838d00a2051c3a3913f26a617f49b4425d81363bec64981eb0796024401c87530d0220048208ec50c0e00dc24792cf0ab61e7c5578ea915c500e604d8efb192607ac1e5809100721c4a115c10316f6154c10a87770db500e604d8efb100209f48208ec5006e129c1fa877104ea08d401c822b04b90fd62538efb1d8a2004820827d0b8e44ac2e5897504bb05b4191913f0a8e0fd205dc09b1df6324c0f583cb012220042a7875304ba19cc9a993d90e2609f4820892b017634da2a7c09b1df6324c0f583cb0a9e1c4e815879f155e2a745718a7314b6290419d8a271b7919ce75f852b0c2d172e3ef803707eb0fd433945c79eb2396a2a7c09b1df6200413e90411d8a098401b80bb094e0af475f877100063b7a1e5c5c70b9600da048c1eb1926026c77d8801079649dc048838d00a2040c2a7861390521d1a2a7c27923fa12ac6fc832319d608c49a993fd0e25024604d880107964b7413c81eb19263bec130854f04ba00dc2538f0b0e563afc8959353012219c22a7c2791dce1db46fc92410e2644ac11d888a879707ac04d88010796153c04d8efb192607ac1e5860710023b1401b84a723fa1c54395879f0f762aba303caad15c22a6c52c8a3f17fe288a1e5ccf50135098613a822b046a0c7212ec0511a1a1d1a0f5c09b10021aec96f802303d6171c2e5803704e2097417b879d03fa181c130877284bb026c40091f90d764b7c0f585c70b9600dc138802304ba466c3b986070f25097613886bb1df620043c986070ee60a041e541eb8136200435d92df004607ac138825d05ee06f40fe425d83d609c4027809b10021aec96f802323f2324c77d825d06be466c9468c231dce07e40c4823b26a600fc389810127fa0c9c3098aeb155e2a745718a7314b60edc3428bf084bb07ac04d88010d764b7c0118efb0f26097408089ff1cb64bba307c60f155127fe04d88011846265639692ee8f773d245e2460f8f422ab212ec25d0c1e4d4c0018b808c1f083ca00855284bb09c435d880118461dd412e83cb0c1a2e1419043cb809e014c12e89ef064a0c74a1081f883d7026c40084130136200435d92df004647e477d81eb071a00dc2538ebf0b024d4c1398f0b046208ec4ba81f902fe0c720f5c6bb0136200402881030c1e051c0f5874703e60f2c30e876b0ee608dc9a943cb895618345bd41f38d762e9a0f5c09b0c1e0d7c08188010d764b7c8fc8efb03d61be49a987bb27f907ae04d860f0136200435d92df23f2324c77d87930f2a07cc13981ed03d626543bb877b023507ce04d83cb03e60d7c08188010eda1dd43068553279e1dec19187bb864e184c5578abf14e6424c52d46138f761e7c55e8aad14b227fc511460f8206014440086bb25be47e468680bd0e8e055c3c9860f0c264b845bd845f0ed5324e04d8efb1926172c2e3803725de3b66379862522b1324e8c086ad0136200476c8c9300a6129c1c68eeb23123afc2be858126a6416c2a74eeb894e1ab440092df1d7e16049a98c9f04e63c2a75fc61d287e05b42a981271dd5324e04d8ed92302324c8c49193006e3afc2be858120b64d4a75fc8012342067c75f51a19bf20d242559204a327462435688010a9d46263568cf5900214ac3c94c93813633d4356880125be008c01b8271192646242c081011d1d462613886ad193e00fc61181a313de07e267ac801212a4c7467a83c70956185c29592ce9db31ab404d880100a2013c3c991891db21d1c2c0860d193e1daa8c4d0951a1a4c7467a92a4a303026c40090412302171c2e5803706ee411427c93c4a303026c4008dc720821ab477d8ec52302014c25391fd091e4b3c2be858126a6327c3ba8233078e34c28c0c09b1df63b1440090412836411405d93c4a1ef399c875d26d15b5424e4ff8a24a11b4b14327845f007d416e0d393d69ecf4d4c8754bc595d62afc54e8bc515c53c0655e8ae91536288c51f89d714e13b6608193fb0aa62dec98e877726113b16081827d06f20c94125831f26a608540be8b7b1b9e00ec1ae4d938ffa15fc6c98ed9069e3f6c2328b870c3a185c9fd852b02d9026e04d83150bb21fd47a792009d83267c4e089f91075266e4cd89bd13e220ea755c2c51bb124b605a82f3125a3eda682c271038607f2676d05b151110662b68419022928d651a8a7c8833059c7804315862a46fc7b39228862b026c7b3874d0bae0c546768d050ff610647558ec50b12162c59a908d095e2c8435d87c9046a1dc438a935706623b045404ec5896a1f2c3e38c0b16420484756c4470aad33b68c9934509ef1aec762441981363d9c3a685db0bae424a18ac3151ece429218ac09b1ece1d342ed85d7212613dc8c4831508321e7c98c43159ece026c012831528c63ab467644f78bb6175c35d82f109ee1e62849c7fb1f1e2cd429f8311006d0c5628c83149d7f09e444581011d7d41163138d449d7f3afc1914f67860a3d9c97742578eea1dac12b8274a0572ab45708a9b076e4aea7c5c0b7006d3d9e04d84b526d13cde97784b51e793bfe479849e9dfb1fec8fc4ef9835606240fc4d5d896a13f427f83e91ab92c0625a84fd09fe020c5804ec585f6422a760ca2b14fe2db452e4e8b85f2422a685ca7d1546286452783291a15) (ReplayFast.packedGroup 6 0x3b163d08a6c9d7f381c257803f1d7e3c8c13993151d1d3afe70384af20d20e9c747c27303fe08ec3b74e07818e2dba6c3cae515722a5c9e48a3a96df0a0401b820f25ea0c72417cae91346280455e8a9b15de2b8401b8a590d06357c1ed8e9306fa0b644ab925317ee311c38c81ab21420aec5b78a708a5f0bd46ff418d97b6102201ac0350a5e063434c9320831b00d429784b30bb2063439c936f105e324e2c38e2918bb396c7fa49ef95ae2a1c83b8a58905f0d04939418d8e7218a42ec874d031a2d8c01b452f806a1764259852f0c461cbc34c8ecb198a27bc0ab452f806a1764259872f13de00d44178c5d0966361c2ec852f1925361e2c385d90966041465c4c5d905e00d43978ecb0bb212cc2a88feb068120be01a872f0bb212cc3a68c5d16c600dc1f7850522de13f21cbcae114b2272c51f40359b0e1ce431484b3105e49cc3f2839707e2191433b80350eb6053436d820b0a8920be6c386290bba177c5a7882f1bf71ce431483f10c8a00d412c91f30eb61b6a6ded0b10f0927be02889ee97571e145d5868f2541364e55e8d8b14e1361e66f8d71824a4bea67acf5115e533ae4b089231dca3d449df89a3138a2b5c55e85fb0bee20dc0b28ce3893a3ea25f0cc7b1ea24be457049938f4a264a0d6c78112ae2c8c4ac8c71035a0e9e1d38be0835b268c50089c515ae29c455e8a9b15c2296451f923520e618ec8d19199035a0ed441d46758cea1e845388ae114b241cc907479d8bba177c3ce4cdf896632fa1d3c7a1074d31763a6914f06f609f43a1906b006d3116315857c978b2bb456f86e515e523de57092ff274d1d26347869114590c8671485830a82081413784af0e920c8212dd05f04b520be2ee85df105d096e5e2825b11ee1fd4350872f1bce1f943f385df070a097c62e48f784b61fd4622872f26f223da1a3c165073508b613c931f068e08b419149ef93de1fb2649c7432539318e3fa8f9698bb112c33e4c558e5e2de2611c37f020602f2581c33b16052f1612d84b31d0114be2978c6e84b71fd412d4b8587021fb2586c5dd0bbe1f8401b81c31e6a0aea581cb0d240d2876037855b09ad277e3128d7483bb1494259926b01160be40ee852505f22c0c0e88798932b148462a48e1a4f630ea12dc995188a417c3948ca30bbe172412d86bb12f609c401b43cd82ce0284504425b9b0e26546518f85132a328c2e4905f079a1ca43f38a1d188a395425989df04b6095482e86f91c522e1426984db00de149446888e10f4a29e452e8a2b262e29d25ccc7a5240e29125c2cfeb009a1b824cacc4513292e062929146943b3d3c7e749959caa265494992fa94130a9c62e922093ff0e143f189ef829a32e24efcb790fce177c1c249959caa341c97d4989959e286c5348a7f1aee2ad2470ca1d15a22adc5408d7714d523467678ae89117148435f87928e7b1cf491e482f87e2171a3efc1c705e227dc75b47bb81221eec3fa93788f7702443fa8b31188a00da3cec03707e21d14417475d85f2250a3a6c37d1ab102461c3862b01211d26001876e8bfb33f401b430582ee0c8a048c091070e1a8418281eb19fa00dc081815519ae4bba11bc36d14e107ae24884950ced02461c3809103d6364c31492ee83d702441c385fd0d42200439884a70afa1dcc3b5823726a6187430b81eb0aa91d1e5288713956a29a47818a1a8ce72afc52d8a731e062892309c9df155d17f61c380910bfa364c97745fd90021a843938e730c0e3d9c25a85fc8c0f083437c86da8bfb1e4c29383f081230e1c315830501224bba0b9cf191d1e031e01d8f1681230a0418283870d4202441af88290e4e39cc10a8e770bfa19e41e886db0202506c0d581c10dc61bcc1918173064e12d43038aaf15b2296c5398af715c6289c2b6918f018d181e3cf8abd257229c452c84e30c0648d22fec4430e762e3a297c48f0916365a0e5c209064505ce140838711ae05cc01b852f141247da0b9c8d72051055e2e38035170619e2048c387012212d465f4091860a0e1c31581570e6202420abc305070e1a841408cfd039600dc393810304960c7c192817702fa19ec1f88157007604bc747415786ba373c2fe82f9017b02f40b981568bfb2a645bf45cb955e2a7452d8a41144a2ffc57141cb8cf2072c0be8d71006d171e33d89ef0ced15f6247848b0ced153e2aa8e8f08b64c221c3c09b007217243a683870fee311497a43f585f22e621e5c8010d764b7a06dc48b085100e604d80390b8a12d428884ff19c620046fd879707962c0406d861f094e0fca1e5c5c5096a338c6fd80830ab2200428888e107e650fc253861e86870a04a0c831d064a08d49594039813600e412ec5271002318a074c1470c3d00e604d877f007203a41a140bb99be02ec549422b956a2a4c56d8a69279228da01cc09b00723bec41492ee83d714aca1f40bb93122b6a01cc03901363bec4ca803903d6026c77d8c9301760ddc38940bb81363bec048cda325dd00e604d88010796024401c8279017608ac3a9825d071a19cc2be85811bf223449eb425d80a2184a115c09b100207ac01c80bb0796024412e84ab094e1d7401b8df904f2040c11583230b0205dc445425d84f2200412e838d04c219cc3b8857d0b024d4c11d93d684bb200412e8147227e15f42c0935303364f5a12ec10304f20984703824b064a))) (q (q (ReplayFast.packedGroup 6 0xdf45b78101041e25d41ae912f0686074413781c9037a1dbc17f841f24d102ee2ef85dd006e049405d92fa9d5b0bbc00f8d049a674d8c17f80ec817702ec1be93429313362c51044278e6e09c40fe81bb084e1f8475841bb83ee05dc132411f93a242d44e640bb8bba00d425980bb037645cc08f8eac8997132c699868313113bae9b38dbd1c5f25846348e2e9dcf065c1814ecf803e389a2a2c54514a125562ef85dd0c5a00dc3a08954881f177c2ee8739276e2d3c20786f89b27364c5434e038006380a749c051088631ba73ac30103ed369e9818afb14ad361e35b904c99f70e049264c7995f633ec63c90b71c7134ce6998d5b95aa2a145378abb1aee2882699c78112c231a457d8c791b4e33ee5278a0b14862c045254ceb8d3a188c9624c97891632e2338c4b30c2a19c2649c19f24a1301e32a86810312301a608c37f0206092a580c167059647ea3b1cdf916dd1c4e13c8d9a8df318ac67d445388a611342fb460b8c5619e22a2ca691eb61c4a0ddc03b077e02ee25984d3243245ca01ac0bb0e52182c01a87ec81ff15442a9844101fe396c975403581761ca401a825b00c606ec37c860b029a151237ccb010176182c3948c9309664dbc3b145458a8a1be47fa4b018176182c39483ab25ea1fb245ec1a71fcd19c62598c970aa5182e12d80bb0c1610dc092938e8c6b381c344868b0c4a1bcc8838a2c8c1718d405d85a70bb20494338860b086e4f6a31ac5d90b4e02ec09286710c1610dc31a4671824a00d457480bb086e504231ac29f205d182e54d829f1579132e5298da7150112ae17582b6853f1a2485540eb95b62a4c9b58ab481770a7c05d84b30af6154407584ab094e111a1c7c37d27ed03ae3fc8c110af6453430e851f287d02ee05d825b26ce0a7c3f88e74817703ac99580ba81d703ac1c782790176160c6fc8e29053e00d412d89130c160f2407c8b01099a4c7c14c81a106050e3e05d858525f602ec0758e290ab60a7c489838f0996182e259904489972bec3c289571646257c5b48cc712b230c401a825b00c60a7c259842b1c0e1e8454b8add14aa29b41d39207117a09cc37186350c160624265460b8e2a3b2c3b7835f093248d432f84028997198433183d10356132a1c7c29f017638a401a858501d6244c12d855b15d22b5c54d8aef14b21a2416c878712b2257c4ab8c7b18722da45918a710c1619c40c48ae100ca068c9fc8a3f071e4512489c37b1d2519c652c82d9153600d457486890f0e258449189571646257c5b4895918f631c44e28a011346137c10c87d10a7229c4305818900ca18ec6ce8339076a202c69789130d8a19841ec8d5b220604fc2e1460b94e200d45748a9b0d12296412d80630966182c1af93f9246a061c13981ab012e34cc9ea460b94e200d4574825b09663b2c3f487150eb219843318dd107a206ac51f84cb8a0a13f49ea80df03ed0eb613981a103fd08b66688a6a81d702ec2c292fb0176160c714858704b6182c26584d1075a09e46fc8671045a4c7c14c837f06f64a2c0d0816f004a03aa1d6c0bb04b61614714829f006a1f440318ceb06f60eb2675c03504b6018c14f87d11d260eb61d687670359182e12d80bb0b0a160c714829f006a018c675837b1d9e37e46c387670c16195a6c3c2791b0e1e146de82bf2495361e4af8b691dd610ac3d08ab9152e2b746648a6d07b6361c7738bf69dd72ba455e8a9b14e22b841ed82cd1ad62fdc51f8ee7835609cc99f81a103f20bd40114ecf806a096c03187d1075a189c96243ad95f61e144af8cc7075933ae01a829f09663a4c675827928053a4e13e914f04961cdc39a925c99d72bec7498784875b33ac1d6842b1c0e15d457d878512be2da4a288957188e2c8c3d08ab914aa29b48cc8bbd1de60cd275fc9510e490eb657489a314022af454d8aef14e22b8470383ac9d271fb438a904519d7257c5b4882f08561e8455c8a9726762b72417cae9157a2a6c7038bec81770a7c01a84b30aa2154c04180bb12fa1414286814b21da47348a787631cfa3faa05dc12525f600d412d806309660a7c2a98551020202ec2598feb253e327c0d6c627033a194205dc4b3053e15442a98101006a096c03180bb0c4e423205dc25b024a12cca02829f0aa220bc2a98103020200d40319111229e33ac1af8319006e11bc21e803f043202ec13981950359381e3418689152506b6259917309a61df4836818101c607e205dc0bb035933ae14f87ec975730dc01f87cd04721942417c4b3053e15440298f1f009e1d8c190c73706fa1fb214fc12504b64d9c01a825b00c617242ee882f0b0612bc71482190b0e156c09285d90b4e2d3c120873704de0c844bd876f0fc2000c64f82310476099467587810f0a3c8c15f81c3175636f4045829e864317242ee873706fa0c82417c82f1ae1254e6af8b731c6920be092825b26ce12cc4179045075200d412d8063024a17642ef85dd0b4e12cc70382790efa2d3c1e4804d03021cdc1be84610ede09c44a9937f27020af24a9c0bb0f02257c663857512ae311c5b4895918e2254c3d08d871ec9381e09285df0bba381c1e44d738f422b72417c4b3208a20ba4a9cae913462af454d8aef14e20f6c3448e9317da42846b9482f8b92176412d84b3280a00d403181250bbe17742d3917309a614d4924808901ca038c41789531d7d) (ReplayFast.packedGroup 6 0xd409281bb0a12135a092c0bb084a049412d938e837700d40dd825b024a041405d8729170a080c0e4842507860ea4027823d1b7a25644ab8c7116461514a2a86e31c6a3d520e4c04f00a649cc3148156837702ec212804f09661b5c082c4b3020a3cf405d410581762d3c0828e29033b14fc1884105806a096c10180bb0b7a1ca40ce81f70aee02ec01a825b040606745038125020a06ec1e185df0602103ca2a86e303923ac413881bd083e07f20e4c1c903a107de72d803f04de1db20cec7e1020a00d40dd83c30bbe177405d872904b607dc0ce840f28aa40ec9a886e303a106762ef8035017606ec11e8171024a04140fb87e10786176412d82030e5212cc12c840f0c5a39ec0ce42598176177c94d423d8aee4a6a0ddc0bb12aa2d3c0dd81050bb2096c01a820301761ca4259823d140e096412f82550ee61db437186f30602136c269806f084e104432282fe84b347cc787825909b506ee0dd8b4e84b301bc2658d5a8377177c05d81f70fc20d020cec30106ae06744ac896118f631a463c806f0262153437093af04b21b8c0dd8993266d0d0605d823d020a177c2ee85d904b600d4101872909663c3c26d806f28aa40ec73d86f926a21b8c17fc4cb03a108f601a84b30c2907de3b09454820b10dc05d40ed81a2272205dc0ed03ee38a42c180bb09a24b0499540db9e461e0a05dc23d006a03b4a1481f70b0638a42c380bb04b6080c25982ff01b61cbc39a8d8f07061fa43ab81050a8e0fda082c3410851036e2c18587006a12cc3f683831b1e161c25984a5285238a46378105192e036c1a0c19b085a13349a3802085ff096c092823d006a03b4a1480bb17c22c0c67a423d806a03b4a1481f70b0638a405d825b0406049413c891318222f843b1873504f237e43b184a5047a4c7c70182330edd08f603784cd079a10ca0fbc0ed017612cc2a8855303ee3c7c0288053047a4d2c9ad838519e639b211ec25b096603b401a883f017615440fb8f1f1a3a049420e83bf04f24a7c8a78df903360a7414b806f05fd07de25980ed006a20fc05d855304b604948b9909b00de47c411e87370e6a49741a081f704ee34dc738423d817608f41a087ec847b02ec8a780ed04f245cc03784b3006a426c1ac883f0aa2096c1018125047a129421e848b085a00fc6fc83cd80424cfc17fc2bf1dd508f6259855302061fb41be80368413007c90b40ed9ae203b405d84b30412107439b873524ba1562104c03501da0f0c1d4825b024a02ec101914f0412161c26882ff079a2dbc5f087ed06be0df4389823d26cd1c4e01a86758c56012a1e6d14f006a12cc1e6837d006e347405f43cda29e3b2c05f42098176453c01a80ed07860ea412d8125040612cc2a885531e3e122c62281030202129468e928b0cea41b4104835f047a2b5452b8af3157628845379303079908f657d8dbd12b2255c6388b230e8e4d9421586831eca3d04695420989664a7c1048281006a0c7411e82351e0519d62918b6f086201bc00f92bb26ce2bec791878312b231c463d92c311ed151e28489e6833b1e14200819d1abe294224bc1c71c9108c664b855881db049407692fa833b357c6938a1a81db02ec076825b006a080c3b386710cae067471440ed931202ec07687130b0e38a44898be104621cd461180368463096c01a80bb0e2638a448980ed1312049417f83011c52161c10184b3006e129424b82311d35125e010842d07d60a0410484971e52295c56f8af3178a4fd457388c51479125e7918675064e0e9c18e835f27f108c625282731d1e1dbc20b89750462125c2a38b4081db02ec12d8035040612cc29180ed02060dfc17f85590fd2325c3ab842881db02ec01a825b040626242918d331c52244c2c3855b024a12cc07642ff86fe1fb2076c52302de00dc25284330852007c1e883eb12da347417f806f017e03b24b6c96d15f61e144ac8c7b11ee3c8c1d38a5915d241cc51f8ba114e134ce25985510aa6040c01b80db894a036a4c4c12513124bea5f0c0350a1235725b7c16f0a4634ca581cdbd12ae2c8c08a8f511b25262605d83208ceb3c8c33a496d94ae2bcc5e2930316051c4e05d867100690d0e118876e841f007c0fc42038d46018a0e8ca57150a2b7c573896d147907264c9839681772d3c01a820f077e02ec2ef85dd0bb2169c092825b0e6e09ec3b1934b0e26156c2c38e2904de080c70181c903a21dbc8978f2f083e485c1a147138bba177c01a83bf0ec64d2c13d85d904b612cc941883f1e6a3c5c67990fd1dce0a62107c5df0bba083c01b42658e5e1a8c33e420f817600d4a14825b0b4e0494107855b04ca0d0e67a81151ea2320456b426586fa1c4a107c0bb22e601bc01a94290bb23cd412d8125041e3c5c0fbc1f71ab5083e037837d04f2083c15b82bd0526096418e420fa6ce07de6de90b11c5d02ee5a7803501760f0c12d81250bb21cdc10785871c521504268826f04060724132912f06860c040fb8be1113e25646de8a851576262453741f784de1af40de819503ed09961be932683930e040e48264841f02ec092820f16de4bea78bc38103923c2e13f82bc96df4a0c8368737006a177c2ee812509662dbc080897506ba09bc781cf6b09ad083e05d9283006a3f74291820f27e10d0e2918f2f01da485c00f82fe841f00d429187370bbe17742ec812504b6)) (q (ReplayFast.packedGroup 6 0xdf499a402f855a1d0401781cf065602ec5c281f11d96075c3f281c91eaa107405d81cf06560ab43a0802f03e23b2c3f281c91eaa044c3d289571646256463887411d961f940e4809504aa097c1af84b5170a014c5388ae1266e1a0c16682a7012e1f6427f83f3082e10440fc91390312434a089c957164625646188c7101761d045c28ecb06be096c3f281c9006a3d544c789b113b22a1c58d8a5d14fe0b343419443067a1edc19086e30226367441a886f067e0a92190c04f28a9072631481c90eb64b9a156c1cf06564bea120c6230559086e53e836114cd073e017842506fa0cac39b8ecb040500be01a84df06560e14017831b084a4d9a017c385006a0cac05d85390642025410d8b4b0e6e2e147aa802f21f61e940e7423da3961bcc3128bca839f1cdc5c28a5d19a225645fa91cb07521e847878a82805f137c1208a011346271456b8a8714e20b341b0878512b2255c4b18bf510c22c8c623881f054e0ecc8b380a713a608f42d78839106600bc4338d2f00d701ac0e743598a5e288a137d11d0cbe0aa210dc38501760c8404a84df006a0cac12087d10a72103c39b8b8525f61b0c1378f5504360cd619a868326650cd687d93330f0225645fa91cb07720edc2b684bf12ae311c85785b30b5e30ac4b089231646257c5b48c310f4a0cf44ec8a5d254e2054166807511d6088e1ac8222843728044d189c515ae2a1c5708a710b5e16cc34183350435107e4a78724883b357c3c282cd14d1103e190803506562d2a190c0bb064108a66bf86ff1afa202a112c78112b22fd461591651a5e08a41128d9c879b00d430743b38b6645c21c2c32b09be02ec3a692fb1ab2097c02780530c52072445a8dfa86b316cc27080a70cce2d9c1d8843a84e31e044ab8c47215e25645fa8c2b1646257c5b48ad113da29f413884e3223a2ef42e043419afa4cb2195c0bb06131cdc5af421b859a1e244af895716d22c8c49b8db483fb02ec60641cf86560e6410d8308805f1e144ac8bf5005e15ac1d740bb8bbe177401b80bb039e07f447e42ff8c521aa439e41fd806a0e1c31485df0bba176412f81570c8a1a9c1f841cf8bb207f405d842503e200d42ec81cf03fa02ec212831b00c63d541a087810f0a1a2434582d905fe18d45234341806a169c2ec80bb084a073c18d81fd00c609bc4ab8c4709ce025c78b426f969607c412083591eaa08f400983e307c209bc3c087850d162bec17f863484df25644ab896117ea2c8c4918c2b277e0d0211ec23d0f021e146c886890d160b3477287a504dd0d6653e89b113b22a045438b1b14ba33444ac8961047a2fd449183e307b6472c41b85f7102a114c77f43419b6a0c463d28a7083fb07f405d43018df6408c324865484e3004c5688a6707c60f846da41cf817610940fe938f017609c41e881fd0c5223543a084250bb2169c11e87810f0a1a041668679039e2bfa138c6290e82177c2ee85d91ce63d4c6fd425b806a2d2a0fec7410fe233620dec2cd054902ee2ee80350e6e02ec1c388fd0fea1a8412f8255185219f44bd841119dd02ee2ec803503fa018c12d80bb063606f40f88035153e29e455b87370fe2402c7ef8a4b15f6298c194878506c2179c4ac895726b2285463d8b231a9e007c69a923504e23be217fc7851b220b3413787a51456283c7568a5c84df28fc5118ead14e106f60de80bb25f506f60fe85d9006a02ec18d87370482169c3f8900b1fbe2bec3c28957037a311c4cf89f915ca295453684e7014e377a0dec0350b4e1cdc2ec81fd00c602ec18d87f1201609bc12d83f912b2255c4b08923277e3a4412c81bd188e138c1f190af17ea30ac63882411d323f043d782ff14fd09663d78a7c837b3ee43828dac817702ec9b380bb0bb2080c01a80bb04b60fe42ec81fd00c61cdc2d3830106220d043c28781057e3c8c13882591b7a06f44f9434186fa09e4307824112b2257c4ab896118e22fd46188c39188e248c61584e309ce42bc9df834108561e845698add22aa3f043419443067a1d521a0c09704822bbc5748ad715c23f041f186831afe0d045388cfb056e0af451f82bf05d606ac8f18b3d14450d0605380a913a50c462ef85dd0c4e1ef43b1430184b617640fe80630bbe0c047be8785057e2bec3738ead16190c0601a85a70176183c12d83f9048225644ab896117ea311c49184e309ce42bc9df80fd060215b48e585f70bf6114c239849f026a2c72180c1fd017600d42d3860f12b22fd46158957188e138c4b08923277e139c04b8b23048229645748f17037629c217fc6831afe1bfc018880b11e62c3c24f927884b7096c805936704b6402c2ec81fd00c6169c17f8f2b0f0a0afc77442ff9e561e047038a950d1e2b6a12dc25b25f607f403187370bba1fc44bd825516b909be74a8aa884b702ec9b385d90e6e096c7be878504b22bea12dc0bb0b4e17640fe8957188e4c142ec85a70f424e1422c425984fa070c7b440bb86fa02ec7b6423d92ae311c27181f08407116455c41fd83fa080c67e41fd8bb21e720fbc3b31495074653a93111b5d06ee8cc93b2824b45a42fb410591da433205dcb350a824e4201ac035017617243fc94388177041471480bb0e52161c62e4105896602ec082872901fe049458a8036824b02ec02781250b0e4a6a092c0bb09663cf405d8425009e12cc08285530f1a) (ReplayFast.packedGroup 6 0x86c03582cd062101ae3c2895912ae258c5fa88611646311c40f8c2b06220e1419083b306c218f44ce9167054e06cc58780a710ca01ac80f41bb94ce2b3c34181ba843729f44c789b113b22a1c58d8a5d006e29fc1668cd102661a0c687895912ae25847288c31188e248c1dc833d06424c9410f8369161e202c19a8fc0837b00d40758173000202ec93987390c521f941af8b4b03e2086c33c81ab04460a0c10f81bd0f0a070432141bd92ae2c8c0de8310843f29f44c789d9150e2c6c52e8a7f19a20b344ac895712c6343c5fa8b23103e087a111cafb0f0a255c591923b054a1bda10dc6290e721a8c3ad83f10db605f43224203a1fa2d4a0fec18922c507267b9927283771e044ab8b2315a2086c13882cd048505ce00083ab02e60dfc017803682e702ec40c800081d702ec0ed800080eb20c4697880d0656029c873400183fa4d9c0fe92fb000200d40fe802f0176453c1bd827d0e2a1fa43a8872f0e6a00dc0818075064a05cc1a483f702ee05f40c2840f172a14f4299860f057e0ba43c28f23004225644af89fb17ea2da441792d7234a12f41db80ea800307f497d81fd0002080a03ac10306fe0c7a000c1fd044607f40e48063079a01d43e882cd0f0a25644ab896117ea311c4918385000203f42b691cb0766343c1d4806f25ee1e84572832103761a2c51d932514aa069432b8707263d06ee1668d0f00de1e144ac8bf51856255c591895f16d21edc52a81bb043b0da412141bb859a18bc587883d102a23244a88725126e2034053936b05520ef40d884491476069498f4001859a1e144ab8b23060e02ec29c8aef15d208940dd868b147e08a41af8627050200040d9923505562964050835880030b343c28957188e0e145008ad706361a2c51f83b3064225645fa8c2b12c6207c4b08c69164625045878001110e22a47ec8e3909820e8c6f5821d0a5e1b1c52c865b24690c6e166878512ae2c8c6878001048706cc1524001859a1e144ac8bf512c6207c8b38957188e0ecc1908c2b164631ec58788491b622d640008081234e407a0ddc2cd0f0a255c6238ad707660c84500838512b22fd46158963103e2584634895f16d2250418380bb0a724ca45878887115208a41af831b1c7212fc64c8fd9074637ac3138281043a1b1c0dd8a5926b214bc51f421d848608741cc431b859a1e144ac8bf512c6207c8b38957188e0c841d9895f16d24ca4587884918562c8c6d88b59000224dc0dd808084531cd43f64225805e02ec01b810306fe0a043138325063e153c0bb812f172901d603a82239d8a29c205ecc331abd01d67688539059a1e144ab8c47070a02f403a86831ae501d6166878512b22fd46158963103e25844918957188e2c8c4af8b6918622ef407e856d2396343c3d089f915ba1edc7c1833d076e353403a821fa2ce109a03ac2cd0f0a25645fa8c310ada0cf47c189f91a1e255c62383b31646257c5b4896106d2415476088a900ea088a05ec2cd0f0a255c623838512b22fd46158963103e257c5b48c711da20c1c05d8a0115ae2bbc570832107661a0c6bf9329161e20e4114822514b202f439a87ed06be459c1cc8ff1043e1ba46ce40bd84f22b84341802f017600dc081837f063e0c941a4817702fa02f43f687e90e2a1d646e8882f041e28fa0e4c1fd25f607f410180bb0e5e1fb41bf835f006a07f401783cd06361a040e48de3048210940d58afb0f0a255c59183450f420a9453641c9805e1cbc05d87ed06fe1a0401b835f03921e845698a6d15ba334463386910d1e256450f8a3b152e2fd400f83eb094a10b41d491ca83931a040e48f10863700d40fe83cd01761cbc3f6837f06be00bc3c082ad12b2255c4b18bf51646207c615831b13f22b4c8aa8aef14da332425f87b722ce29542138add0d32378c212442798622fd47c1833d102621341538b59014e020218dc0350f02255c59183cd01761cbc3f6837f06be00bc18d86991bc609043d08344884b188c01a92a8868b06ac3118a71246a4aa452c431b81761cbc3f6837f060e00bc07e87a10f0225645fa8c2b12c6207c4ab8c47164631c41af8a0114e22b8401b82cd076635fc23791670636394494086371932089c7ec8813161e22ac7718399050a0d1218dc3b7153618ac71f425996fa2ddc89841fd83fa02ec5bb80bb005e3dcc5be41fd83fa00d412c8765063509be9bc8e6884b307f43da8035005e02ec12c8aa9133e27044fc8ad3157229b46648ae52016018c3c28a5512b2255c6388bf518f62c8c6238d7d06421d9454184270c7a32b456e81b32459096612c87650f5e29e212cc1fd0eca09643d78a5c84b302ec04a8425005e0964748826f0f0a25644af895718e22fd463d8b69188e30ac1c283b320161ebc4ec8a45084e3fb49968a7e884f2ddc3f8901b0eee2df44ff87e484df402c57d41bb8f0a255c6238321076625645fa8c2b12c6207c591895f16d231ec6be826f03760a8c8d3900683772fd461581bb0ccd109601a87651d290c861f18320881f09dc207441d91b2071c20b92451721105e0e39262881f02c425543858026003c27489b6867f071c921432b90722cb40539202864316bc27142ad8026003c88e89b683af0edc3478daf193206240e7c06f2365072631581c122a1044e1db8c98805f02ec01a802f070e1d145bc402f805e0cac57980bb24b6)))) (q (q (q (ReplayFast.packedGroup 6 0x169687c8ad88447088c3dd85779b8214fe13c87fb1de20d2c182c7c916424d2409183048447158c29f875d245246fc7ba857704462acc5338edb14f9088e2bb8f751f0e29e453b8a5d044629ea2bbcf77144914fe29f82f91af248a229fc56304621a8429891ad0a7e0f4473992ee8a7f3ce454d8a23147e29c45568abd15c214fc00b8d510d26423c20245638d4220046d28bef0f26149c2998e9d0e5e39cc9b092ee8ab30c8c18e814d233514ce1f8917700a614ca2a7cf951ac634422a6ca730a8f1eac52e454595862b2c3728ac68a833c94558453f95360edc57044cd896e4ad2251c36d14c908c625180dd0e5e067c1188fe28947133431186a1033e194c13d84a319fa1e4c2068b931f9e45dc1f885338e6247f2266c19f1fc61bcc38287f525dd132e3d28a88895718fc0694485a7d611669b492ee88570ca4215443d84962d3418f4143824e050c0b7443b8a1612c421d84d72662136221dc50b09623a6c047803b079110de52d910915ed10ae7fb8d4287e70fcc21244298f4e1ea456341cb8502072a213d33f007d109628584b121b62e5a1f9c0b900a2054c1f990d6883312c474d43f7a3da2b321ecc1a7007d0f5676d8a72879b1364219877709621d5c91c911e877b12e4292910f19c10ece1ea83d91621058e2b1816287570e841f243a798322b2c56b855d15590e8e2e6915c871f1f243e3834d1bc90d660019058868b1aa43ca433d8d521f7a19ad10509810cae0a98308863713045574319955a2af4565855d19750c463418bbf1abd0c262f280010bd10ac6235859c84e31574121c5a9048509be0cb8269837e07ea12dc26906c64142121c95912ae25845fa8c47124612f48f585f707523a1211ec489092a187a118c705252903ce04682f90a4a386c0794229831e348a112c5ed09be2b347ba85610d99088e2ae86cc843f01bc10f80cd2186473a10fcacd19be024210dcd010e961f32101c1b710e621dc40480470b5e0f7427141db94b619cc51288a1116e3c6a0e4c1830ef225dc36d845f0dc106f616b833b0ace39020ddc6250dfa204209bc3b3157d04d609b8135054d05ce557914315c5039e1938ba481bf0b2c51040018002172407380df196104560d38650822316049a9810d83462e52075c37b0fd1039e06f80eb25f6037c07392e281d703ac0738001188600da075c0010b921fa42bf814d254a2e1c5bd40e781ce03ac97d41058e8a1f92075c0010b920c22073c0df000217241c740df8ff2000206cc66117ca38da05dc2c7224625644ab8c7117ea31ec6238e531afa3e0c19083b3107501ae3458786806b1cdc7ef40018176000401a8c55070d00be3548da4800301ac06c8a85271a02ec0ed80bb16ee000401780bb006e03ac5be40d9805e0ac40359367005e02ec3f8826e80d7036405d800100d6041425a8e9325f5036603580bb01b21cd48a740d980023b2406c40dd8c463e8206cc06b075601ac39a8001017612d407384fd0fb201ac028810d0172036406f80dd1bc20414765835f00c60a043be817b030207ec14d8ed11c0e0e9c9fc40e7821a00d4082806b08de000425a802f01761f441e883e90926122c2428ecb0aa215641af8063187e040418c830f0b4a1124235876f04ce09d43be817b15fa4a8c3c2895912be258c7688c7118f62da440f8e0701ce5144333839d133a044412780fd02be011c587894f0e4a1e844d18ae114b2394c405410d800212d403583ef0e86445a082c06b01762dda035c02f017600dc035810507062062082c06b021a18940de80bb005e000425a8037020a346c40c835f02a205343ec855307e639bc2ad81bb04b636f44ac896317ea207c08a89ef1a4230f2086c035020a000425a80bb005e00dc0358819029a154c2ac84410b4a043468d81bd02a21f641f981bb2162096c6de8f5507f2156c1e8820314fe072434181728407000405d84b5005e00dc03581051032054468d81bd0fb20fcc0dd8dbd022a258c40f835f096a3cf43d289ee83932584634898712b230c408a892314fa26c44ec8a7f150e10646cc8bf7067a11fc12792a6837b01ac05d802f000212d401b81051a3600d493987390c5207241af8151028e053481a84ff0ab2154c29b84410b4a04b479e81bc83e3070466141bd84464f340d58cc2837702cc8b0417394fe2f9c5404169946a2b42082c0bb03b601aa073ce071c5901ae00080bb005e00dc07580e700d64bea075c4b502a2053411887d881cf000425a802f017600dc05ec103197101ae05d8b7c800300040b980bb00d62a140ed938c812b2fd463d9083097901ae0b980010d8600d405d853901d601ac39f87e5012a09fc32580e71d261ddc59581690dc63d540f881050f4a2c6c53f80bd173104165568a011346271456b8ae9150e2b840828a5882d3110c39f80510dc205a40bb9349040504166af8957188e257c5b4895918f62fd463889610d060b641948d351afa0412073c4430c522e2c79d817d0cf10256035800102e631448e2406b817600040de8001037600d40758173017614e40f88b4b01ce02547aa821f21f6086c29c806b057e3ba457d421f95ae2a1c53882cd00d5086e53e8a5d19a225645fa823c81cf00040dd86250e721a6407341bb817600040dd81bda26220620ddc03501d605cc00086c3005e1f4429c81bd03e23d545a581bb1696) (ReplayFast.packedGroup 6 0x4d543d4890092a3290c89d8a0c923b31c45fa937a9227293c5599133143124065268ac12276285a0fcc7bb0b3607e45518aa10b5a16a45578217153d07e62d387bb0b3607e43f287e904c60dfc73441f98f76166c29f8f7512022b3456c8a5b229228947d688ff181e1afc2ad8a2500463bf45398eab1112062419387c90dc61afc54e86bb0e0a2b8c6848aeb0c5607040fc874f0cf124063dd859b0a7e1ea452691f91582128c4298a171ff20c9c3e486f50f4e2b1a35fc6bf184923de5238d17149523b62c3838691d72bac5398a4111362a2246cc215168123563fc8d188daf06ac36b48c98eee23161e18d868b8f07ac2e348ab8c52117c6b488aa8a6f141427f83ed0a6d22ae36586769153137426d84b10a692286314872709a9221e0b992ac90df07044374877838e21be352886490cf2afc3098b29134d219631490dc90c31eac3d88abf00022ac2424ca1514622a3454f8bff1569083e1078e74907b0bac7db482f8e5e40d2404cc0b079104a609486168fc31c1460e47df9c5220fa3ecc2e9273a37c4364449787020e0c24b80368bd7007c7e280b50bd605245d647b7882e17a40e388d9170605446fe479d8d1e1e023c8c00f00221e3615489ae8ee71adc64a4595806e174c57c438f871e30dc2ca834f0f951d9e2dd92b08ecb1ea453947638c4a1bec3e3864f08ce30523b0c7cb0b2a3a82263c28306520a1c26392991ead1d5e51989251585131e67f8aa4894f1b743b884a7088905c662887e7092a1fa2098cdf1098e3f0a085c10b02e204c23aac05307191d1e26984d708d2167a3a1c6fb0c4a41fa39ec69f0c4619ea398c34b260d1c4e58b87cc8e0f15745fd46f98b521b3237bc6a11ce51b962c78f8e8daf0d7c91a45c18e0a2cda242c2f7098902462428e47070e02448de9255090a391c04891bd0b820e1a339c4b126d119be3d3936915dd121656b828f0962121457b465f9b824bbc71486078c521c9c303428f851e2af232dcaaf0ada2bda31ac2771bfd12be4bd84af23f9187e03d84be82bb131409c82ed02b9185628582f901e6022c8a5460fa01e40d405987328bd3071c34f862322a2105c13f8ea51ac23e2a0b6c467053a4d24268859c825304a40b645e793d2000450245e58f4629cc0008a648ac705d44c241b98ac643ec3cf87b5098a0be417b82ed0ac606e42d38c550b82179484884df2726087a257c4af007a09d22f2c79f0f6a131417b82ed0bc9176657886291a8906e63cf87b5098a0bdc17681b90bb217962e08abf09621e943d08a890bbe2bc22ecc1b900021fd43d18ab118ee3d2a0dcc1b9098a0be43cf8a2500021e8c50b41b989be1e7c26282f705da04e42b186a102ce17ec3d281b914e629743fa872f166217643f341b98372247a2efc62911ad17763d48ac28b4b2bdc2d68aca898b35e42628c630bba2bdc3d585a5150d17766bc84c518c616f63cf84cb0b4b1eec6e044c99c9a00da147c28f144513166bc8c63098a3702147c28f14e1087e2a78ad914e62bdc55f8a2515123ca49444139827209dc10f862b099204e41768d7918c63702299cf6315ed087e09c82ed1af2318c2b185328273158c350813905ee233c5f98d79043e142c299421f82720bdc6bc86a117e6233c2b1821f0a4a14ce1d387bb0b79088e3bb81c11f45087e09c82f71af2158c3c8821f14e24b242b08a6528121bda10fc6a10ac604e417b8d790446087c3dd83a6843f0bdc10f428f9b862bda111c56302720bdc6bc879105ee35e446793eb15ee2afc51288e11511087e4ca802319cd04e62ad856304621a8411185a50272000463187f51bce1cbc82f82bf05f23f3c10f828f14ce286455985331216229c6c58a7d166230d42eccb7923fa0dfc24383088a6737142d38c54851f00043bf85730ae2158473c89b9132e299456189e9142e28cc5588693002e059c05080d110b2217442b885b18e2331c59188b720c64b6c8818d2e843f288c51f8ad714e22b2c54d8abd02ce388c00b80a1218904e62ad82230b4a04e485482f9043e14cc5118a71051e2bdc6e18abc8a67156c111821f0ac20a44262c4b3077b09ec95a42918f3e2b32147c27b09624ad210fc5630b4a1e4209cc5630ab6088c2d285250a1614841478291027243ec290852509721e7c5398a4119c2289454e83bd1e52059c00b80d110ae2c8c6c58a89043e19ba09cca23147e2b5c5388af7157a2a6c1b681670596005c05081391d8d0a46111850b0a421a84148428f8446148428586a1051e0a4631581751f450a3e3158223051e1e3c6c08291098a1df2147c327044614842b182310d421e54149828f0a663e042ee803d22163b5a299c6a10f2a0afc11185210a16158c2ad85a509b645cc84885331ce6176456987a115ad176628585250efe177c2b08acd094617622efca2314e22bdc55e836d1201177612b84610791176673c8a651562285c5198f25002e04e40b38ec68447156c2b182230b8216963fd90468447156c00087f51f7e0e9a0aec2230b8246b428a8d79057e08c429f91bf0d423a2c2b185a502ba28943d48a1682bb0574135c5c9155d096e56681618f5629ea0aec54f1eee26944e38a0514822a246748a9d02e6005c25e88fb11fe2fd461c8cc7108a207c48e8fe502c2096c135815d19c517062e08dc08b931ea455045c19e6e088a2decdd31635)) (q (ReplayFast.packedGroup 6 0x31ec69487c883c7299c00e86b903c60d14115859195f229d2115c1e3068a007435086bb03da08ac51b8a7f156a29a40878ada8457078c1a2801d0d421aec1158a791496298c5188591156d08ae0f18345003a1a84533822b15ce2a02115c1e3068a299c115831794ba1ec4532422b803a1aec53381e3068a0c5c1ed8d6b045328cc3d88a2a83ef29343ab8a7a83c7007435086b90d761a040f18a9f151628bc5538a61278606c41ed912483c707dc00e86b91df61a8435d868103da1ed411489b313222a4c5238a2d13ba297c54a8a91058606c40f183b90456225c44c8b5b18722da4600881b23c6198c3628d7d1fa508ae0c7895b1fda0a2c03b91348453007435c86a10d7607b41149141120e2da411542298ff607dc778855b003a1ae435086bb076e12f447a8c4725a208a468b88f703c628c2114c01d076e1a8435d868114a608a451c41f794ce007435086b90d7607b43fd860303ee29dc53c8a7515be2a020fbceb303ee2be63d88a8e83ef180c5738adf03ed2b9e3d88ac495bf201c2ad8f8f0c192b3e7bb841a8c0728dc53f8a6922822b6c301889a94cf007435087fb1caa0e1a51ac171124b25ec0c287290c190d163fd83451a010f5654483d51449245e00b8e189093249463e90788e9f2124525470d8c26429212bcc4302fe00d47b9401d84ae1fec00e8ef11d5e1fec00e8ef104ae1bd4309c0010c1905fe5ae85d316f9007612b870d0dea07b43fd8cf71be205fc3a78613042e1f9c3f2818504aa0c2413a801d23f205c2309c2570dea1c3459a842988524464566417f84ae1c346f88b3503da1bd467b817f003a18320c2c7e702aa1f920bfc9170ff61e5412b817f030a3b74309497b806e0c2439b8b788c271c3437a8b2102462cd400182fd191e18320c2c7fb02fe184c12b870d03da1bd467b8003164225ec39b8037166a1fec0c287e906fe18320c2c1550309184e7868b76830b1834091921b03060c7a0bfc2570dea07b40bf89170e1a37c459a855b030a28d43fd87930f2a14b417e418584ae1bd40f689170ff61c346f88b350ab61b8c7c4842914b629045718aeb17fa184a0bfc2570dea1c340018b2102461fec3ca817f030a2cd430644cd8dea18320c2c27d063e0de419182af0e66061433c417f922e1fec3ca82570e1a37c459a82fd0f2614647fd817f099928d62148a4115c62abc6748ea882ff1de40bf8fa2922f095c3868b350dea14fc306d089194e2a0a20dcf871511104655b85bb15890c565218a69122e28a212bc7fb0f8e1f24097879304ae00fc7ed82350eea183476b8521082227bc00083151ce6000485242578ff604bc01e85930b2e118c12b801d08260d520f6c7fb0d5a1c1420d87950f8e1f240978235007e119c2318d3103da095a20dc7050d5a1fec3ba87930f8e1f243068c75025e3b5c01f841b047234c23dec6af0f790c0637d86251a760c042ea42b18f960ac43e44a1994963dfc2d8800114b52856312863493ff189c95449fb82aa0c224f9c6b51b4927be3e38fb10f9126563118e2a9327021c17582988bab05b43e641bb8df6367c5e08b9d025e06ea08ac7110229102e20592968ba7174c2ea4495892a0c224c4c527174d26163fb879287b30f6414b49778c4a1bcc7d345d58baa00da4bad1ed154525b60e386a504fe25d44b682bf05e218ac13f82bd012e2bd433d867907a21ccc05b9179157d25d643b81c70d4a18ac33d86791cbe42924b6c1c70d4a255475b495d85d247d44aac62b13ed25463158fa284d314745d341fb81823bf48598af7153a008c1348ae312a22bac34281fa92a321dc88a42698d760bc406090b30046066413441fba3f2200456c8efd15ee12e435d82f10f3233848598a9d05ae059c19d82f112a243940ff81fb15d6099c0d583db073e37dc3334951867606244ae88b71e360d7c2f9487f951221fc3c9828310020cc2489cae326d212cc3798905842a18943278869242a19b243fc6250ffb066443f408581a2034c0348084807318ec5ad895f0972348c3c38af500722b342ae856715b22bdc3fe90408eab01443aa420f8d7a083a2d1c81b0b462d52480c279064521a63bb88678db6123c36f473b8e763c4a39fc73f04f2014c109831d04c64da4411c777096a1e3e36d86e108be111239fc2790e7e0a5c14c817710460c8a39fc27905da085418e832301ee053487680370bc21cfc583878f09fe140c3bb885389161b82411d1d309623cf229dc4e309d216a479242939bf20a4c26b846709b111c61bb919e868b3f6c3fd85971de107e629282f9011603ba00ec7bb0b361fec00e40f786460c740a6838c803b1eec2cd853f0ab607e477e86bb1202007407b8ac114ce2acc48982fb1dc20d145488ad1100e2b3c3d6876315a503de00e87bb0ab6166c29f81f912021aec77e80f712a2156c3dd859b0a7e11c4525913b142911c63dd859b0a7e14ec5058a4d1b86296c6f3853108e217e63d68a548a771eec2cd855b2266285c3d488670f2614c423887ad143d11c637a87290f921dac2548fda81ef1eec429859a803b1eec2ad859b0a7e07e448086bb1dfa074c1838a49154229844298a9f05822a8c4f089b5142638f46e281671206242c482879310d22114453891f0a622c040688d552332439c2fc83f900e200744118863107203dc238853a9203085c13582172292) (ReplayFast.packedGroup 6 0x7b475a850b11d610620b4c0f5042e00e4533834504d503d606b803914ce007435c86a10d761a040f687fb01ea3bec29f8ef1068a2a8c5248aa515162a845178aa7153e16a48f6818f07b63994481871518e2434c4f7803d170e118c3b8827504a6266436e8f0481eb035c01c8a67003a1a8435d868103da1fec1e780f514fe27644c78a2b14f62a0453b8a791f36283c00b82e102e22914988817f083600d40b48d01021e25ec1938a7d08de16a40b391ed01d6240c4858c7118f621148ee8e0d0d8905fe00b83db0b761d9c7338caf15061c5443c88db0dea22c4783840682e31fec01c906114ed03d601c8a671d660f3c533801d0d421aec0f680f50f622b145268ab10eae22446238f870c1a248468b416987b606141c1871516fa169c732410f98863dcc0bf40f58ff64182075c3db0fd5035e533801d0d7203d41a2859101ea007435d81ed01ae0d140b880eb146e29fc534810f156903ae07a801d0d7607b435c802501d6035c86881e30b4e1a841a2817114ce1a043fd822b02d24cec38a8b2f083616ec47b416981ea007435d81ed0d72009407580d721a20d145338935127a31ec45381f701ea007435d86b9004a03ac06b90d103c6169c350834514ce1fec2dd85a9083605a45bc858f241903d60b880eb0072299c00e86b90d761a040f687fb154a2a2c5508a2f14c203d454f82171bda2abc52485a3260103d61ed8d6b01ea24ec53b88411df625d20b8c039003a1a8455383450d7203ac35d802501ae43440b8822881af03ac25880d682e300e400e86a1154e03ac53386b90d760094868841103c503ae07587fb20c203ac29f803914ce3ad2075c03914ce007435c86a10d761a040f680eb02e20d145458aa1145e2a9c5308a1314923d5c9e882db002e076471e82170c0505c601c8a67003a1ae43508171154e0fcc0f1841104531c1c57541718072299c75a8a67062e007453386bb0452007435c8a670b22007435086b907e6299c0b88a170f62283a0b8c9d710c229e2075c039003a1ae435086bb03da28dc5498adb154a29a450d83f313ae2ad201cca670ff600e410b80eb04b605c438393611249096e01c801d0ff600d412d91c316ee3dca12dc0390ff600d407583f504b6085c25c8a67003a1ae435086bb03da169c2e9853118fe131c3a740eb87ea096c01c82170972007435c86a10d761a040f687fb1df614fc298874f0f2e0bf4075837b0b4e1f9c38a90f687eb00e410b801d0ff60fd477d853f0bba078c2d391c316ee0dfc4bd43f5807212e453387fb07ea1c1c82084cd14ce1fec3e48c0b13dd1c1e53381e30b4e108e651860c87eb00e410b84b914ce1fec1fa87651469096e01c8a67003a1ae454784230e0e096a3b2c7fb1826411c17c83f5042e299c00e86bb04ee00d43e2827513de118c3b8873512f63f542074707803a1ae410b8a8d14ce2a3c3fd8efb0a7e2a442d481e30bbb03ac179827d06f60adc0a9911a8847007435c81ed1526299c54786bb145a284417083cf1df614fc5488a47031e1c1a1e7c01d0d72299c2c8425b8f6229d201cc01d0d72299c01c8a8f0f522a7201cca67007214fc12d84b900721fec3b283cf08460bb463f827700ae05ec0ba8ba909e61df2211c0390a7e153c3b28423076e007435086bb0ff617745208aeb144a29cc79489168bbb00e429f8a671eed0f3e3b28039084614fc533801d0d721a8435d86810ff60f3c9b08f750bb90f3e25c8abf14822bac51283cf23c20bb446e805718e248ca3b2c039084614fc533801d0d721a8434087fb1bda4d847ba85dd157e2b7c57545dd8bba2b4455983db100e1d9c2ad8d9f15a517762ae8b5711ea311c2a6c7ab2711108e53381ed0a9900e625c8a67003a1ae435d81ed0ff6108c01c90130b9617743fd84230072404c533801d0d761d945198a4d17fe285a3b2c1ed003a1ae435d84b90ff6108c01c90130c071ea42e54039884612e4533801d0d721a8435d868103da1fec30187a914b62b8c52085cb02e6063c16a80388c072b0c5588a33158a29341db8bff031e285c8299041124e3dd44a444c7a1d612e468b890318f62b7c5288a7f14360b5c263442383da007434086bb0d42299c47b8423094f1ea4575442383da007434086bb0d42299c47b84a70eca108c3d48a5a8847007435d83b70d0207b43018a270362168c8ab842291ef2b0c5198a65158a2b3452681b10592168c8ab48eb90123402362c0d1013e273a06bc525003a07b43fd8ded0f2e078c2d38b971c8a035c26b84d90b2e4302115cab5151a298c5188ab714f2226c2d190611495078e53381ed03c6085c115854d9586129e3d48ae2862b08bc11a84a68457007435081e3042e08ac575801d0d42299c3d48ac48457078c10b83150d8a1fec0f6801d0d761a8435c822b11d629cc2a6801d0d7628a40c786810ff63bc41a2855b1d4e4c02475c01d0d76320c35081e3042e1ae40f688f711d60d140b9842291ef299c00e86bb06da2d543d48a328d8b299c362431583c6085c53383150d8b296c3d48a4c862b227c63d8c710ff607b400e86bb0d421ae40f182170456320c3628a29062a38ec40d46c5842e299c00e86bb0d02168c51986038f5229022d1c8a316d230e444f8c71036235ac0c78f2107fa414a115ca93148e28b452f8a95153a063c16181b106da455c2d1889f0dc6))) (q (q (ReplayFast.packedGroup 6 0x26c2ad826b0d5212d431482ff0e4e33142e380ff006d1cde39386da8c5f18bc7b0868310de2baa362cdf106a237c40d385eb1be2134427a45d584b609e43628df10b0a1efc0d385d509e91b1638286c88c1b1f943f3837d200517162e9903e8b2b0cc43dd865e89e71fd411544238a2203a46e085c512fa15ec1c342638e5209aa074c42309e61fdc4c285950fd2098c39a875301d200da2cac4230e6e174a211c4f3130a1aec36287f70b2a1834478800110c2173c2114861803a25a446846c589e61ae44c244f389e618369ae826a89e71444279893f10c2197a279c4f30b2b1fdc2ca826a89e713cc362826b0de6189497385d3194513ce49f865f0a4e14ac2798a9315b629a462d8a1a89e7144449f865f0a3a149c2958001003a25242798bf515f218345308a6514e20edc473460d8a56149c49f80011286251c30644f38002227c48184f30b4e328c49689671422362c52f496787b613a43d685409293197c0008ae6928f328c2d384f29287242c453893f0cbe14ac00087b11b16285a49fc6c50fee0df41bf85d316ea00da496ca97143e38c453646c58d8a09aa492c6a91895248639a903e922f007c13749138b9a4d022e8c5d113cd093e333824f0cc12426175912c88771fd459881f70e81106e20d84f7087523f62928c2891ef1fe4478cd0711d7174c3f248db8922122c2a848d584aa00da449c3790821171e2ed935e89fb0bbc44940b39162140427e80b30c56171a458c7771615224e05a887f84fe440241ec08b0a4a3e6c07988012279041e0a581069047141c1f784fc8e131c24725481d8bee17ec22889468dcb1ffc372480793ee0ad23fdc4bf097a410c89b47ef85e6250a3dbc2f10f6d1fb624689fa8fd70bb426247df8a3a46aa3ccc5211f251e5e2db92788c7f130431f80ce8ecf0fb425a85c509f91d9601c84be8eaf1ea4544474f8a3a1c1a2cac5950d891c1e3568ba68943158425046058fea47e2250c5a90c0a47b21acc16f06b2367a04fc3db11ba240c27485b9013e128232fc01d0c81196e29287988b2719042c9870c8c832a1c914800112d1164e2c98a890fe60c522c9c7ff0dea475c7bb431580021bd43948f8f1bca164c18a87608c372e244494613838e3c2a2f5c27b0539168e347879d16e618da1a9c19f06a5166e17785170bd514f603b828a8a07174c3f443fb87f612f227cc7ef0fcd12ae25584be89e7137c38344718d26168a112c79f044910ae160842a878f197c9144223896a088a1b9c27f127d0516259814484a709dc4c9423d89661f7a0aec48502b905fe13e8470825309dc41e410b8e722072062c7f90c39024e3bd80c5057205f415b91310126042c1bd861282171bf443440938ef6031415b838300020dec15c8f17200644c40ba84b10eee00ec094829702fe0dcc1f485030a2e024c0858b770b3505fe5c983c70caa1d6c0fb41298ef6031415c8f1720060adc898837b02ea04ac14d8b7706ad03163bd8001016e03141bd853d02fa384c76f40c5847a12c405a80c502fe19045078a4514ee01f468784b114ee000453d80b509f202dc27985670aba2a1c53e81292262433a0bfc0b7016a13e404b817f239a1fb20bfc4b1226205fc3d28b77144505fe000825302fe29347a18b7714b105fe46a817e82531fcc094916a82ff00040bf8b77074d094e0008b770cb508f627984b1016a031412984f9016e025c3bd8a211556295c11e861b150908f600082a106f6259c11e461b85ae01f40008ac9065243c41448af3113230046348fad097e033456a855b02b21fcc30d42539212094a308cacb15ae16a455e41279226184208ec127023a236211bc23715ed0f3e1e78a428e83400c81f471195ae059c51147079a724f1c2738d17014228422caca0707061652362c7f70fd21f9c3a085d28cb72ab45508f4314ed185632d8ad88adb15b4690461190fe296a1d1ccd7207a2e3a1b9c50f074507e61b98ef30fb50516044858709ad02fe17c8525004a38140fc8145017e163e258858f1bd9180e04593388bc702d421245dd85861a1c7e545c983620b0c34390b882df1f2c2cc8ea081df0adc07880ef11e202240b7459f97921a6c3118ffd0a4a16467d78fa28b1f0be428c926b0c2a184470244fb85e602d427d877b197913ee28c8fc5161213ec28c8b0907de3f140aa827f1259055e0ab81cd22a113ee27d8ea489e305540ab44ef896638a426984d725060efc2cf44cd811644f2263c52118a512260008af1003a4dd2231c36b2319106e2858c2088231ccc33e428f851e2b5a1fad2bf141a0b5c52143cf86da296a1a2c4b50a3202cc8f3433d825608e414a835484d709ac000801d25dd0c5e52a87a714b509ae00e81ed9e9a07b4577425b9f9a37c4388924684a705c43bd82f304a624fc01242538a3212c4731423d864a384418e422b803a3702114c6a117dd04a611e84890251085e3bd8777067905c600e8171096a37020b8c4b502e21fd40fb913125ea460c277842283ef17845ba41ed8f5a2b2a0b8c1710bc246c20b8c1712361078e5118a7114b22b5c5568dcd150d05fe03e84bf11fe21146078bb51a1505c62f188fd006d05a681d882281eb1aa42788b8c81af189c938403980de334a00ec0d70072299c3fd80f509be085c00e8c7f0a161724670401d82d21fec06b80f5202600e4533801d0d72) (ReplayFast.packedGroup 6 0x205c15b40ef8c5a250a065c239025600fa05cc72d0db6081c730409f9b821eec91440178d66309200ac01d15ee005400b85bd0d660f0c787826a802b005c04f8a4115c602e452d80ef15d6032c290801d0d722bdc00a8753004209ac9ab86b90ea6296c00e8af7067614843c982d5031e03cc1d48e8920a503ce13e83cd086641b4252843d02fe0de401b401586762b8c5758a410d0e063c539806717e2225c1d48c3916d2172479f801507a210ba077c01d15ee16f4135801d01de12cc6e040ef8c52027c05c8d4526ad02e605c801d03722bda05cc27b15d6005c04f8a41017229cc16480ef01e6049c67688d0824f049c00b80ef01e61454629826b09620a4c39f4127870e3e1c2bb865e81e7145417c8c5281df005c077822b05f20e1c11e808b17d644b2077cabf148202e453982c915d606c400b809f15b200845128167014203bc1c385210966007410f80f3093212a42528df9024e0d7c15588a518d2248c5808a1d0c01049ea22831d063e13bc102925c81e71ae41c384b30a4244847138431077e014c3aa88db092637e413080f7068638a2077ca25157e29cc56c8f75044a0f5429f8af68173005c176801d15ee131c2de4017802e296c0778a25013e2b6454e80b9157e29040b3801d15ee03cc1188aeb0d1a12844a38acd070e12cc97e826a81e7007457b801714b606e404f80b9002e296c00e80f315ee03bc5128ad902ce2a7455f8aeb09422b342598f3d091103ce57b8abf153a2b6444388f5188e0574079401794822a740778a25002e027c56c82db024e2abc03e81670956007430a412784d623440de862514822a740778a25002e02e455f828d1786049c3798977212a05dc1d484050d1a0b3e39b8aea851b22640de8625148203bc51282db01722a743798977212a06240bb83c51746197c36d89430e4e12cc575892b0d1a251a0deca4101de289416d8a9d002e28144d289c715c633a40c7801d15ee06f44978881113247740f291df03560a3440d8aeb0d422192146c6eb0dda20c419d90e3101906f64208a9d01722afc04f8127037a3dd427141bd953a290467480ef144a02e457184b3037a2bac2ca8946837b29040c780ef144a0b6c1418a9d002e02e404f86290d421df443281ab03ca21e4591856304fa4d5a093c3d107b61bdc57540ef81722a7452080ef14e6032c29280bf14b6007457b81270d26063c19d8067112e2da46e08bf109660ea426983c715d606c4648412784d6032c57180ef14e602fc52d8a410172007457b8525157e2a7409386250de625dc575818902ee1a340d883db00ce1b6c49c889681e72bac1c383f681df032c1798025013e14947cd875301e600743ad826b26ae09f407780b10c5a515443440b9817206f4557828d09f6178a146c8d1004a02e40de8aaf0b1e027c9ab828d037a2abc25887a10bb10a3601280b9037a2abc2c78a5b148229cc2588519153a2bac346828d15c6063c1fe428d813e009405c81bd155e163c9ab84b110ea09aa0dec4b9019502e605c809f003a2bdc56c8aaf202a057438340cb803a2bdc3d2865f0f76444a05cca41153a289400b809f15b228144d289c70a1612c405c80cb0a02435c04b85a702ce0b84134885910ba216c6388c7b198e247c00e8af7037a3eec2fd8aeb0ab614cc2b9868d249e39641d4806f23a20b3c3568ca114b60cec1468e0d03150b3e1d48af70b2a3d120dec6a11ce609aa065ca41153a289400b809f15b20f4406583a9037a2bac212868d012e1014472884504d3059c17080d0837b02e4065827f07520f442588a41153a289400b87eb14b6375c5718ce9031e101446e8c710c75032e258850b0832007457b87a11e7a2bc205cc3f30172142c065823105f902e6258850b017206f45208ce9144a29cc1678a9d002e027c134924f0b2e160c6e0426987a22b6454e8a250752119c2028e5911ca01bc4228caa837b06f4258850b0173435c2808153017106f60de82fd0a1630bc8608418837b007457b8a41144a29cc167809f03722bac6768df90e7e445204fca4104ba2a7400e8801037a1f7c28e8aeb0d1a027c63f80bf144a108c4a3409f84ba2a7452081bd0fbe2bac346801d15ee200452d82690d5a2b8c0c78511157e0f6c04f8a25208229cc79f893518f6019a04fc7df15d62afc1ed82690d5a2b8c0c7801d15ee1a342f68a05138e005c16d833b0a560ea48af8acd050e0f6c44b8c7b16d2093c04f452b8d1a31cc8294511837a00743ef825d08450ff619d85dd17e221ec49a85c907fa3cfa0dec801037a30a400e8706837b2abc00e8af71002097454e8a410a2214ac51285cb15d60e1c3468947159a159c0de8a5b24ee0bb4356805715c605cc0c48d22837b00740de8af68b97290412e8a9d0a56289400b8511157e2abc350815d14b6172c03e82db0c463e8c7f483a90c7e02840e68a72824f2b8c34d812690d324ac13e8215128621a449f4947957e29cc05083db0362449a4a1c6db0dbe123c222493f818e24b6a0d831c8e0f0e1c6e045278a4e1c1a473c49705e209fc75b486190c234fa3a6c053009e0c243a648d1803a2bda27ccb2f09e213e2430c3c30fef05d4672475385e6196a2e3c491165d158e55f8e1514e513362b18678866b31c45fa83350c7503ce17c852501e613322cac4b31cf503fe28585111832026c09c85951832)) (q (ReplayFast.packedGroup 6 0x27b44e485b11f220b9c624878484771f7425987a913d108ce0d483eb0c460a343de844707da27941e8869d13c20e7c50087050c9e0ea420583ad13a20b741e3803f046608e43ba8b3f0ffe281411d8fb2878f0fb44f283eb07a217f40ba88b5140a3ecc72785a70b76156c4b289e8875b1c146ea8f99167e27a41718a050b763eca1cfc28d073e067c4e8439f8c460a340c4805d00b20b747cf895f187207840d588b50f3e281205ec0bd0bf90a3601480450056010c013804103523b0414683898f422802146c28d13a20b6c4fe835785ba00a4022802b0086009c020907b1336063c348900d1872257c87042fd803a280216dc1a904d50a3616d89fd003a0a3216dc029005601040218045004e06a416d8a010f423b0216dc2e305b601bc01480450056010c013804103523b0402c805b05fa266c8e4896112c631a440f80d313920d0c14b82eb13aa26741b687ad0bcd0d0e193932e85fb188c037805900b61e144af8961198e31a406989c9010e30dc32a865107521a0434e90d485b70b8c3c28963103e44a4997426f864e3194997423b8b6227b20eec3bf09b903fe4f68a05277e4bdc2d880ff13c906a60d481dd13e21bcc0cf8fe283f709bc3c141dd80ba08ec4fe82e300b21a440ee81fb23910a360dc8a00847b1e8c2f3423b847a28040dc81a9835208ec7f089f08477274411e8a0103ba21940d5823b067630e445c82d5265d08ee0c7805d00b20b540f041a98c52074c0bb828d035208ec39b42938de607ba146c17703ba3c3c32681ee84df2f64806424b833e408a11ec1dd047a27c431486fb204605dc39b423d803a27f434882e303ba017402c878303f7257c61c81e7035621920eec1dd0d420b8c4fe41dd83ba1a844fe41f3845e37920eec68100ba0164705895f1872331c0f381ab0d0218a402c805f0e4e1a8c33f906513b9076e3d489b8822b18a48a94033a37217ea00ac23d006614740f9801482231aec3c94033847a0074977801d1b8200540ed8ad9006612cc26b806f04962a249f8844103ba28940b3811514b60234088803e822b00540fd842b14e5044617b81150221077600e81dd028a0d5c72d8ccb007d092e259936883b72b6400a823d097214946708a2503b6092c52d801d03f62bdc53988e1044a337c544424b802a12140edc23d0a4a289400a824b14b607ec0ed424b803a08f4290852515ee005417b80230d7609bc11e85210a4a2b6425c8ce1153a28940b38aeb09422b34539826b11c220a4544423d803a027a0edcaeb144a29cc25c850b0a42338454e821f123622cc448885703b6019c46841db94e628941628ad9050600540e989c7140a059c5808d49230e0a140ed839f06d2118a115c88f04d9087e1ed8e86840f143c3b341eb83d613c2102c18900cd07be314873683bf2f6c2ba41a392be331c86a419d800226e20cac695080904363c0895917ea410c7288d7d226900ce000801d013e00042bd8ad9003a2bdc0868a73002a00cc08a82bf05f60bdc5128a5b02ce065455f9229000238a414081a306be0e241c68a09012e09ac0ce8b96834738a46cd824b21da2e5a0cac4b30066000400a810d0af6045417d801d15ee2b645128a7311c22a24140877d0c5a445208ac001002a14845ea41118d76077401183ac80670004086857b002a00cc20d8abf15b238a4259801d15ee29cc08882fb144a238422c8a888223000400a82730d76196c011819503fd0436000801505e21aec4b683871c521d4c8598a25004607ec1d68a5a806704440008af700663ce49578ed90c9600dc1bc8d0c806700040d1810d00662bdc088cb35022a13d2086c00100c607bc00a4033800200cc31292ae80c31c646e840338f6a00040d18aeb00c2043457a811114b61a5c9a98e2915b22abc1038c1d0c9e29041d4868b006504360008015021a0e1a088c00105061ed40d180610a72179c19d81df155e0e1c57a820515b2160400081a315d629cc0888b9514820624345920e83bf00040d18aeb14e638a42c38709021a2e5454e80151482062457a868d241d068e00080610a72179c311822b15ea068c56c869903be087c10283c7155d081652d8af7138e1e144ac8c7b264a10da0efcb35022a4b120d1c00104562bd4030855b134a271c29c85e726a615fc2bd820515ee2abc52d81a31482077c54e8ceb0752393a0efcdc90d2a4eea0d1c57f26a6068c0008623252a077a115c001002a188c35a8b9f021a027a10fc00115ea0814311806115ee1a6434b8e290f0a25645fa82070c9e0ea4956420780024a52102c62326a616040d38206821b38a42c3810c83df1ad403140618002018452d8205057e07bc10f8af5193e23b431188430e9624941608a7283df00040308a5b040a08ac0ef81a3166a38a457b823d03de2bd211ec0010f76132a115c00100c2296c10282bf0c46087c57a8f1d070e149416b8a24843f000403093de840b005452082dd15e9018615f8061033e04b415f8205052e1de4103cc9f03bd0816001862703bd07be000828327bd045623383a90ab600042bf8585155e04543bc86230c8e026c57a81bd27be393a0deceb9052e0a7415f806f03de1e1208ac649166a00045cf8115002a290452d8af505ba1e144ac8bf500021614557855b214d05be1a986c50c61049e0938f9d02dd05fe25d8288824f231c3e340f3a7de) (ReplayFast.packedGroup 6 0xa41fc8073038625bc99e868303ce25644af896113ca31c45b48c6901a6034403481928387272401289cd038e47d48f281511c9a070a0f3c283023e009402c80430056016c013933d0d0625644af896118e22da463480d3010a01bc423884d053621c446081890c760eec1f081b50ccd01ce0f389ed1392047c01289cd00b2011402180410056016c013802905b625644af896118e22da4634892301a60344039809723ca25bc341819313ca3e44197c5a9060316c42f341938082010c0148045004e00ac01289cd012e47944b782830542137c0578c0310a221540d5886b1186199c1f283a1032618ea16dc11f0f09079e13b8025139a0ba40f3819716fd063608f805900be0edc347818d0f0d0a364f88cd300de321a11dcc8501a1079e4e48277004a2734174811f00b2011402180410056016c013802903ce07ec146899b047647944b7933d12c231a4069806f1c3908ee014802b0082010c0228027004a2734146899b023e016402d8097047603444b78c6912c24cf2146c2e904df1adc774423b84ee00944e682e9038e47d4355895483f7272401289cd03f647d491791e483f7277408f8025139a01640228043008200ac02d8027005225bc344857511ca331c422895f01a64cf40378cd313e1079e08f8059008a010c020802b00b6009c02f80290a0e12c42e881c30b9a244c72284ff104627741e8809712de1a242038fd701a1070e08f8025139a016402d8037236e070c1af8c03012e26748c280d0823f0b644e882cd13aa0b944e48025139a079c502811f13ea071c8fa86a5092e19944a8411f859a27540f38a050bce0b644e882e51392047c4f2812906f61ec44ec411f83ce179c16c89d1023e27b415f805b00be16a42ff891f18b2357c3c089f10d023ba20f3c2cd13aa047c4f6804500860104015805b004e017c01481e713ca16c42ff891f18b208ec4b787810d0207ea11dc025139a011402180410056009c0148877075907ee08f89ed00b6017c0f389e50b6217fc48f8c5905b2274416689d5057e00944e687a71abe27e450a89f083cf0b344ea82e513920afc01283731399077e2b0823b0f01047e08f82cd13a9047e08f82e51391047e15f806b05b22742035c025139a0dcc13b806b0eee068c08f81a98d7a245a08fc025139a047c4f881a90c69068e0cb880e80d700944e6837304ee01ac0d1811f13e227fc0d4c025139a1a0434f81df0f01068e01289cd0d7a009448b89cc823f27844ee868f0f020edc0d1406b8116203c0d0858c804b00944fe82e303f65134020804300520114013802b035225bc01289fd0d162ec401289fd00d62744020804300520114013802b035225bc345826f0082010c0148045004e00ac0d4896f00ba016401289fd0d16079c0d889d504ee40340c4805b052e0a74175806f139231b43c4406b8082010c0148045004e00ac0d4896f004a27f434581d300b6017c141806b12be25844b18c391246207c08f8705051a1ffc6d4428d83f60a344f687ab13b21c3c4f485ad277d0a360fd8efb0f562762035c02513fa01040218029008a009c01581a900d625ba0fdc02513fa0b8c020804300520114013802b035225bc3458783051a00944fe82e3140a07ec5008041008600a40228027005606a44b7868b03a6257c4b18c39103e047c3828343167d0a3601289fd05c628140fd8a010fe201040218029008a009c01581a912de1a2c9b0904713da1e0c2ad823b92c2248c97b41fb804a27f4020804300520114013802b035225bc3458781004a27f417181fb13a2258c40f896118d2257c61c8041008600a40228027005606a44b7802513fa1a2c02e805900b6079c0d581b113aa09dc1ce835f056a0af417580ed812e03b20fdc963103e00944fe82dd0191078631286f31a760c0436c845b1d71009601282fc81ff157430040c986764cba012c1a903a607ec4e880c9057e0b8416489c913aa2a64012883d070e1e8c4f440c983f62744064932f133a0c9c197835f13b209e407f89d506da281421d80e90fea1fa43f38931092903fe6b281751b9d03260fd89d10082010c0148045004e00ac0d4896f00ba016445b88bb10fa248c06486810d1a1a1c4ee89f104ba03fc6f38a05047632840c489d50362078211dc041008600a40228027005625dc1d640ff93da1ed402d805f01fe14843008001074d08ce1768ee88193237c43e885b13a201040218029008a009c01581a912de017402c805b201a079c0c481ab0362275413b82ed17520a6c04b806f0192272454c866508ad07ee020804300520114013802b035225bc0e9828305aa0cec99788b710fa07ec4cd8687023d07ee3d089f906760b5499788b7112a3b344bb41a9835208ec11989d1005201140158043004e01040d48ec103f60d5c1c441fb82f207ea119c1fb035209e438641fb84660b6c4fe828d031200a4015804100860114013899b0d220b8c0fd4233846627f41468189073e281400e944c873f0074500862300ba016402d805f0fa203a43978c630bce27b472b82bf0ac206ac1cf860084670b8c11989dd0d2a0a340c481fa846708cc0d486231ea61cbc5028029008a00ac021802700820eb63d38ec0873f37bc0f04233835208cc11dc26b13f904ee34e879910c21d2c09d42338466188c1f689e5051a08ec5028175116908ee11d851b0a46))))) (q (q (q (ReplayFast.packedGroup 6 0xdc5bb81848387270c17281bd801e270c008919d055500e601c89af059a004401c89af001e260c6ab4039810a26dc01c818d13560b8c0f34039935200e44d582e703cd00e64d48039135a0b7c008800d001e004c5fb8d27137a257c4b08cc716d231a463080cf138201f435886250de626d472589b31e1e1a243c540399b22258463482e500220034007801317ee033c01c89bc81af070c4d680c91386004400980d7138a07844d782cd17ee26f40ef86810d121a2c4d989ab0fc21c140d287792096195c3e089b507520f043e6855b0379077e06489c303c226bc16681de83c3035c4e287f10446271c10289bd038626b413b80d7138a1e9c4e0824b0ea2067c0f0422381ae1ffc4e242058192270c00880130621035e10280d683bf03240ef89c2840b000410241fb93561a2ca2841c38386271c00089b90fe206120e1c0c91386004400982d9038626ec0fd87ff044627048c88c608447004c00880c913860b645fb89bd0c4a02144db89c50f4a26c45e882058f4626e20fdc1c31376004c00880c913860b645fb89bd135e1e4444f88a3114e31ec5b4896318c238dc4e086810c4a1bcc3ff8651040a27120e1c0c913860b640e189830f21070e06480130022270c16c8bf7137a02140e189b51f1a1e9c4e0827f17ad079e34581df8f06257c5b4945083871f4406485ed002600444e182d917ee26f44018283010a26dc007878512be25845b48c6918c22ed44e089a90c4a06344d583310d1626c4334892b0e2a085475e418d85de0dca08fcb39042a0d6a07fc7ab1361035e3cf89c681931fd4064408581fe271c08f87f501ae26e40078013023e03b4276890317ea03fc4e380e91376412404289bd0d0a1a1c4d989ab003a104c82f8ee1138a26b44da856d1351021606b89b9001e004c08f80ed09da242c453884501fe271c07489bb20920214006818d13561a344d98edd04d226a20c6c795057e371c3c8411f9386035c4dc811f030b1e8c4e2411fa0921a0c4de80ff138e021426f801100261fc43828385120e2da433587150fca3ee43f3876d030a121c46a40ff81ae076a076c5bb0b52005407489ba81af034c4e18001138e021426f8011001e004c88e838522f21a2c3418907135626f45b48c6113821bcc312910705b226b2069c0010193271c05ec01d015f1e7c4e240858022004c34086671276210485740739e4226aa031c7871b9642ba02fc69d0c460fb43fb867a80bb138c558405b84ee071c4ae405992d21ec456540519432293a026c04f00a224b407b4045803a2b22021c04305f6318a021c0e90d521ce431489250cee0f4433c81ab05fe010c0268001008a285c3d18a22808b01643d180450596299202ccabd0c2229c405082cb1e65013633b85c709f101163d190fb156215045328f310a75010e8018c548083400c4574005804a0014006883a804b00944fe82fd0f3e08f2014c2c11411009608f87850086258c40f8957164600940d5804d13aa047c31e80290081010e4f680af0bce281408f80c906be1e1403989610b4e248c5be92f70ac22802012c02513da01344ea811f0f0a258c40f899d06da0d84020ca0503262762015cef50fb500a602689d5023e017402d836d0739009607f8024804f1b1426d83c51d7217aa012c9e5010a277408f8025139a016402f878500e6257c4b085a7198e31a406989f1004e0f4420386810d1227d41f7862310ca330c50287ab0b5a27644f482230179009e04289dd00e6169c08f878512be331c4b08c6901a627c402f805b124618042ad877f004a27340228043008200ac01380290e7a25bc34490d5075203b44f0855d13d2018c06b40ed93ca047c02c805b1c8a3e3428684db1a4a2722069c9e5010a277408f805900b6017c347818d080e27841e88e451f1a14340768504810b00944e6808513ea034c4f680ff13ca18ac5dd40ff865e01ca069c025139a02144fa80d3015e2812069c4ad0d561fe43978eb111d5021616d808513da02bc2f38a05009a275408f805d008a010c020802b00b6009c014896112c6248c40f839d06be0d844ec80ff13c2034c4cd868313da4efc0ef85a716fa280207fc05b00be03fa069c025139a232482240af809a275408f836d015d021601289cd0d7a01344ea80d314021ffc0e18a0506da021434189f10f4e1d8c4fc41c381a628043ff80450086010401580270052064c4ec83150f5e3b02069c11f2422034a0c9c7f911ee341c39a85c481a701344ea811f00ba016c1ce8f6f06be0db44ec8a050ff2341c2814085809a275408f80848193047c057d2111339021671b8c57133901ae5c38fda809b01ac4e8811f0f0a258c40f932f065227640648a011df627b403589d1023e00944e6805d00b2016c3c2807312c2258c2d3832f18d2248c40f89e525ee4cbc1ce80c90ab60c9c194835f1402276413e831f1c1e41b44e480d101a6025c03e89e10962136c26b87cd0efa1414206804c80e7047c833406b804a2734174807300d627b408f82db04ee017402d805f12c2258c491881f0bfe4cbc1ce832706be242409489e113ca32d41804073804a273408f805900b6272414689c905060a8408f80590082016c013807313ba07ec347818d09be1e1c4b08c6901a6034404280691b5602ba039c9c904ee00944e682e90542047c02c804500860104015805b004e) (q (ReplayFast.packedGroup 6 0x6244b08c6900aa271c00780d3025226a4067806f236602ba069c017137e0ddc1bc803707de1ccc6cb40578022255c5918055138e003c6ab40558072270c008800f01a626ac02a89af05a2015c4d98bb31b91015e02b89b7002e26fc06b85a11379035e01c89c301a626ac02a89af05a200440078bb321c1015602b89b7002e26fc02a89b30d46005c91589be80ab034c4d5805500bf00e417189c280ab01544d689b500ae26dc06b80d3135600e44e18017137e00440068dc90d2a256460d8bf5031212f41d483b722fa26f202ac0d31356015c4db80391386005c4df82dd00be01543c8405f81a626ac01c89c305ba015c4db8017137e229c4b18dc91366017c4dd85cf1e4e20ba02fc0d3135600e44e182dd136a229c4b18dc91366227c5fa8057136e00044dc8017137e157487084bd137a0ea402f40d380ae26dc4da80391386005c4df8011001a003c06989ad01da26cc91f80b3135e26a49d68bf881db03b400b89bf0072270c34789bd0c4607c2076c0ed137626d400089b90aba00e44e180d3135a015c4db8017137e34544d484fd135e0b1c3c38b250f2103b600b89bf0d4a26d400b89bf00ae26dc06989ad01da1ddc0f840ed802e26fc2e780ed136600e44e1810513520b7c07a41058a2601043a281c50c1503d600b89bf001a003c03e863f019e0edc42b89bd1646188c3c885e90706055a076c3ed0d5622c458940d380ae26dc00b89bf01a60fb435588b101da26ec2e78b1281db005c4df8057136e034c91f89af0072270c05989a905a6070a059c6ab07da145c05940d3936a015c4db80d7002e26fc01c89c3001a004c4d980d3097a23ec66384050d021a3c4de8623034a2e4a06bc0011372005c4df855b0aba159c4dd89c50b9e1fcc86787c7020a32347bc803708ca051c30e40578072270c02b89af059a0322069c017137e0ea41db8e431379032626f80bd8072270c864838480af137c01c89c3070a21044b08785136a00e44e18017137e0b8c17282d9135626a44d6805723ea26cc19f913080af137c01c89c3070a241c6638017137e00340098057083a26f4049c68f206d015e01c89c305c626aa01cc0570072311c1c2403990ae00e44d98057136e005c4df8011001e02f44d78093137603244d4875d135a0b0415488a510820216007801309d6473c2d880848193003400781670596034205ec0391366097405e8857002e26fc01c89b30d4e003400789bb019226b43ae89a904d226ac473815c819302f44da8857007226cc00b89bf001e2ed43f789a8817b215c00b89bf007226cc353800d001e42cc3a989ab1352024c13489ba812700e412e89b2807300e402b89b7002e26fc006800f00261f7c4dd80bd138e00043fa8c63137223f415f80ed1352139448588451a7900e602b89b7001a004c4da80391352024c4de83b7019226ec8578907198e101434983cb135503264da8093137a0edc02b89b7001e004c00e89c5239623d462384e5205a03b40424093807226a402b8017137e03242cf4085833a271a01cc039010a0b5c4d6408580720afc00b84c5137d00e602b89b7136a005c4df8085137a00e4006800f00fa033c42b8c47215d02164da8017137e003400783b70c7e01f44d68085090a26aa042c9b5076e005c4df800d00261a4c20288dd17ea04e425e4057802e26fc006800f0026015c4de80c91ffe26cc04289a9012626ac34980d3136a0edc20288e5108a09a411489ba81a7005c4df80c91fa1024e04289a9002e26fc0648011001a003c01786a901ea3a044d68fcf135e0fd45fc89b4810b005c4df80c91ffe26cc02b89bd0022003400784fb0a3237b44d789ad012626ac161808481271aa496540858d26063c0ec405781a626e402b87a9138d015e00b89bf0d36188c3fa872f1f9e133201cc2311359005e01c80d7010a26dc02b8017137a1a1434389b30d7e26aa00bc085136e00e406b80570d023f3c4da8011001a003c00b87950f2626cc15f85190d1a26a44d58dc713e626bc5fc89ac80e71f9c3f292e72005015e008800d28a224f44418093137a015c0399451012626f449e88a712762f0c01c80d7010a26dc0068013030a30b43cd89b5206e26ca0c2c2bf05e21e4202bd451012626f449d8bc3010a26dc01c80d7001a004c4d680570d7e0bdc4d98c2d206e26d202bc039135a514404989bd126a31c449e80d7010a26dc4d58185135e0bb463f8057185a14540c489b5173626ca0c2c0d7010a26dc01c8ded1352229c008800f1c01024e49e88a7110602144db803901ae0044006800f012626b44f989ab030a07940c4878d00af37b41768c2d00ad061606b8039057e2f3a049c93d114e24ec634803901ae024c4da8185135e1e4415f82c31d8626aa0c2c03901ae02144db800d001e404c6e389a9284a26aa049c03901ae021462089b6807306144d489c30072271c00089b9010a26dc04982cd05b226bc4d6812906f61ec44d84093830a26a44e18039138e0044009819317ee26f43c2895f16d2077c4d781fb010a26dc17780930b3626cc344945083bf255c59181bd8022003c1544193830a26a44e18085136e00e44e380d71dee064c4d789b106c206f20c2c9c305ca070c0c289ba8387003400781670475061604289b7138600e44e38e09138600e44e38001137202144db835f038626bc1c183812006) (ReplayFast.packedGroup 6 0xebc7708a8f076e2ac425e88f511f2311c4b892070f4a15141cf80430b4e0a321c0c38107062b2a1c0c7b5070229344678dc087031dfc1c0807d097e23fc607879f06760054444860514c901ce03983af847a1fd400a43ad8c4a1ad43fe43a18706370211ec383047901ce3bf8381010a01cc135439f8cbe2cc449087e487132ac40d8868d01d50e1673c8aa082a70dec3738153029e359a039c6f30c4a0e143948072870b328c37980e90c4a1ca43f387ed0db10e0e3bf804487030114565437380ce29321adc0d31d7d013e029804f06110d5e25b8f3c868f09fc91843438786447a1a0c7f516f212bc24391fc867f06c45aa915706be24a400a40e18786243484286b3223e137446480e0865f12c473e4311811a0c0659087cc85ff12c484b42fd832e4d1a17bc27712110bb63df93e7162d064e0c9880485cf022c17a8e25107d0b7e3bd81a28457011c11540e181c2008216dc7931002379c04842d7998a1ccc66d803685a7507c52d42c7873a0b0e11081c28583059c17291950f110ab600092ee85572bd45718baf15d508961128ac085534254577429b8bba227a146cac504eb345c547426986720d1a11ec79f159503b60768092821b03540494025a61e018a006c00d004a043211dc00d004a2072114c025001a1fea111c00d004a24720c5c025001a062a103c00d004a0eca102c00d004a44d2101c00d004a080a0fdc02510d901d6006802500e90256012800d012902ee00680250175079e0128fd283cb0034012834083c300940068da083bf0094006882a83b7009481341d9801a00946d841c5801a00945dc41c3804a10e20dec00d004a1bba0cec00d004a276a0cac00d004a10fa0c9c025001a440a0c2c0251159057601289d282af00948794147804a3f6209cc00d004a401a082c025001a402207fc00d004a0eba07ac00d004a4152079c00d101903b60068b2c81af00340128b0e81ab0094006883881a700340128814819f00340128832808f003401280468193009440940bd804a20d2018c025006102de0128830815f00944054093804a34ba042c79f0029018e51f8a7115d22a6c83886d280bf1d247e48a3680b31dc490e827480af0d2c88682b080ab1b84246878e80832a147d98a788073016432040178c56183a009c79f0bc900462ad86c8801f0234590400d8072270c00689af059a06f445389630072270c0068cd1135d003602a8039138600343bd800f05c60b6417289ab135a068c4d4400f801a00e44e1805500c63e32006c0550072270c00789a9001a0b8c16c89ab135a065c301400d801a02f2007c00d136e00e44e182e500c5003600689c70072270c00789bb002226a417281c28023005c4df80550a1a3f1c9308040801f00344e38017137e01542e78c1f104645b405b8b85006d003602a803913860034007801300ae26ac1718085136e3e3400889bb0a0e017c4d4809313661a54635878900de257c66389790329024e00b89bf040e076a02fc0550a0e17444d58017137e017c05a81cd0c4609fc15e869902ad004601c89c300ae26ac1718011038626a2008c039138601540428f8d136e015c4d582e3002e26fc006801300be404431189b31b92024c008408580ae02144d5409392be0624663819507521a6432940858072270c17180c880c7003c0099178802300e44e18011001a1a5464e8dc880bf015401c89c3002200344de90e10d22257c61c90bb03ca26b40c4860280af015c00b89bf0c4601543d581db136212cc49540578072270c02a805f00ae26dc61389a905ca070c4dd8f4703b5015e00989bd00ae26cc01c89c30d1e1e044ab8c472159017e4de8017137e017c8f289ad00c626a4177910104fa03fa031c039138626f402b89b30d1e0b643c1896118d2255c623895f198e0154006800f0026070c4dd8405019e0ea40378063136e3bb44dc9175015d018e02a844f015d017e01c89c300ae26cc3478017137e017c4d482e500c60fbc05b9225006d018e01c89c300c626da02fc0550072270c006800f002602d44db878112be255c6638c47080a101c04284eb1dda0ea424c89bb0b4e26e428f857b0c32035426e4057802e26fc0e386ab04fe015c02f83eb012626a4177895501e5024e4db803913860154006800f00260b940e189bb0f0a146c4ab8961188e31a477680cf137201bc85f405f802e26fc35581c70cf618a406b4057802e48fc4df40558072270c00b89bf001a003c4da80571356017c4d482e50f0a257c4ab8961198e311c6348385019e034c03789ad00aa26bc0e38cd323ca26f405b809313661ccc8bd40558072270c02a89c700be26a4172878512ae2c8c008800f01d9017e02f8057135601544e380391386005c4df8011001e255c5918c47070a13f44d780ed86da3132049c03913860034009809280bf015c4d580391386005c4df86a500be26cc3c28781057e1a3c4de862305b20b344d68635135d017e02b89ab0072270c3c28017137e1a9401c89c305b20b344d689af038e47947568e4d102d015e01c89c300be260401c89c300aa271c02b86951366005c4df8c47070a045406bc7a71381015e01c89c3055a00e44e182e30072270c3c38055138e005c4df8011001a257c61c81e50312015c4d690bb20f602ba069c00d001e431a02bc055138e03fc02b89af001a00444af8c3903ca))) (q (q (ReplayFast.packedGroup 6 0xa9c0a090ca8103130408b808082370a0408d40cb830e1a7431181e31aea148c93a83c319ca32544998c9f0de6067c0bb817502f222d40f580cb09b6000c88640cba0da032c19142178b4e3dd4714867083d70cc498d41e387861a7467281751a7e12cc3118c950e0a1c9c0f641b1856627da0c3c627118905c6023837482df09dc5a4416b878a05ba0a9c69903d505162678b76827704d454280010f622b2209acf9d1ed903c61bf837d006e1cd437a8b77091a1b7418687c881d307dc683874081c31c143f38fb90d62016205cd0470002015e1a582790562015c0bb9348813f258c40f895716460dac09a839a808b1ed46e08f4d0ff21ca4022409b859a256463d828912c6207c4ab8b23234e061c78d80b700d24202048c047111d018e3418deb1ebe3672021c7a7147500a603482a6804b05ac05880f0803b0074021809f008600a4012806301722a6c04d850b0846024205cc0630052148435c82da8137018c538802515d200a45118abd25d2018c01480430d760b6c28e828e804b026c0128a3e8137085c04d402580862bdc05c8a710fd629640128ae10052288c3ef8ad710922a1c13e826b1b7212cc5a440bf81a623ca05cc2a101371f7c350802900860b6c285828e805300a404d806380c612cc0218af70f4e39ec577409b8172026c07086b9017d038651f8a7115d206c40218af7004a2b8452c86330d7211c454d40b98d42026e538865b05f229640128525057e010c11b8a3f15c22bdc3d48acb0966026c574829b16a9026e32d82f90a4a010c57b879310020cc454387a919be2b2a012c043013e1d3c04d804315ee009414780b900c612cc070827d17ae4b4a070c0432451018e021806315ed02e6021809b004a0a3c51186ad25722b5c0708aad0a62328452c913b01d20e9a012c6ad004a29c43a9813a80c71ea41d0402580861ab40128a3f0f72027a012c6ad013603840218af7004a2ba43118fa30f522b2c2c881750a4a05145ca40258592074c0218af706da0a8404d80e10cb2018c01287150c4a1bcca0e89768137026c11880b902e2288c52c86230d5a2fbc56b815301d2142c16d91e905ad03a60218af701d22ab20a9c0430d5a2fbc05c8a23013608c452c8ad70b4a054c55683a72275054e04d8231017205c435686230a1635bc16d40b98136010c6e086ad0c4633141a285fc8137054c51f86ad17de038454d804315ee2ba434681e30a323a2c8458a5905e629c474187a915de2b2c31286f30c96026c0a28345017200da0f1ca230d5a2fbc0f1821f065e026a10fc04315ee087c25887ab0cde2a1a10fc6ad17de2b5c02185a5155a0e9c89d823314b1054e3568bef15ae010c27b8a2302a6078c1788c2f155a0e1c1d385a51bb644ec48f8a5911f21d920f1c04305b6142c1c38e4682a7010c3568bef09ee08c43db82db0a16078c3dd8e4681c3010c04f80e10a2a1acc25889df04d50386070813b8086027a070c13b01c103a63dd918b0cbd0386359898901d225cc0218af715ae1c440a98521070e2ab418c80e1123e23e425e87a707520aa20a9c04325722b5c074897314461acc6298ca121b229641a18387155a038489d40e980862bdc074852d04ba1ea4565809b028a327c0dc40e98086149c14740e18ab60e9c29080e08087054c02180e915ae00041128a23047a14542908611157a0e9c556821f14e244ec9558a58847b054c6f342259dba010a10fc0e915ae000437c800482a71ae402140eb86f6368a021c0e91536089455e80010c221fd40758153043e233c570804315d24e1c83886850f2a18144858e6505f6229c38a8df526c9010e0a9804304d5054e51f80eb01d22a6c1128abd000218440a98ae9270e1a344838b69047a3c044cc83410e2a2fb211ec2250fea2a6c51f868d20e23e246c48a7082a703a43978c55009e0d02075c0e91536089455e80010c221fd434086bb0d4228fc574907101d639940d8871514e22de40a98038844b098c3fa80010c1a00e210fc001000a0eb43d68aee839701dc03f80ec810b021400087a3000904262cb8df10b0a3f6c08481ca8373189c72541498b2e37c42c2820b01dd047e16e818f180a4382088c6832199034690f878280e73dc41958309029203c2022c8f11b8100be316811e800b09ac0028a33005e293416a80731586063c00e8acb07421fd43948ca30fce1e9432f8d070c420dec2438a6523fa019c3508891158a2c8c19f402f803a00e402286b9151e00bc56283a10fea001451983071a0e0e7c2d3900302a60e245324045805e2b1400e8acb07421fd40748ac1000a28cc3bf8cb324ee1e4c50b8a65008a197c1cf843b0b4e2ac41c48717070901168778c3a805f00740dc8aca800b1dfc0228005044a0e9c07485bd159500160028a1700531aec3dc400589e6104c27991f9149a00bc5628a65058a01cc56184f311162a3c34281110182089400e86bb15963f3c2b88573156215040b3821f0052249c48d88b310ae0da41b592db230e0014068402f89e60444060802f0d52085c5268fcf14ca2ac42a081671b86005400e8acb236a00a210bc2171d01044656088010a3a0442112c23d15420ebc5c08a17003a1aec8fc8acb1f9e1e4c5328ab10a3a089456088e1073e169c366423d875e08f42098a4c847b0e0450b83af22920e0c565823d002a01cc5618381142e) (ReplayFast.packedGroup 6 0x10d4033809b013e089c1af8369017a02bc40c80d7129e169c801849b15620f5c390848082ab001456481a30d06055451941838b4e39120b0c5c3019e24520aacac30c4a1dca09ac0ad03da02b456381350f4e2b32084c599021104d60aa8f8d23de1fc45268d01026a080a0aac005159247bc66a8a4c815b02b40c18160815b05840568155158a00145648acb02f21e140cfc9571646256463d8acb02f20014564835f0c5a00e41bd8a6526b20a9451981ab023606240cb837282c337045678215159a02b41af8155158a18b4022816112ae2fa45918c470352299412b819f1f1a42448d441a986f249f45a3419fa6d22b3a0b0cacf0c5a35140aa8ac5000a2b246af878115861a0437d8904815b02b46e0819f007202b60228183015a424473d8045030602b48488f7503522b340028ac902aa2b140b08ac30d0618b40228ac1000a2b2437a84a302921b7c36d87cd091e485419384d30a1a0b0450b40ad815a00145648155158a05846af8ac2815b06a40c18acd000a2b240aa8ac502c22b0c341862d12be255c5b48be90dea1b6c3d5871514f61f6c3318281015a08aa0d4c183042a2b3a0c1c7f1024e0d6410f4161830629ec0348a4d00721bec0b041838306067e3948da2830718b47c38a7b1b46344c66b81210dfa075401e83c504ba3c3c3a8825b06b905860a4819f20720f1469d41558c5a058439c815524e647cc02a817d0422191433c900303523cea0aac1610e7218b40aa835f02c21ce43168cdd030612c40e481a921d23cec33c41a982c21ce4316848b1ad21e3c1f8921508ba05f406586790352105426e41c982c208cc53287390c5a001456486450cee06ac0e0868114660b4459341838e7218b45a491170306214c0e44161846e0d7c0028ac9008a2b3431682750f0a255c5f48b23188e0a3c53282911a8a0582148cf8d2122138c3ed83d119810a3e6b78f8d2122138c3ed83d10e2a365a13ac0051592011415f825714ca09fc0e68d6f057227dc7c69091012e1a047694237959a05843938da2835301bc316800515922b0c1198739046e49cc2d3805502fa08442a5867f0cf2400c1e883f10d022ac435587811466255c08f8c47149a06a4275415580aa05540be854b207508de11b8a7b0466299439c806f008a2b046288069039229340458b49142e35dc7c642378e7218b46d18b8f042a4bd402a86db19161d6c2be4233846629ec1bd8237158e1ce46d14237846e1e845654233846608de11b826f8fe230d211bc2370b4e0dec02c4237846e29ec6068232846f1cbc8a741b184ee18a40e682150e7624b20adc15b013a03320a0c3a9193104f609e814109cd01160228237149901160348a7b008a06c2135d1ef1595098e1a5870c84bb37e41e28810846f4d840228aca84574704251421f949a01a453d41d5a8ae250a0d8cefb159506a604585408347001456486950d161a445478ac501962b0a0bcc7b50072075415f8005159206c40bc8ac3059a299431386b10c6905e60028ac9043e0014564822b03aa068c0d882bf000a2b240d48a8f0d1e1e044af8b6902f20a420d8c00503622b220d1c0051592068c0d8c2e31465068e0028ac9045607540d88ac3000a2b240d18aa10f6a0e9c13b8cd300de0b9450b86270a5e1a0466741b183aa0afc0028ac9046e1a043418ac504ae299413b91f523ca18ac0d84257800a0b345644237800a2b243da81d5057e1e044ab8c47059a0b943d28a65142e29ec13b8dc106f6476c09482b70b4e25ac55841a3800a2b240d1822b859a29920d1c1d504ee001456482e50346285a10fc2e5142d07560028ac905b22932083c7f10e0a2cfc77884671fb503861b580d681870bd413740ad863a0c941a7810680d30c1c5678307000a2b2416c80690b4e038456085cf043e2ac2034c329060e001456482d9045608dc5328361047a25644ab89630406027c63d8b23103e34d4144863d1b0a469c1cc824503aa01a406180ac847b001466a8ac8846f0964119c7a5159508ae0028ac905b21e144b187a5103e2b2c6a1825914c9087e3c2820394f625643d28acb12c6207c4ab8b2318f60ca40028ac905b2080c2d38acf04b2303410f8a65158a2b041b0809f043a4d642d791a704560e6210fca7b0f4a2b2c3ff8315043d080e53d87a5159603843d58ac1159a1ffc18a870c81c329ec10180e10f4a2b2c3d580591599080e0028ac905b2137c1018784846302cc5624203800a2b2453d832905b225644ab896318f61e94591881f1a6a0a2456587ab1fe62b3402c8a6506c218f46c291a7073241dc0ea824500d202b6056826d111a2152070c00515920ca41418a6506c20b344cb8ab119aa465c4ac895712c631ec5918c47103e34d4144863d0732062482781ab03aa09141338a330406083c13a40598fe201643f387290e1901660028ac90fe2095c560825922621f8c2438231149a47bc60982771542411c070855b1586320450b82eb0f8a1dac02c86810d7a2c7c7284231a2620d7c0028ac90fe229ec16c832919aa258c40f839904ce051437a821f8f5e2b1a0f1c37b043e0dec2f681e3044b0dec13e8735092a0cac0a78918843f1f9c3f881ec83d70dec2d381e396fa07b20c3c00515921a443418a3310ee2b12022c04512d105e613c87d106f60ba45ef82b51d6e174c0d58ed515d6000456241178152)) (q (ReplayFast.packedGroup 6 0x2e2424e8e6b241217dc2018a1715620f44286818280cf079c378826902ca25141b8836f129a011a02bcd7d1f06347c6d7822703cd014e0148acb0092293411e895917ea31c40028ac9008a2b040348a7b132e014c5618fab0fe2031c55080e9158e2ac47c1806700ae2a3c34783b707a61bfc0e584c080cf0014564804515820124526806914f600a456587f101d22ac47d58aa1018e2b1c0298ac3047a255c623895f16d2256463d8bf518e20b644cb84e909c604fc2d381eb181a29940f28ac480af0014564804515820124526806914f600a456587f101d22ac47d58aa1018e2b1c0298ac3047a255c6238b2312be2da44ac8c7b17ea31c416c899707a2078c532919903ca2b1413786d704c9014e0248a4d00d229ec0148acb018e00a45658049149a08f44b1881f12ae311c4af8b6912b231ec5fa800515920114560806914f60b644cb8ac700a62b1402b8a3312b61a2c9438fab0fe238842e08aa101d20c9c2ad8d7d1562410c19080b901fd015e02b802915960124526823d12b231ec0028ac900d229ec16c805b9c42041c35883271ddd015e01487051595014e014815315950126029804900522b2c02287f11b6e411c02b870c80a7014c0028ac9008a2b040248aa100522b2c4cb8acd159e10a413c834b23660a6437a82bf0d921e142ad895912c2258c6878bf51246207c02d84a300ce4c340d28a171586059c03d8c8116ae3e0c300839b073a16d4110805c80cf2b342518a6500522b2c21486f5159e00145648a3326b22b148fb817701ed016e0028ac9008a2b040248aa100522b2c5678429159a1bd4364855b00a60d2c13c8299057e1e144ac8bf5097a258c40f89611246343c7c38283132e0ba41758a33142e059c03d8c810c021f5c226905105860e6a029c005159201140248aa100522b2c0378053159e10a413c86f50d92156c0968d0f097e167415f82cd05c62fd42338a651466256474b805b1585014e03780530ab600a45658b1900522b2c1a5870d00b31fc46db4053800a2b240248aa100522b2c68782cd00b22992024c029159601246f885970b32014c5678429041a2c5c0774053805209aa024c0291596012436491ef159d01260148acb23de1bd4214402789b6009c1e2864d207100a63da8dc11e9a1ca40338049158a25a40148a4d04f21ed46e08f4d02f2001456480451582014c0998b6306fe2ac440c87850b4e24c44ab8961190237e45918c471246285c2248d1709c617dc20783e314ca127c10e80be80cf00a45268f4d0f6a01141d381351e79014e0298aa1015a3d3202ec0af1a81014e02e8053006d01764b487b51b8223a47a64053897200a45268f4d06ae05e40028ac90f0a012456287b51b823d342f0819f237501263da8dc11e9a01140028ac904661ce4532805315420e9c668895917ea019c02e809b009205a204dc05d000a2b243da8dc1046629940228053154233444ac8bf5074e3d3439c89690e9a00dc024c4bd075218a40248a8f16ae2b0c34c8f0e80bb001456487b51b8208cc53280451582014c5508cd112c2248c4ab8c4712b22fd41d38f4d0e7218a44b48b6306fe20642d385f700ba0f441fd8f53151d019e7a689690052177c52640539e9a18a40148a4d12d204d446b40299e9a01143da8029015a0e9a014c005159205e43c289571646257c5b4895918620cec14187b51b821e847a689690f3e481c371820300a600a45478211043e27ac03385a7229e299404f809b158a49cc085835f091648d40d5864481371a2410e80cf008e24544a785c30e4a2fb2033c203050600145648045158205e43c289591862481c371805300522a3c108833b182e089c63d828912c2248c4ab8c4716461ed46e087a112d21e7c4cb8fbb213e08ec0de8067013608748a78a64843f080c14180051592011456081790f0a256461892070dc6014c0148a8f04220cec63d828912c2248c4ab8c4717ea1ed46e087a112d21e7c5b18ab1043e169c7dd909f0bee138c68b83fb00cd087e3da8dc112d22d8c558837f0266255c591895f16d21e847a6879f02f20014564914f24e62994562821d0d12011c20f8bec842300145648179008a2b043c2896112461ed46e0896908de126c01b85f716c616bc55842038f6a37043948f4c80530cec0bc8005159201145608c170f0a25646189207044e1b8c63d828912c6207c4ab8b2317ea0a0c3da8dc112d2265c029820306be0dec1bf922104d20e6478d8a6513d6057c771802908de03fc06a8fa484070a0c0028ac902f21e144ac8c31240e1b8c02987b51b823d341018ab120062062101cf4d000a2b240228ac102f21e144ac8c31240e0fe419d8c17044e31ec14489611246255c62387b51b8220642d385f709c6114450140538f6a37047a6805312d107c631684d480b7001456487811abe1a0402d8ac483d309dc75c8253084d075617582771d72094c1ec416188ea0582040c0b7040a212c04040b982be04f41cd4059808a1fc405c82590b4e016200dcb570066006c1ca81e88393022c98641a98c5607c20d1c3c501cf039c3e641538c4630340a9826e81e33f040ef40c78e521fc407887e680a7014c109837d19521b740638444813719641fc85a720060a345584067800a2b240228ac105b21e144ac8c7b0dc63164563833b00d229ec5668997158a08cc08591f714ca) (ReplayFast.packedGroup 6 0x105a029cf7b030e0afc62384e7012e21fa012c4df00a23dec0c381c70802009414f8a46804b3dec0c381c7004900e60c382d905ca282c05882bf244e0aec16c818706f20b4a012c2e5141600060c38f7b0d7a3ab400f8401057e000c0008039004a12b478487ff20ae124c248876b1f723a3c30b86f519ed00e615f81871ef6000c200800100a64f7c527818d14960b4c03980df12c2248c3d38a550dea03bc01c872b03e103be24c84a924123f6c69640738276217a029c6bd1d5a007c087818d00e60962000cf7b003e1af429485170a46293c5258a490322296c000805301de157412180de83231f4418b8517149614a402881871ef61af475682bf283e04ec06f87a912ae001462384e7012e18b413e86f5281600dc1bc82b682771af40cc9022803b007409d4187803a369a0c1c01d0555060600e88a882f3007429b416d803a4e92020c01d008105a600e820e82ab00749e64145803a501209fc01d060504d600e8a3c825b00744d0411d803a2bb208dc01d14dd042e00e8534820f007455d40f9803a2882075c01d0d81016602c800281bf1e146af82d914a1031e6f581e6818b357c11640ad99a229a46af8a6a80b31bd459f87f11f1e016437a80c70e5200040978355046a08bc0a28cf91c650156347903280731af47674013803a42c406f8a6e8007000c15681ec8007000c6e08729002500be1668b268027007400180050f462bcc01c8dc101d62e3c0f88da314e21b8c22f835f059a004c46c83271bf229640178ae1072e06a457486831c6e483c4ab8189164632dc056402f800600e437981f08027000c00287a3007237040758a711b462e3c10a862d0f1e01540f886f3003a120c0018dc100724084091811d000a1e8c57982cd06be1b8c57080c500261d6c4558ae90d0638dc4ac895718e22c8c31c82a5031206ac0564013803a11bc00180050f462bcc4d18dc103ee33743088abd15d2357c4a989571646311c91181d880070004914800302060a0410a862d00261b8472e81f10d9e110ca0d838c8027000491480f90007000491488d900060004914802f000248a400183270502335c083835f002500be1a4802e820f2e3c66b84432835004e00092290c5a08540094003800248a414080030882110c36886d50d960c9419192e706be0c9c6fc803706f2004e00e8da70002004c5798a59020e29c2009c01d1b4e1e7c009801514b6041e6688957182e2c8c59d4003800248a40838555042a2ccc00188d8820f00041d1922881f3040c93e40ef8fe2189c6c14045896228940228a731f8e309c05a892b092209f40c0941b0579011657b8a25002a0b340778ae301f2296c084895918f6041c0378089023e0a2c1448b21148206241938bd30f9a37c4022842882131e1400a410785022bdc512810905fd03e60778ae31df6005413c926f01f20d2c0e48585075205b47b092ed031249fa077cefb01de0d2c2ea40ef802a0b3452d878512b231ec083806f210e03ba083c2ff01ff0a0408440ef80de022461b87cd09a2189c603864e810b0004029401d810a0072068c46b08ba1b72056c62d0235027e13e8b4880d30ea423640498cbe2a1200ac01515e901161a68029841a027a002c05308520124526806914f60114561821500522b2c02984290df618940248a4d047a256463d800515920b6436f86db091e485469d864f03120a1c033c3270ea22f02022c005159201245268029159608f44ac8c7b01ee019c547805308522fd40228ac100d229ec37a80ef08923e0c7ed8aa10f9a156c6f8820d015a034402980451582001456485090a463dd46408a1681a3012452680291596001456482d9026a014c21486f501a207bc0aa8ac4815b014c2148049149a01a453d820d00522b2c37a8189031e02b207bc2d922b503be0338a8f008a2b040028ac90092293416c8029047a256463d89611246258c40f8053159a026c3d38c6912ae311c5fa899703ce024c05e80311396223c4798911146603bc0838a1701ee03fc1b884a3072203540c68dbb1561041e0b381db0af200ca07fc045158200145648049149a0b6411e895918f625844918963103e014c566809b132e024c54780f701fe01743cb80d481ff014c5668049149a08f44ab8c4717d2011456085b50fb62c1438e8231156103de0298429159a0124526823d12ae2fa402280f714ca21dc0c68ac51eea1c7a07bc053159a0124526823d12ae2c8c5f4800515920b6402281f9043a08c47ba40ef94661af40248a4d047a258c40f89571646256463d800515920b640228ac1050e32240c48167142e007c077839904ce09b40ff8ee305de2992077c0451582059c50b815f00a610a45668049149a08f44af8b6909460dbc43b8187031a03545628bb71561026e19c826905121f5c84f406780a62b343d3842900522b2c0248a4d047a258c40f8961124625645fa8c71000a2b240228ac105b2265c02b8aa1026a1bd404d83a9076a039c6f880ef0432019a077c05308520014564804515820124526806914f600a45658997047a25646388bf5159a1e9c02b8aa105b204d409386f501360ea40738df1041a1f0c3478d9d13960624056ca33013f09cc11f409b80a601140028029132e2b245608049149a08f44ac8c7117ea257c6638acd0f4e015c550868f12c6207c4b0892305b218ec31b819100ce)))) (q (q (q (ReplayFast.packedGroup 6 0x3f6c02f84d709b6042c7f5828d08c2087c0a1830f0626040c225804f092a05546cb81c104c203ac3b741c185de17ca0aad28b02aa0c2c35281c080bf046c0df83011fb60c9c5908ef1001e01bc0e48feb051a087c081804f006e125424880010f0a255c0cb86810436017a0e4c1c909a60394071806f00021e144ab81970d02017c6c687690eb211b485e821b861607060e0867c8393042c836828d09a506fe080828d09b6134c044810a83431ea400a4197862e0b64866412b8256048426d8feb000905ee1588af082eb1ec42c94149824e094c1769000828b076480c821e826341b4146411b8dca03e677d870c81b707640958121051a136a045c0af01c1003e8f7800e80432b641b38a7c801f003c75c834b004207d4380859703b2079410f8005029e49f46f44027893616ac2ff402184c6003a009c1d9047e135a007c00f00260d643df814880272d14007d1ef001e03e4009808b0a4609ec0e48821004e062406d81fb0262008426c40db8026003c13d88210312022c01381c90a4603e441f84dd03b200861d487a90041004e0df80131be209ec0d0402195c6014c9404013801e06fc9b08145004e03e400987cb0f9a086c75d86e30ebe046c13b829d05320ba40ba817b00420ea433c87a90349008601084db085a3e3484883d10cf2138c6e580da823709ec08d829c828b003c0df802701f207643e587cd09ae136c371875b0e960ea4206827b053a06240cb81750cfa3c8c0a281a4851b00147ee8210837f06fc188425b95b22b8c5128a4102a2278a12ac1510bed08fe0ec825d04b6134a0fac7a903bb1ec4544400f83ba003c6f88703029107768f7800f03f61ea488c41bf81fe1c320d0c19b053905462d485ad157d003e5a291ef26c2003a046c7a720e9003e01380f90f9a1b8c0078ae3153a1a3c2d18d9d075206240d0400f804e1f34590808d02a21b8c07c800f203a0b7c0c4805f028b3674978400f801e009c3e68b21028a3fac0df400f804e1f34007870b079106fe38687a905190696571895315d506860078145203a2c82007c4b1001e136a0a8cf810301046e14c8197027d03e68f7801501f21bd408d81358f5207ea08dc6c9029503e608e82c2804f1c143629039004e189c3e6803b007a0a5473f4013a3de004c09a4023a4fa38ca009c023023650cc07c803b00262c843ec41358046046c1728a0f0f56289208dc0130c06065c0118013047e47bc08382e31e29041e1718a4081f3008c0098277057e3ae417b8299052e023401f81a12865008e0098023023603e4170813519a606949838627011a3d7475c40238026008c083813505c203e4301808b05ee148c11c8eb91be20772083c2bf0026008c0fa8df105ce09dc0a881bf011a00fc09d8106837f0a6426d83bf1d71008e8f7802282a312c416f8107837e0d1a011c2b3020e12c400982bf056a022c07c802305c204d40fa8df102a20d2c79641f586a22daa0a8c01500260ad404681510e2604720a8c013056a022c07c82e1026a09dc15f833d037e17cc15c81f502a209541c542b584ee0afc9898299047237c417f80f905c20bf409a42b3802a1ea426f82bf0566022c07c82e1026a4d8404581d903f6042c0a28feb04ba00149ce87470d910ace0ec81fb09be00540098277057e0a6426b84db1d723fac2348005043e1f1c0a78609092a37a408e4013856e004c15f82b3056a0b0215bc2b7058747bc00a42c1859a47bc53942b780260afc15982b5057e004c159814a856b0b342a342b38696492a158c7ad03b10ab68668014818f267c06340e186d20382155c03f1be2135c09587cc819315e4064890e8553040473b429f829a0092103c6630cc206cc103429b8db2079401f429183ca087a147c7151bd10a36080800485171ea40ec414b8f56012206ec14b0579012e34c86230e6645fc06e8cdb00963a3213ac2eb07fd007600e8e2084e71ac40eac6271d3d05ae2588fbc823705ac0ea40c3830e030c08d425983c6375a112c7f104b2089470b426f82ee0132135c34b24ce313c8e981770539099e0f183bc84cb07b40f4803684bf15bc30f425d843e4df4002425b9fba3c7c9f1821084af047400a42538a46317a121c10d073504763d3811c847f09f41a58908821b05940af810c847b1eb408e423b8f5a2b9211bc3e90a0900d63f88259006a400a11ac08500b217e2119c245250908c638c8bdc8237190c08d82c9026908b631581cd100d044e34781128457199412f8128804f0d4c01342278a721672110c539088900162ab8004843f154400242118aa60012107c58b0009040608080048207040c00242058a920012101c543000907ee2c2800483ef162400241ed8bb600120f5c57f000907a62eb800483cb110400241e3896a00120ecc4b30009072e01c81e4812b025480b41bd80a63cfa013c6c5004d056e165815a83171a0c6ce4007800e072a004c0090315002e0058204835300240fd419fa5da00520ccc2eb03d1064613e892c825b2634096413b8b2e437a087c62f002903be664811c81634f7c00a4073a13a0472029cf61002900e65f1812c804b1554002400185b23dec0c382bf05ca282c0398a4b004a00e40298a47003e00043558d050991014e0398a4b004a014a039c1871ef60b940c68a0a80a73dec0c384df00a200e414f8a5300a6255c3ce8a510e66) (ReplayFast.packedGroup 6 0x5401387a903b201e2013c257001f009c02c800e804f1c347d5800e804709f494782bc801f004c38281b9004e07d401380290026003c08d80010f0a25640118c7b15124d5c69a86b10312408c3864023801e046c011802703f6004c38287cd008a01340f681e9273e1c32026c1d90422087c09080831aa61412022c0010f0a255c623804d0a99009e00987050372013c0148023001e046c00080130f6a022404784b10f0a257c4ab896116d22c8c63489230122269454e8aeb008a1a240b38027013e2bc4312892b14e60874038809906d602746664099808e107c103407180e20264066409f8f5a013a048c7a9009d023e3c28957188e129c3d48a9d23da2afa044c04f023643fa027c02900261c14007811b000207ec0ec87cd03463f6a014c029001e0b4a014c00f14b61ea400781d900f20c5a011c00f02360004009907b031200a402780230eae302469a404f80261c144998fdb01fe1f32014c013001e296c3d480238d321c1483d89330c46032c0fd81d90f9a2eac11c80db02420aac0f787270422112c0be867c8027004c02c870d1f56004e011802900262a24571804f0f620762027c00f0162296c54483290212256463d828900de013c28484d70f6207ea027c00f0162296c5448329023604244ac8c7b051201bc00a80f712c6207c4b0892326ae074c56c8abf0f623fcc19489a509721ed40fd84d70a4628940b390770666032464483630b5e0242009c28b0052052c3d48023009e1424007811b000200a40fd801309ae01bc3d586f5022a291453f87cd15020c9c088404f8f52003c08d80010f0a258c40f89611246255c623895918f600a401184b90f6a07ec386804d05a62f3487c87ab0dea29e453f87cd09ce026c07b8327012e032460b828902b2059c64d806f0412283a026c7ab27c100a6007811b00520764258909101fe013452d8015134a02c45718ad9157e33544ab8963188e207c8f587ad15e2043c37a87cd03e20c9c38a872724fa0ab40c18aeb0266413c122815c809b0a2c014c02302361ed4071801515b200a409d80451fb6013c044855b1be232042d387ad05022bc410680eb009a49f2044c0e3002a00a4011813b1fb6426c3e683a90dc632fc0d2404f80f20392014c00f0236038c0588ae30212258c40f8961124631a44ab8c4712b231ec6388ad9134a005452d802307f22afc02781510f5a2bc4093810f0dea022404f8aeb0b7203dc0478a250a4605246f98fcb1be21f0c0c480291481023e4b0892302ce040c0b1805d0bfd02260878151157e00548f589a507f2269c291814901ee156c65d825502ca11cc02e845308a218da027cabf002a046c56c89a5001e296c25c87b503f6013c0448a2502ce0464539827d011e0d7c8d181011e3504660b380a101ee355406440e58a12003c0fd808901c9038e07187a900f1038e071811c81d7083409d8e3326820882071c7a90046003c0fd80790112038c28480e5a13604c426b40e38236008c0fd808900f2003c00084b90f6a013c3c2895912c2258c63d8c691246207c07280e3130e03ac13e808f06be1e9c963809b19e2040619b80c88113148c12984d71fb60224180408f83f6003c0808fdb069e0efc129808f09b504060fd830102020c7a075c00f023600043c28957188e2c8c5f487a7157229b483a84e3233207e43ed802b08fa039e023872281cb01e4007831680f307ec37a80790f99038e08d90f880f303ac7ed404f83f6003c2d3821102020c041a68fdb077e085a011c02303b2013c14581dc809f046c01184b121221ddc007804f14b6005454e8abf19aa255c0bd8c47042a1bd468b82ce809f0a2c011c00f0236013c01180e514b600540588a8915c62a7419481090d1e25644b090cd18f6248c07b87b115b2269452d84b90f6a07ec07380e3144a169c0b38079019103963d4802301ca39ec38640e783f60bfc0b58feb04b90396011814b001e008c0fd81870e1a0b4c37a87cd1012039a011c04f01ca008c3398af080471eb4011410b849a060a081c55f1b3103b6315892a81cb1ea4011c04f001e046c25c87b503f6038c2d381ed04ca008c0728af114b600544d280b1008a2b8c56c8a9d1a4e32040b3868f12b2258463889230dfe032484f81192199039608d804f001e07ec07181ed04ca008c072811c804707ec10980230dea079480040e5801e046c000804f03f6038c2d384b90f6a0c5c07e87a7133e2a5c56e868f0f3a25644b0896318f6248c40f80f70136032467882ff011201bc1808327032d03262fd906f0191038e0a28211043e14348368feb0301013e02780e303ba1ea4071c04f0e1a07ec027811b001e3e3c37a87cd064e302c09583551d4608bc11c83c909b6134c037810b01c603943168b390ea207fc1989311009229140008d6c809f046c007804f03f637c4076813514b6005456c8a9d157e33544ab8c4723da181c57540ed809e07ec88c8135009f046c007804f0dea1f347ed80eb034203ac000878512ae311c0768ad9153a2afc8f688a115d503b63d480eb83ca001402fc2a9020649f2027c257009e2bc43d6804f15e2003c52d811b00021e144ac8c7115c62a7434786ff157e2b644d289611246255c6238c7b037e0c041938fdb08920a2403784db1fd6087c2d390a1213e413c076404f8f52003c08d80010f0a255c0df8b210602)) (q (ReplayFast.packedGroup 6 0x35fc2d38963103e25846348bf5134a1ed40b3809b003a022c1bc83770ade01ec01b84c3019a05cc04b823681372b8c575868302ce01444ac8c711afe258c40f895f16d225844d28a732652026c04680af03a64d640c281bc80a3258c40f895918e2014204dc167124631a42b7807b0c02056c0b0408d838602f492c408b85061ed4183801d06be02b2028c6e916c100c64ac8c71004e2b8c578804d15b2003c55789a50e1a01444b68053020e2904046801b0106296a00dc95917ea3e0c4b0892312be30e46be811f031e00c405b807d2502305c47988270035020e5578ae30106075c1bc8377153a1ccc351867480a3003c0138aaf009a2b64571895917ea3e0c4b0892312be30e463d89a514e60b3402881e304ce0c5c6be80f7006202dc479882701161a4408f818f00fa4a0460b801b8976006a045c96118d2256463d8bf5134a022400bca9d03b6005c512408992be331c4ac8bf50d1e0edc5ab93c10bde508a028c02714e60b340078aaf009a2b64571895917ea3e0c3868963103e255c6238b2318f6269455f81370b5e01cc0288d7d01ee024c05780d501c23b8c1ce85f1045101ce0138a73059a003c557804d15b22b8c4ac8bf51f06258c40f8961124631a457889a5050609e41a581d700e6014c5208089011615bc0b2916700660da405f408b92b231c4046808b0101023637488cc81030b344b1881f12ae2c8c4ac8bf518e20a9c07f80a7010102260608b01027e2272039ca9d0d46074c0398a25003e0bd4673407392c231a44ab8b2302ce02840c9404382ce0b1c90940278f52009c0218781282a1a0c9784043a5e2003c026808d004e4c2c681896112463f04634895918f62fd4638809b0f6a1e9c4cf8ae50d06029430d807314aa015c07b81e71036010c0ed818d143d01ce026895918e2003c04680272616026c3868d030f4e2b94341861b014a078c4cf896112463f043d58963103e257c5b487b50506022400e837704ca02d40398cf1015b018c0e1839a814b01344ab8be9011a009c007930b1a061e9c572871f0d06267c4b089231f82311c4ac8c7b17ea31c43da8ab9238e0c847c180ad14aa03dc0f38ec1014a03c2056c00f009a0234013809b12b2255c5f489611246340c985870d0f4e2b9438f8c47238e2ae45fa8f83012e1a0c7e0827d0f56258c40f895f16d202b43ed866306be06ac13582eb057502b61418ae50f6a1f5405682bf05c601cc5a192f303ee0662056c321133e018c76081c30171026e98580ad12b2255c4b0896317ea2fa45918923103e1c3407e87a71f82267c56e80ef20ea29b45728f830fb6018c0fc871d26b202f40884027a5e2040c075808d009a009c04d87850f020afc000868104ee08b204dc08d01d6040c01387ab0136078c3d380ed1505026e046804d12c2248c7e08957188e256463d8bf518e21ed461587a715721c348e384e3012e3e0c1e8809b14aa015c07b8a9703ce1a8c4e58a3b038e224c309409b92b22fd404687a71f06255c623804d001e471c04b870d04fa25844918fc112c6207c63887b523ca020c1a58a3b06be0ddc1bc869105c6031c01b8d1f0c722a5c0c48e4d055e0a5a013c02703c6026c3ce8cd11b7a005c52f409b804e1ed44ac895712c231c45fa8c7b17d22c8c4918fc10f4e267c077907514da1f6c133871514aa3e0c07b915700ae079c0d58a97139645ec51d40278cb2009c3c287a701dd009e4ab8be91646311c3d38ab901de41d453684e30fb611f4013408384fa0d2c041408d8f524bc4007804d01d6042c046800126161e144b1881f12c2248c4ac85b10f6a1f4c3d3899f14aa2b94341809a811b4bc407585b50b6e042c007804d0b4e04040f1930b0f6a1f4c04687d705061e9c4cf8ae50d06357c716895912be25844b183d118e22da4634881f0a0a02d43d5809700e6287c678861b019a018c1cd807b0385023604692f1018a25644ab896317ea2c8c40f87a7133e03bc5368ae500c62db410e8f83022f011c088c10d111e026205ac665016a06ac210850482174bc408081e301d6169c026800f0f6a099c00081030f0a25644ab896118e22fd45918c690f56042c04f87a714aa41d453682a700ae025c54b801702f1042e076810b031a40440e8410b82f2025c6a340cb9afe032a081c00f2615040607585b1119503fe3748f5f0c7103ae02690f881cb07dc14840b1939606d204dce2d18f62fd463885b50c36015c04d8e53015e079c46983ab1c6902a637d86db0db205dc98e8d3a813f04b44c5408f9b3e083c0fb8eb91d41013605480f9009a027c571810f26c2296c058800f155e269437a86c30ffe1ed43c3895917ea31ec77d8a891fde03dc072808f03cd039663d8c710c7218dc11181e10ab63ed2071c13d02e20944085409f8dea1ffc04f40db801e50aa065c6ff012503262b4936c8153013400a409f8f8e07ac9b086f50ffe3bec3128bc10152302c04f40a98ffe3e3c0f98760813f219c11086de809b3bec026409d9512092c81181fd14b502661ce8dbf0735024623984751f6500f658b8029007a40e2047c455235d0226007835f20ea007613c801c8107499c135817712fd01e642780d506d202aa027c34b036101363d58592808b16fc05490ca80532c5c14d4027822e3bcc073401d825209aa009c1a7039d003e009800f003a003c00a814b001e) (ReplayFast.packedGroup 6 0x1eac52e8a7f131e2a041668cd126b21a0c4ac895712c2258c0178c7117d2248c40f81b30c36018c00e87db1f821c74086808c803b16d42db811680371bd402f834b0d92240410781f728ad004600386f50e4e18a45a886db03ca40e4107820b0051001e0038256801715ac0924007800e002c3d48af080171eb4003c70d0036001c011801b009a002c569800f15522bc44cf80070e0a2ae400885b115ca00740008a550f0a3ecc652895912ae25844b183e307b631ec5f48c471246207c54b871f0096010c0188a3a803b1b242ad81f7190209d450f401b8e1a002c0268af115a641d453680ef19a2255c5f48b23188e004c55c800700362b9400e93591475006e1408258802716c402287db1f662c14779802b01cd0046382801b20f5002e003801100461c343d3800b0022009c5758abf009a2b644d280070e0a004c0008a5b0f0a25644af895712c2258c5fa8c7b16d2311c491881f1afa0c8401b8d17153a010c520868b250e012c06b895b028e02bc2298e4e809720dc85180b880871abc38281d4806f1e144ab8c470642256463d8bf51afa257c5b489a50b660074520868b250e00c64ad813880271c1439886c9020e29042ad820f03ee1a2c4168013007d009e003870520f6006c386402383c639f200dc6230d3207340d681771b2a19e40258e5f004500460058007009a1e9c56c8a7319a225645fa801b0022296c6be8aeb14e633444ab8b23059a08744af8b6912b231ec4d2801d14821a2c9ac895b1ba20dac38c8138803b1c14139401194e633444ac8bf5000e1c1400883a91925006e5398cd112b231ec5fa80070e0a41ec4ca81890752004452d8065064e35ec3e64011897a004438640178f0a33446de80c314d6387c52f400b801e4d32003c257004e2b8c003819f19a2357c0054007804e2bc43d68006801729cc4b68aea800f2584491895918e2003c0138aaf009a2b645718af1134a00747e080310002296c0058aeb0d0635fc37f80bd015e223c00b801b148200645128007031a29ca003ca4112c6207c4af8b69265209b46a580d70e3208c47168a9d07a20f7c35e8517003e001c0a0842e80332584634895918f62fd403e811303b5005e557895918e226944b089231f821a0c065884f1afe1bfc4ab8c4712be2da463d8bf5157e432c68b8321153a01742ff815f02ce043400d81cb144a1c6c5208a730156007c5d786bd05de476429e400b804e00c452d804d0002003c5578ad912c2248c00e8fc118d2256463d8bf515c6269400581e300321a3c348801680332abc571895917ea3e0c4d28c7b01ee02bc41280bd111e258c40f895f198e006c520896d14e600dc512801901662a740b98b571b5e044c20482850bea322201bc96118d2256463d816700e237640ca93c08017009c0188a5b009a00040078aaf15b22584491801d1f8231a44ab8c4712b231ec5fa8ae315e2269455f8f830f5e432c7d98a8900161a04029868f0d2225b454e81db14e604dc053895918f603dc0498885015e0f444ab87af0cb201340008963103e311c591894117ea01d411483a507ba156c14080d700f23b8c7799235073206ac1008327082219f4363826f0dc605a43ac87ce80172abc571895917ea3e0c4b089231f82269463d8abf01ee3ecc8658957188e006c520896d14e604dc6e28abf014e26944ac8c7b01ee02bc0498963103e255c6238b2317ea2abc03a800b07ba0c6c94080d700f20a141229234806300744af8b6912b22fd4638800f004e2abc0268ad915c62bc44d280610e1a1ebc7c181d700da2bac3418043157e00c40b38a25006e01445208a7308f24a1c6e887190219010e5718aeb0d0625645fa8f83050625844918fc112c6207c4ab8c4712be2da463889a50f6a0c840218a25006e290423c92870126070c05c80d48087255c6238aeb06422b8c4ac8bf51f0625844918fc112c6207c4d28dc501c6010a036c00f004e2abc0268ad915c625645fa8af1003a01847c1870d050625844918fc112ae311c4af8c39134a099c55f90cb1f66020c53989a7014e04dc6e2803700e6014c52083dd1b76067404082a3072501864ab8c4712be2da44ac800f155e2b8c15f810705ca0b345128a7312da0664575868300a22afc19a84e3075205cc1e886bd003e1972028c1e3016a08ac1324031860e25646388aaf15c61a0c6bf828312c2248c7e08963103e257c5b489a50f6a17fc028808b011a01740308a72803b258c40f896118d2257c5b4895918f62fd4638800f004e2abc0268ad915c62bc44d2803115d61a0c6bf870d0f5e007400083171afa1bfc06580bd015e006c4478825148202240ed8a2500da2afc0c68a73265209b46a580d50e3211ec06c406d92b231c43418bf51afa032c43186ff1afe02dc4af8b6912c616cc03d80fb0e36093c49b84e100da03ca00ec04d15b2003c00e810705ca00dc512401d955e2b8c0eb87af12b231c457586831afe169c4af8b69134a00745128037148211e4943807b157e078c05a8a73037a4d640e28ddd02ad01ee4b0892312ae311c2d9832101a6035c08688f3028e00ca00ec28312b231c45578ae315d61a0c6bf8963103e257c5b48bf5134a1ed40b3825f003a01440e180af157e08cc07a9212806f09e41a582f5261a2d0c14b808703ee091a00ec3070506078c26f895918e22abc5718aeb0d06))) (q (q (ReplayFast.packedGroup 6 0x255c6238be912b231ec5fa86f5151229f452293e114f201040258a810e3e002a009c1e317ad002e53b8d7d1502263c53c938900160c8435780d7204602bc0c48db2801b00340b6800f000e00140068011009a004c19886b1204600543d58a73013a2dc400b401582ee0a4a009c04d0002153c00386c3001e2a2452e898f14ee29f45228cd112b2255c4b0896317ea31ec5f48b23188e248c40f91a71fda455c1538013035600545409359043a28ac00c86b10fb641f438e83f9001604e402e8796803333444b1881f0061005639382408023189437a81bb04961abc79d81e5263a40e445e8010800b001400a814b001b001c37a8019000e017c0154005800e009c361804d001e1ed400e89a5155e2b645718a89021e1e044ac8c7117ea31ec002800114b603dc7f68329051201dc0ef8f8303cd0016026801d15b2003c557800715c6043c3c089611246257c5b4800d004e2a240148aeb0042006c1af836506c600947e080050ab6011401b85f708ee1982002c6f52072008c0f2802d0e2a1cb493e818304ca053c0d58004805b1bd402b4025804e2a241b1836515c6043c3c089611246257c5b4895918e22bac36187b50b4e008c2ad820f03ee00fc10c80250cc211ec0c280d5006e22fc477802d02ca1bc468f8032804b11fc1ad40238dea00ec01287150356060a010c01d15c6001c006810f0f02041c1728061144a169c0218198803709dc0478aaf15c6043c3c08963103e2584491895917ea31c457580271512008c031801b0042156c3e18ddb144a0bac5b2829880432b8c4d286f50d861ed481c844903ca079c71a83a9289e05ca00dcae3021e1e044b1881f15d6018c0138a8900460a0c4af8b6912b22fd44d286f50d861ed42d38021030619840d5847b004a00bc01b81af003500be2d98047157d009637a9039004a00ec0f2829f24f900862d38277011e043c3c08963103e2bac36187150076156c10781f70f8600fc0108249073a059c51282eb03360a5a010c47f0f02257c5b489a500721c942d9894b157e02bc0288d9914490076003800d004e0a84361804d001e1ed4017836700424dc41b7898f14ee00f40008a450f0a01044ac8a8118e22fd463d86831afa1f5430d80f7003900f6013836714ee1bd401e8a810d06357c4ac895f12ae2da46238053057e0b8c1728a2b141e066402881f703ca4f849c48335095201a2029c367004e00f45408d5f12be2da4341837106de0d7c37a80530faa2ebc33081ab008a40e401281e500ae1cb493e8265029e00169c1800480af40e40f28de8808b357c4b089231f82156ca348036804b09dc37a90390076079493e80dd004900de10781f7206200e2017c007004e1bd4361804d005e03ac022805700021eac06f8963103e256463d8c710f6a29fc522898f0d06018c134861b006d015e022802f01d6001c006804d00ae0b8c17287ab004e1bd453f8a2b141e357c0cc895703ca010c5f485a7051e1f6a02bc0270f6a1e143d58056807303543c2895918e200e4341861b0125015e4b1881f12c2248c4ab8be912b231c41418a7f131e1a0c031861b00a61c7c3ed8fc10e3a070c1214053a7c2011e0f18f3c808b001c0068027009a011400093a90083009c393802904fe2d240f193e100820f446cb4045800e0034013803d2751010e0f281f70dea00ec012927d029a103a01ec6f50e4e18a40b786d9040a080c01dd039007603943bb803c805f001c01380da80531bd4393862910ee1b6419881e502de080c81c40278dea017c015801983ca19b2008c20f007d003600386c3009a003c3da800d134a2abc56c8ae314e6043c1668cd112b2255c4b18c7117ea31ec591881f00222bac00c854f1512018c44d802300360ca430d809502fe079c4a9401b9f06006a011c165065a0e6a00dc1a903ce062a00cccd112b231ec5fa8c71059a043c4d286c30f6a0c1c00d8a5b1afa394c3d9861b01790046003804d10de00440139356801b001c361804d001e1ed401180290032153ca1580010f0a258c40f8957188e2c8c5f4895917ea31c404f90f90f56297453f8a451502004c1538b550d06018c7c18d7d043a00c40f3800d0fb638d40ef84bb0e3a028c08240198052003c026802300021e144b0892312b231ec5fa8c71013e001c36187b501fa00643ea87d7178e0dbc1b683cf14c229a46be8e53001600765d780af03ce21cc0584019809a03f400386f500be00a401180010f0a258c40f895918f62fd4638809f0d861ed400e8019005e29a452186831f06018c6be803783ce38d411190a302fd00be00386f50f0a258c40f8957188e2c8c5f486c300262d54153821d005e00c62da85b7019e011c42a888f0132059c2f890991a1d00663c28963103e255c6238b2317d2256463d8bf5013e2b6c5358a531f06004c15282a71afa469c05781e7156e214443989cb03c6006401881f9036d00c62d385b7042242642ad8d0e803b013407e80070dea017c014800f004600043c28963103e255c5918be9013e2a945308aa716aa018c10e801d005f1f6c38a81f0803b258c40f801d089200ae7ed88d88053003c026802300021e144ab8c4716462fa44ac8bf518e2001c3da80272856153c04f86c321f21eac52e8a7f148a004c02b8a79022a29d2013c0070dea2282011c0070036153c007804d002250ac14187b521f2) (ReplayFast.packedGroup 4 0x40068005000e1bd400787b50f0a25645fa800b155e2b642ae84bd0752004c312864f1a761abc358817726ae1d0c05488670ea201ac0c8401380021e144ac8bf5155e2b6452d855d097a43d406489a518f61b0c571810f0aca07846ce80f703cd004600281a1001a0014003804d001e002c5578ad90aba004408382e511c621dc5128ae315d601546af8a9d003e1af40c68271157d0046002800f00162abc0268ad90aba001c37a878512b22fd425e83a91926001400581dd001e01340058005155e2b643c2895917ea2b8c7c18963103e43d4037855d134a003413b800706960a6417582e904b62894027816704be022c575400d800a06840068187000e00443128005009a003c0058aaf15b229cc52d87850aba25645fa8c7b097a0ea469d8f0f03121abc032806701510036006800480230014003804d001e1ed4008800d8f620032008c1a1030e1b0c3d489a5155e2b645718a5b021243d42ae810f12b201fc03b80951ca2065419b83b903ce3672006c005034200143ab8005000e1bd4026800f06961b2413c855b00162abc53982cd1a1e01bc8d981770646156409180d1044d002e3d48005800e01340078005004e0044006833100160122006c6f504e5002e0078007000a00340138011009a000413f80130f0a258c40f89611246)) (q (ReplayFast.packedGroup 3 0x302c4ac8957001a2fd463d8c47001635f4802823b0f5a0a1c02d8ab9147647ac1f08008802b0014042800100b21fc43d68ad3071e05d2009c00102a60012000c005010a0004008c059047900060088001000a016401a82250e1900060028059000e00440028235010a003c00a80010f0a255c591895917ea002c61590ff0f5a004c5368add1572087405d4015801a1c32009d0ff0f5a15744cf8add157201546878e4f200a1e142d4807f07720ec40ca89611f66305c4918337196a02dc04883e68023001402c80f8801b1fc4074400b8f5a2aa2003c00500b200143f8870d208e0d2c13c8304800b00140d08011009a) (ReplayFast.packedGroup 1 0xc0028085002200040028e210b8204bc2ad83270e0a01640098007046a0b64042800f002a17b411387850892)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h61 h64 h81 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3307 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1025 u5 5) u17 17),Z4011,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1812,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z442,Z3514,Z442,Z442⟩,⟨(R u121 (R u81 Z1260 81) 121),Z4084,(R u121 (R u81 Z1260 81) 121),(R u121 (R u81 Z1260 81) 121)⟩,Z1979,Z2647⟩,⟨⟨Z616,Z3716,Z616,Z616⟩,(R Z1424 u96 96),(R Z2220 u123 123),Z2787⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z3895,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1578,Z2359,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3341,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u6 Z1071 6),Z4029,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1839,Z2487⟩,⟨⟨Z484,Z3575,Z484,Z484⟩,⟨Z1322,Z4114,Z1322,Z1322⟩,(R Z2035 u56 56),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z667 70),Z3761,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),Z2263,(R Z2828 u56 56)⟩,⟨⟨Z882,Z3933,Z882,Z882⟩,(R u1 Z1644 1),Z2379,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3388,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1110,Z4047,Z1110,Z1110⟩,Z1886,Z2568⟩,⟨⟨Z527,Z3623,Z527,Z527⟩,⟨(R u32 Z1376 32),Z4132,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2697⟩,⟨⟨(R u7 Z706 7),Z3803,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,Z2306,Z2847⟩,⟨⟨(R u81 Z928 81),Z3969,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1731,Z2406,Z3199⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3439,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1155 71),Z4066,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1944 70),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z567,Z3656,Z567,Z567⟩,⟨(R u32 Z1392 32),Z4151,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2188,(R Z2752 u125 125)⟩,⟨⟨(R u32 Z751 32),Z3863,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1535 32),Z2332,(R u120 Z2900 120)⟩,⟨⟨Z972,Z3993,Z972,Z972⟩,Z1760,Z2425,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3319,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u81 Z1035 81),Z4015,(R u81 Z1035 81),(R u81 Z1035 81)⟩,(R Z1825 u44 44),Z2467⟩,⟨⟨Z460,Z3545,Z460,Z460⟩,⟨(R (R Z1292 u25 25) u58 58),Z4089,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u71 Z1994 71),Z2655⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3722,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R Z1449 u25 25),Z2251,(R u120 Z2792 120)⟩,⟨⟨Z845,Z3905,Z845,Z845⟩,(R Z1583 u96 96),Z2363,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3357,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1077 6),Z4033,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1846,(R u121 Z2525 121)⟩,⟨⟨Z493,Z3591,Z493,Z493⟩,⟨(R (R Z1346 u25 25) u59 59),Z4118,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u120 Z2049 120),Z2682⟩,⟨⟨(R u70 Z674 70),Z3776,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1482 32),Z2267,(R u120 Z2834 120)⟩,⟨⟨(R Z897 u66 66),Z3943,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1693,Z2383,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3413,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1120 7),Z4052,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1905,Z2579⟩,⟨⟨Z548,Z3633,Z548,Z548⟩,⟨(R u32 Z1380 32),Z4137,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2152,Z2727⟩,⟨⟨(R u71 Z721 71),Z3818,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2313,(R u120 Z2886 120)⟩,⟨⟨(R u81 Z935 81),Z3979,(R u81 Z935 81),(R u81 Z935 81)⟩,(R (R Z1742 u66 66) u97 97),Z2411,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3456,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u32 Z1168 32),Z4070,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1950 70),(R Z2619 u59 59)⟩,⟨⟨Z574,Z3663,Z574,Z574⟩,⟨Z1403,Z4156,Z1403,Z1403⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2760⟩,⟨⟨Z766,Z3871,Z766,Z766⟩,(R u32 Z1539 32),Z2336,(R u120 Z2905 120)⟩,⟨⟨Z977,Z3997,Z977,Z977⟩,Z1777,Z2433,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3324,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u81 Z1043 81),Z4020,(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1830,Z2477⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3563,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨Z1301,Z4105,Z1301,Z1301⟩,(R u71 Z2002 71),Z2662⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1459,Z2255,Z2797⟩,⟨⟨Z863,Z3915,Z863,Z863⟩,(R u32 Z1590 32),Z2368,Z3098⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3375,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1093 70),Z4038,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1850,Z2554⟩,⟨⟨Z506,Z3613,Z506,Z506⟩,⟨Z1354,Z4123,Z1354,Z1354⟩,(R u121 Z2093 121),(R u120 Z2686 120)⟩,⟨⟨Z682,Z3783,Z682,Z682⟩,Z1486,Z2271,(R u120 Z2838 120)⟩,⟨⟨Z907,Z3951,Z907,Z907⟩,Z1701,Z2388,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),Z4056,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1921 6),(R Z2589 u122 122)⟩,⟨⟨(R Z552 u44 44),Z3641,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1384,Z4141,Z1384,Z1384⟩,Z2161,Z2738⟩,⟨⟨(R u71 Z729 71),Z3825,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,(R Z2323 u125 125),(R u120 Z2890 120)⟩,⟨⟨(R Z949 u67 67),Z3983,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1746,Z2415,Z3211⟩⟩,⟨⟨⟨Z424,Z3498,Z424,Z424⟩,⟨(R u120 Z1196 120),Z4075,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1962 7),Z2627⟩,⟨⟨Z578,Z3690,Z578,Z578⟩,⟨Z1410,Z4161,Z1410,Z1410⟩,Z2198,(R Z2777 u56 56)⟩,⟨⟨(R Z790 u96 96),Z3876,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1544 32),Z2343,(R u120 Z2909 120)⟩,⟨⟨Z992,Z4001,Z992,Z992⟩,(R (R Z1794 u67 67) u97 97),Z2439,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨Z162,Z3333,Z162,Z162⟩,⟨Z1057,Z4024,Z1057,Z1057⟩,Z1835,Z2483⟩,⟨⟨Z477,Z3569,Z477,Z477⟩,⟨(R Z1318 u122 122),Z4110,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2011,(R u120 Z2674 120)⟩,⟨⟨(R u6 Z653 6),Z3757,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1466,Z2259,Z2818⟩,⟨⟨(R u81 Z875 81),Z3923,(R u81 Z875 81),(R u81 Z875 81)⟩,(R (R u32 Z1609 32) u64 64),Z2374,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1100 70),Z4042,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1874 u5 5),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3617,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨(R Z1372 u123 123),Z4127,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2117,(R u120 Z2690 120)⟩,⟨⟨(R u7 Z695 7),Z3789,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1493 32),Z2276,Z2843⟩,⟨⟨Z923,Z3961,Z923,Z923⟩,Z1710,Z2393,(R u61 Z3168 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3433,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1148 71),Z4061,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),Z2594⟩,⟨⟨Z557,Z3651,Z557,Z557⟩,⟨(R u32 Z1388 32),Z4146,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R Z2167 u122 122),(R Z2747 u125 125)⟩,⟨⟨Z739,Z3859,Z739,Z739⟩,(R Z1530 u96 96),(R Z2328 u125 125),(R u120 Z2894 120)⟩,⟨⟨Z955,Z3987,Z955,Z955⟩,Z1752,Z2420,Z3231⟩⟩,⟨⟨⟨Z433,Z3508,Z433,Z433⟩,⟨(R u121 Z1249 121),Z4080,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1971 7),(R Z2642 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3710,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1417,Z2209,(R u120 Z2783 120)⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3880,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1572,Z2354,(R u121 Z2943 121)⟩,⟨⟨Z1000,Z4005,Z1000,Z1000⟩,Z1799,(R Z2457 u44 44),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z3313 u96 96),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u81 Z1031 81),Z4012,(R u81 Z1031 81),(R u81 Z1031 81)⟩,(R Z1820 u44 44),Z2462⟩,⟨⟨Z443,Z3515,Z443,Z443⟩,⟨Z1269,Z4085,Z1269,Z1269⟩,(R u71 Z1988 71),Z2649⟩,⟨⟨Z622,Z3718,Z622,Z622⟩,(R Z1426 u96 96),(R Z2221 u123 123),Z2788⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z3899,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1579,Z2360,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3351,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u6 Z1073 6),Z4030,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1841,(R u121 Z2516 121)⟩,⟨⟨Z486,Z3577,Z486,Z486⟩,⟨Z1339,Z4115,Z1339,Z1339⟩,(R u120 Z2040 120),(R u120 Z2679 120)⟩,⟨⟨(R u70 Z668 70),Z3762,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),Z2264,(R Z2829 u56 56)⟩,⟨⟨Z884,Z3935,Z884,Z884⟩,(R u1 Z1647 1),Z2380,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3390,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1113 7),Z4048,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1892,Z2570⟩,⟨⟨Z528,Z3627,Z528,Z528⟩,⟨Z1377,Z4133,Z1377,Z1377⟩,(R (R Z2143 u44 44) u58 58),Z2700⟩,⟨⟨(R u71 Z714 71),Z3811,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,Z2307,Z2849⟩,⟨⟨Z929,Z3973,Z929,Z929⟩,Z1733,Z2408,Z3200⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3441,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1156 71),Z4067,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1946 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z568,Z3658,Z568,Z568⟩,⟨(R u32 Z1393 32),Z4152,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2753⟩,⟨⟨Z752,Z3864,Z752,Z752⟩,(R u32 Z1536 32),Z2333,(R u120 Z2902 120)⟩,⟨⟨Z973,Z3994,Z973,Z973⟩,Z1763,Z2427,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3320,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u81 Z1037 81),Z4016,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1826,Z2468⟩,⟨⟨Z463,Z3546,Z463,Z463⟩,⟨(R (R Z1293 u25 25) u58 58),Z4102,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u71 Z1997 71),Z2656⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3724,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1455,Z2252,(R u120 Z2793 120)⟩,⟨⟨Z856,Z3907,Z856,Z856⟩,(R Z1584 u96 96),Z2365,Z3095⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3359,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1086 70),Z4034,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1847,(R u121 (R u81 Z2529 81) 121)⟩,⟨⟨Z495,Z3602,Z495,Z495⟩,⟨(R Z1347 u59 59),Z4120,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u120 Z2051 120),Z2683⟩,⟨⟨(R u70 Z676 70),Z3778,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1483 32),Z2268,(R u120 Z2835 120)⟩,⟨⟨Z898,Z3945,Z898,Z898⟩,Z1695,Z2384,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3415,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1122 7),Z4053,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1912 6),Z2583⟩,⟨⟨(R Z549 u44 44),Z3635,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u32 Z1381 32),Z4138,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2154,Z2729⟩,⟨⟨(R u71 Z723 71),Z3820,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,Z2315,(R u120 Z2887 120)⟩,⟨⟨(R u81 Z937 81),Z3980,(R u81 Z937 81),(R u81 Z937 81)⟩,(R (R Z1743 u66 66) u97 97),Z2412,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3489,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u32 Z1174 32),Z4071,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1951 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z575,Z3670,Z575,Z575⟩,⟨Z1404,Z4157,Z1404,Z1404⟩,(R (R Z2195 u44 44) u59 59),Z2770⟩,⟨⟨Z772,Z3873,Z772,Z772⟩,(R u32 Z1540 32),Z2340,(R u120 Z2906 120)⟩,⟨⟨Z982,Z3998,Z982,Z982⟩,Z1778,Z2434,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3327,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1045,Z4021,Z1045,Z1045⟩,Z1831,Z2479⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3564,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨Z1307,Z4106,Z1307,Z1307⟩,(R u71 Z2003 71),Z2663⟩,⟨⟨(R u6 Z648 6),Z3752,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1460,Z2256,Z2804⟩,⟨⟨(R Z866 u17 17),Z3917,(R Z866 u17 17),(R Z866 u17 17)⟩,(R u32 Z1595 32),Z2369,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3376,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1095 70),Z4039,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1851,Z2557⟩,⟨⟨Z507,Z3614,Z507,Z507⟩,⟨Z1365,Z4124,Z1365,Z1365⟩,(R u121 Z2096 121),Z2687⟩,⟨⟨Z686,Z3784,Z686,Z686⟩,Z1487,Z2272,(R u120 Z2839 120)⟩,⟨⟨Z916,Z3955,Z916,Z916⟩,Z1704,Z2389,(R u61 Z3129 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),Z4057,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1923 6),(R Z2591 u122 122)⟩,⟨⟨(R Z553 u44 44),Z3644,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1385,Z4142,Z1385,Z1385⟩,(R Z2164 u122 122),Z2739⟩,⟨⟨(R u71 Z730 71),Z3830,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,(R Z2325 u125 125),(R u120 Z2891 120)⟩,⟨⟨Z951,Z3984,Z951,Z951⟩,Z1748,Z2416,(R u61 Z3225 61)⟩⟩,⟨⟨⟨Z425,Z3500,Z425,Z425⟩,⟨(R u120 Z1202 120),Z4076,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1965 7),Z2630⟩,⟨⟨Z579,Z3696,Z579,Z579⟩,⟨Z1411,Z4165,Z1411,Z1411⟩,Z2200,(R u120 Z2780 120)⟩,⟨⟨(R Z791 u96 96),Z3877,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1552,Z2345,(R u120 Z2910 120)⟩,⟨⟨Z995,Z4002,Z995,Z995⟩,(R (R Z1795 u67 67) u97 97),Z2444,Z3293⟩⟩⟩,⟨⟨⟨⟨Z163,Z3335,Z163,Z163⟩,⟨(R u6 Z1060 6),Z4025,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1836,Z2484⟩,⟨⟨Z478,Z3570,Z478,Z478⟩,⟨(R Z1319 u122 122),Z4111,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2016,Z2675⟩,⟨⟨Z656,Z3758,Z656,Z656⟩,Z1468,Z2260,Z2819⟩,⟨⟨(R u81 Z876 81),Z3925,(R u81 Z876 81),(R u81 Z876 81)⟩,(R (R u32 Z1610 32) u64 64),Z2376,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1102 70),Z4043,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1876 u5 5),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3618,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨(R Z1373 u123 123),Z4129,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2135,(R u120 Z2691 120)⟩,⟨⟨(R u7 Z697 7),Z3791,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1494 32),(R Z2298 u41 41),Z2844⟩,⟨⟨(R Z924 u17 17),Z3963,(R Z924 u17 17),(R Z924 u17 17)⟩,Z1715,Z2394,Z3178⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3434,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1150 71),Z4062,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),Z2601⟩,⟨⟨Z559,Z3652,Z559,Z559⟩,⟨Z1389,Z4147,Z1389,Z1389⟩,(R Z2168 u122 122),(R Z2748 u125 125)⟩,⟨⟨(R u32 Z745 32),Z3860,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1531 u96 96),Z2329,(R u120 Z2896 120)⟩,⟨⟨Z957,Z3988,Z957,Z957⟩,Z1754,Z2421,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z434,Z3509,Z434,Z434⟩,⟨(R u121 (R u81 Z1251 81) 121),Z4081,(R u121 (R u81 Z1251 81) 121),(R u121 (R u81 Z1251 81) 121)⟩,(R u7 Z1976 7),(R Z2644 u123 123)⟩,⟨⟨(R Z604 u5 5),Z3712,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1421,Z2214,Z2784⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z3881,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1573,Z2356,(R u121 Z2944 121)⟩,⟨⟨Z1001,Z4006,Z1001,Z1001⟩,Z1800,(R (R Z2458 u44 44) u64 64),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1032,Z4013,Z1032,Z1032⟩,(R Z1823 u44 44),Z2464⟩,⟨⟨Z446,Z3517,Z446,Z446⟩,⟨Z1286,Z4087,Z1286,Z1286⟩,(R u71 Z1991 71),Z2650⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3719,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R Z1427 u96 96),(R Z2222 u123 123),(R u120 Z2790 120)⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z3900,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,(R Z1581 u96 96),Z2361,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3352,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u6 Z1074 6),Z4031,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1842,(R u121 Z2519 121)⟩,⟨⟨Z487,Z3578,Z487,Z487⟩,⟨(R (R Z1344 u25 25) u59 59),Z4116,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u120 Z2043 120),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),Z2265,(R Z2830 u56 56)⟩,⟨⟨Z886,Z3937,Z886,Z886⟩,(R u1 Z1653 1),Z2381,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3410,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1116 7),Z4049,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1900 u69 69) u97 97),Z2573⟩,⟨⟨Z529,Z3629,Z529,Z529⟩,⟨Z1378,Z4134,Z1378,Z1378⟩,Z2147,(R u61 Z2702 61)⟩,⟨⟨(R u71 Z717 71),Z3816,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1506,Z2309,Z2850⟩,⟨⟨Z931,Z3975,Z931,Z931⟩,Z1736,Z2409,Z3204⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3443,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1158,Z4068,Z1158,Z1158⟩,(R u70 Z1947 70),(R Z2617 u49 49)⟩,⟨⟨Z569,Z3660,Z569,Z569⟩,⟨(R u32 Z1394 32),Z4153,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R (R Z2192 u41 41) u44 44),Z2758⟩,⟨⟨(R u32 Z755 32),Z3866,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1537 32),Z2334,(R u120 Z2903 120)⟩,⟨⟨Z975,Z3995,Z975,Z975⟩,Z1768,Z2430,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1039,Z4017,Z1039,Z1039⟩,Z1827,Z2472⟩,⟨⟨Z466,Z3548,Z466,Z466⟩,⟨(R Z1295 u58 58),Z4103,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1999 71),Z2657⟩,⟨⟨Z633,Z3735,Z633,Z633⟩,Z1456,Z2253,(R u120 Z2794 120)⟩,⟨⟨Z858,Z3909,Z858,Z858⟩,(R Z1585 u96 96),Z2366,Z3096⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3372,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1089 70),Z4036,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1848,(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨Z496,Z3609,Z496,Z496⟩,⟨Z1349,Z4121,Z1349,Z1349⟩,(R u120 Z2054 120),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z677 70),Z3780,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1484 32),Z2269,(R u120 Z2836 120)⟩,⟨⟨Z903,Z3947,Z903,Z903⟩,Z1696,Z2385,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3417,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1127 7),Z4054,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1918 6),Z2586⟩,⟨⟨(R Z550 u44 44),Z3637,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u32 Z1382 32),Z4139,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2156,Z2733⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2317,(R u120 Z2888 120)⟩,⟨⟨(R u81 Z939 81),Z3981,(R u81 Z939 81),(R u81 Z939 81)⟩,(R (R Z1744 u66 66) u97 97),Z2413,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3491,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1186 u56 56),Z4072,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1952,Z2623⟩,⟨⟨Z576,Z3683,Z576,Z576⟩,⟨Z1405,Z4159,Z1405,Z1405⟩,(R (R Z2196 u41 41) u59 59),Z2771⟩,⟨⟨(R Z786 u96 96),Z3874,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1541 32),Z2341,(R u120 Z2907 120)⟩,⟨⟨Z988,Z3999,Z988,Z988⟩,Z1780,Z2435,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3328,Z141,Z141⟩,⟨(R u81 Z1048 81),Z4022,(R u81 Z1048 81),(R u81 Z1048 81)⟩,Z1833,Z2480⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3566,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1312,Z4107,Z1312,Z1312⟩,(R u71 Z2004 71),Z2667⟩,⟨⟨(R u6 Z650 6),Z3754,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,Z2257,Z2806⟩,⟨⟨(R u81 Z872 81),Z3919,(R u81 Z872 81),(R u81 Z872 81)⟩,(R u32 Z1601 32),Z2371,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3378,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1097 70),Z4040,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2560⟩,⟨⟨Z510,Z3615,Z510,Z510⟩,⟨(R Z1370 u123 123),Z4125,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u121 Z2102 121),Z2688⟩,⟨⟨(R u7 Z691 7),Z3786,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,Z2274,(R u120 Z2840 120)⟩,⟨⟨(R Z919 u17 17),Z3957,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1705,Z2390,Z3158⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3427,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),(R Z2592 u122 122)⟩,⟨⟨Z554,Z3645,Z554,Z554⟩,⟨(R u32 Z1386 32),Z4144,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2165,Z2742⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1528 u96 96),(R Z2326 u125 125),(R u120 Z2892 120)⟩,⟨⟨Z952,Z3985,Z952,Z952⟩,Z1749,Z2418,(R u61 Z3226 61)⟩⟩,⟨⟨⟨Z428,Z3501,Z428,Z428⟩,⟨(R Z1210 u96 96),Z4078,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1967 7),Z2632⟩,⟨⟨Z580,Z3707,Z580,Z580⟩,⟨Z1415,Z4166,Z1415,Z1415⟩,Z2201,(R u120 Z2781 120)⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3878,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1560,Z2348,(R u120 Z2911 120)⟩,⟨⟨Z998,Z4003,Z998,Z998⟩,(R (R Z1796 u67 67) u97 97),Z2450,(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨Z164,Z3337,Z164,Z164⟩,⟨(R u6 Z1065 6),Z4026,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1837,Z2485⟩,⟨⟨Z480,Z3572,Z480,Z480⟩,⟨(R Z1320 u122 122),Z4112,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2022,Z2676⟩,⟨⟨(R u70 Z661 70),Z3759,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),Z2261,Z2823⟩,⟨⟨(R u81 Z878 81),Z3927,(R u81 Z878 81),(R u81 Z878 81)⟩,(R (R u32 Z1612 32) u64 64),Z2377,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3385,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1103 70),Z4045,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3619,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨(R Z1374 u123 123),Z4130,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2692 120)⟩,⟨⟨(R u7 Z703 7),Z3792,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1496 32),Z2303,Z2845⟩,⟨⟨(R u81 Z925 81),Z3965,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1716,Z2399,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3436,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1152 71),Z4063,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1940 70),Z2604⟩,⟨⟨Z562,Z3653,Z562,Z562⟩,⟨Z1390,Z4148,Z1390,Z1390⟩,(R Z2169 u122 122),(R Z2750 u125 125)⟩,⟨⟨Z746,Z3861,Z746,Z746⟩,(R Z1533 u96 96),Z2330,(R u120 Z2897 120)⟩,⟨⟨Z963,Z3991,Z963,Z963⟩,Z1757,Z2422,Z3245⟩⟩,⟨⟨⟨Z437,Z3510,Z437,Z437⟩,⟨(R u121 Z1255 121),Z4082,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1977 7),(R Z2645 u123 123)⟩,⟨⟨Z609,Z3713,Z609,Z609⟩,(R Z1422 u96 96),(R Z2217 u123 123),Z2785⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3883,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1575,Z2357,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z1002,Z4009,Z1002,Z1002⟩,Z1803,(R Z2459 u64 64),Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3318,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1034,Z4014,Z1034,Z1034⟩,(R Z1824 u44 44),Z2466⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨(R (R Z1291 u25 25) u58 58),Z4088,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u71 Z1993 71),Z2651⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3721,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1428,Z2250,(R u120 Z2791 120)⟩,⟨⟨(R u81 Z840 81),Z3903,(R u81 Z840 81),(R u81 Z840 81)⟩,(R Z1582 u96 96),Z2362,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3353,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1076 6),Z4032,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1843,(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨Z490,Z3579,Z490,Z490⟩,⟨(R (R Z1345 u25 25) u59 59),Z4117,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u120 Z2045 120),Z2681⟩,⟨⟨(R u70 Z673 70),Z3775,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2266,(R u120 Z2833 120)⟩,⟨⟨Z889,Z3940,Z889,Z889⟩,(R (R Z1661 u41 41) u49 49),Z2382,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3412,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1118 7),Z4051,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1901 u69 69) u97 97),Z2577⟩,⟨⟨Z532,Z3632,Z532,Z532⟩,⟨Z1379,Z4135,Z1379,Z1379⟩,Z2150,(R Z2723 u49 49)⟩,⟨⟨(R u71 Z720 71),Z3817,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2311,Z2858⟩,⟨⟨Z933,Z3977,Z933,Z933⟩,(R (R Z1741 u66 66) u97 97),Z2410,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3446,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1163,Z4069,Z1163,Z1163⟩,(R u70 Z1949 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z572,Z3661,Z572,Z572⟩,⟨Z1395,Z4155,Z1395,Z1395⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2759⟩,⟨⟨(R u32 Z758 32),Z3868,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1538 32),Z2335,(R u120 Z2904 120)⟩,⟨⟨Z976,Z3996,Z976,Z976⟩,Z1769,Z2432,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3322,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u81 Z1041 81),Z4018,(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1828,Z2474⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3550,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1296,Z4104,Z1296,Z1296⟩,(R u71 Z2000 71),Z2661⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,Z2254,Z2796⟩,⟨⟨Z860,Z3911,Z860,Z860⟩,(R u32 Z1589 32),Z2367,Z3097⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3373,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1091 70),Z4037,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1849,Z2541⟩,⟨⟨Z500,Z3611,Z500,Z500⟩,⟨Z1353,Z4122,Z1353,Z1353⟩,Z2059,(R u120 Z2685 120)⟩,⟨⟨(R u70 Z679 70),Z3782,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1485 32),Z2270,(R u120 Z2837 120)⟩,⟨⟨Z905,Z3949,Z905,Z905⟩,Z1698,Z2387,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z4055,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1920 6),(R Z2588 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3639,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1383,Z4140,Z1383,Z1383⟩,Z2158,Z2736⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,Z2320,(R u120 Z2889 120)⟩,⟨⟨Z942,Z3982,Z942,Z942⟩,(R Z1745 u66 66),Z2414,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z421,Z3495,Z421,Z421⟩,⟨(R u120 Z1193 120),Z4074,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1958,Z2626⟩,⟨⟨Z577,Z3689,Z577,Z577⟩,⟨Z1409,Z4160,Z1409,Z1409⟩,Z2197,(R Z2776 u56 56)⟩,⟨⟨(R Z789 u96 96),Z3875,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1543 32),Z2342,(R u120 Z2908 120)⟩,⟨⟨Z990,Z4000,Z990,Z990⟩,Z1789,Z2437,Z3291⟩⟩⟩,⟨⟨⟨⟨Z161,Z3331,Z161,Z161⟩,⟨(R Z1054 u69 69),Z4023,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1834,Z2482⟩,⟨⟨Z474,Z3568,Z474,Z474⟩,⟨(R Z1317 u122 122),Z4108,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2005,(R Z2673 u56 56)⟩,⟨⟨(R u6 Z651 6),Z3756,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1465,Z2258,Z2817⟩,⟨⟨(R u81 Z873 81),Z3921,(R u81 Z873 81),(R u81 Z873 81)⟩,(R u32 Z1608 32),Z2372,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3380,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1099 70),Z4041,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1858,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z519,Z3616,Z519,Z519⟩,⟨(R Z1371 u123 123),Z4126,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R (R Z2112 u73 73) u97 97),Z2689⟩,⟨⟨(R u7 Z694 7),Z3787,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1492 32),Z2275,(R u120 Z2841 120)⟩,⟨⟨(R Z921 u17 17),Z3959,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1707,Z2392,(R u61 Z3166 61)⟩⟩,⟨⟨⟨Z315,Z3432,Z315,Z315⟩,⟨(R u71 Z1146 71),Z4060,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1925 6),(R Z2593 u122 122)⟩,⟨⟨Z556,Z3647,Z556,Z556⟩,⟨(R u32 Z1387 32),Z4145,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R Z2166 u122 122),Z2745⟩,⟨⟨Z735,Z3858,Z735,Z735⟩,(R Z1529 u96 96),(R Z2327 u125 125),(R u120 Z2893 120)⟩,⟨⟨Z954,Z3986,Z954,Z954⟩,Z1751,Z2419,(R u61 Z3227 61)⟩⟩,⟨⟨⟨Z431,Z3505,Z431,Z431⟩,⟨(R u121 Z1246 121),Z4079,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1968 7),(R Z2641 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3708,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1416,Z4167,Z1416,Z1416⟩,Z2203,(R u120 Z2782 120)⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3879,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1571,Z2353,(R u121 Z2942 121)⟩,⟨⟨Z999,Z4004,Z999,Z999⟩,(R (R Z1798 u67 67) u97 97),(R (R Z2456 u44 44) u64 64),Z3296⟩⟩⟩,⟨⟨⟨⟨Z187,Z3339,Z187,Z187⟩,⟨(R u6 Z1069 6),Z4027,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1838,Z2486⟩,⟨⟨Z481,Z3574,Z481,Z481⟩,⟨(R Z1321 u122 122),Z4113,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2034 u56 56),Z2677⟩,⟨⟨(R u70 Z664 70),Z3760,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),Z2262,Z2824⟩,⟨⟨(R u81 Z880 81),Z3929,(R u81 Z880 81),(R u81 Z880 81)⟩,(R (R u32 Z1613 32) u64 64),Z2378,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3386,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨Z1105,Z4046,Z1105,Z1105⟩,Z1881,(R Z2567 u58 58)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3620,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨Z1375,Z4131,Z1375,Z1375⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2693⟩,⟨⟨(R u7 Z704 7),Z3799,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1497 32),Z2304,Z2846⟩,⟨⟨(R u81 Z926 81),Z3967,(R u81 Z926 81),(R u81 Z926 81)⟩,Z1730,Z2401,Z3198⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3437,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1153 71),Z4065,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1941 70),Z2613⟩,⟨⟨Z563,Z3654,Z563,Z563⟩,⟨Z1391,Z4150,Z1391,Z1391⟩,Z2170,(R Z2751 u125 125)⟩,⟨⟨(R u32 Z749 32),Z3862,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1534,Z2331,(R u120 Z2899 120)⟩,⟨⟨Z967,Z3992,Z967,Z967⟩,Z1758,Z2424,Z3246⟩⟩,⟨⟨⟨Z440,Z3512,Z440,Z440⟩,⟨(R u121 (R u81 Z1257 81) 121),Z4083,(R u121 (R u81 Z1257 81) 121),(R u121 (R u81 Z1257 81) 121)⟩,(R u7 Z1978 7),(R Z2646 u123 123)⟩,⟨⟨Z610,Z3715,Z610,Z610⟩,(R Z1423 u96 96),(R Z2219 u123 123),Z2786⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z3885,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1576,Z2358,Z3052⟩,⟨⟨Z1003,Z4010,Z1003,Z1003⟩,Z1811,(R (R Z2460 u44 44) u64 64),(R u120 Z3304 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
