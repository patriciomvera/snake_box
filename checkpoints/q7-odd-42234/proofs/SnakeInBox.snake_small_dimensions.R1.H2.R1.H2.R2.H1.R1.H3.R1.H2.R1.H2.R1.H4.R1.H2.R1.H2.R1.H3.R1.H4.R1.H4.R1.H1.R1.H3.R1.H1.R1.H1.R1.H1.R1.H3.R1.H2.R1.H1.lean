import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141303419347177) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 3359079) (lf 6644097059) (lf 6644097059)) (node (lf 1144019321196298414) (lf 125358956118106) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1794139)) (node (node (lf 1695889) (lf 141304359002361) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 14362001413) (lf 58827831861283) (lf 58827831861283)) (lf 118210990497987) (lf 12913153249393756454942)) (node (node (lf 84022336846697872777953286) (lf 3162395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840803) (lf 12215001142) (lf 3959840803) (lf 3959840803)) (lf 6241787981) (lf 55531981545509)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (node (lf 136901614297241) (lf 123157382692916) (lf 136901614297241) (lf 136901614297241)) (lf 6107586579) (lf 61030211084331))) (node (node (node (lf 73733) (lf 206716307046456) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 3342703) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 16107995236) (lf 5033746499) (lf 5033746499)) (lf 14967070875)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 16912449541) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 9371954918371161194702)) (node (node (lf 7896026205551489900678) (lf 3227943) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163456660) (lf 15436226662) (lf 846777897163456660) (lf 846777897163456660)) (lf 1695823) (lf 129757741613220)) (node (node (lf 14832607389) (lf 3162443) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455804051482) (lf 128655075131446) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 120960776315076) (lf 68726792478797))) (node (node (node (lf 1630343) (lf 2072795) (lf 1630343) (lf 1630343)) (node (lf 30239724216359) (lf 3187075) (lf 30239724216359) (lf 30239724216359)) (node (lf 55530505183301) (lf 138555109113976) (lf 55530505183301) (lf 55530505183301)) (lf 68725987057693)) (node (node (lf 15944596496403) (lf 3178761) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228259887) (lf 12483354682) (lf 4228259887) (lf 4228259887)) (lf 128106595147913) (lf 123710025212121)) (node (node (lf 119307817394327) (lf 3211569) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091751) (lf 116558433779736) (lf 105015777091751) (lf 105015777091751)) (lf 13893198023) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 3490133) (lf 12819112095) (lf 12819112095)) (node (lf 4094074909) (lf 17047175226) (lf 4094074909) (lf 4094074909)) (lf 119311441649815) (lf 139104127590605))) (node (node (node (lf 1286277) (lf 1711436585126035516) (lf 1286277) (lf 1286277)) (node (lf 22542605918217) (lf 1089553) (lf 22542605918217) (lf 22542605918217)) (lf 7822338331541218279556) (lf 139103322218701)) (node (node (lf 117110136283283) (lf 3326223) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 15704580202) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 9445746397715736690848)) (node (node (lf 10404368998033204142098) (lf 3506487) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639543) (lf 14362001448) (lf 8120639543) (lf 8120639543)) (lf 132505178579145) (lf 128108608659657)) (node (node (lf 6509830173) (lf 3211615) (lf 6509830173) (lf 6509830173)) (node (lf 1135011022027194524) (lf 126458065109076) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 136903762043033) (lf 132507192058063)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107210014928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 3506535) (lf 11208532131) (lf 11208532131)) (node (lf 4094042145) (lf 136354072559706) (lf 4094042145) (lf 4094042145)) (lf 51133398278219)) (node (node (lf 1433759) (lf 141304358969569) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 15033171973) (lf 129204227498147) (lf 129204227498147)) (lf 127008023060679) (lf 140202833862875)) (node (node (lf 100615582834835) (lf 3522845) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538661834789) (lf 13422960712) (lf 33538661834789) (lf 33538661834789)) (lf 7315628109) (lf 13134568226422340206660)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (node (lf 1116994424628740248) (lf 16107601972) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 51132995624981) (lf 58830516477995))) (node (node (node (lf 1122437) (lf 141303956185305) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 3424627) (lf 99517413499043) (lf 99517413499043)) (node (lf 97322144410151951708749891) (lf 128658296356966) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 53332555817037)) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 1187847) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077023300) (lf 9371954918370892693662)) (node (node (lf 13745439023113) (lf 3457321) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366241058964) (lf 1966225) (lf 103366241058964) (lf 103366241058964)) (lf 7449747535) (lf 13208364209916567371846)) (node (node (lf 2214846487) (lf 3490125) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 17047142454) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960574849172) (lf 13429720636300764741676))) (node (node (node (lf 79791760605864921497911300) (lf 2089147) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 3416479) (lf 56628540203047) (lf 56628540203047)) (lf 97926681079912863791333380) (lf 105181121531399715726917660)) (node (node (lf 29139004497941) (lf 3326217) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 14228185172) (lf 4228243495) (lf 4228243495)) (lf 128106595131529) (lf 141302345490649)) (node (node (lf 119309428072601) (lf 3277107) (lf 119309428072601) (lf 119309428072601)) (node (lf 104465954168998) (lf 125354526933016) (lf 104465954168998) (lf 104465954168998)) (lf 16040714439) (lf 66527500755045)) (node (node (lf 14966579355) (lf 3424599) (lf 14966579355) (lf 14966579355)) (node (lf 68723570810925) (lf 123158724870216) (lf 68723570810925) (lf 68723570810925)) (lf 118761685827734) (lf 9298240007368015970476))) (node (node (node (lf 1679517) (lf 16980353213) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 327685) (lf 26940786647049) (lf 26940786647049)) (lf 1630279) (lf 8265136760400524181660)) (node (node (lf 117110136348821) (lf 3277077) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703017) (lf 16644104312) (lf 3288703017) (lf 3288703017)) (lf 120410282221763) (lf 6778806339)) (node (node (lf 102814874558611) (lf 3440955) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639465) (lf 15435874344) (lf 3825639465) (lf 3825639465)) (lf 8855378520966094717072) (lf 136905372803301)) (node (node (lf 123705863954589) (lf 3440993) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341791) (lf 138552693194836) (lf 4228341791) (lf 4228341791)) (lf 136903762026697) (lf 131407411994799)))) (node (node (node (node (lf 1204359) (lf 9445818464106941382832) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3457387) (lf 1351717) (lf 1351717)) (node (lf 1441185969645944864) (lf 126458870415456) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 50033349713947)) (node (node (lf 1187857) (lf 141304224686305) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 15435874309) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 118209782161559) (lf 3277089) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363464596172608782356) (lf 14362484822) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738507) (lf 13134568226422339960868)) (node (node (lf 10537361557) (lf 3162439) (lf 10537361557) (lf 10537361557)) (node (lf 34638710399027) (lf 102266795671606) (lf 34638710399027) (lf 34638710399027)) (lf 1531274456545771540) (lf 13355938164155175485482))) (node (node (node (lf 1105927) (lf 140754200363224) (lf 1105927) (lf 1105927)) (node (lf 810742502000967812) (lf 3252619) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 111063963566275) (lf 17047535718) (lf 111063963566275) (lf 111063963566275)) (lf 68725718605909)) (node (node (lf 3422773267) (lf 3326211) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 10201653272) (lf 12685025453) (lf 12685025453)) (lf 12101532530700077023240) (lf 53332689952801)) (node (node (lf 10330428900450345598996) (lf 3244331) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 34638307680295) (lf 16912621692) (lf 34638307680295) (lf 34638307680295)) (lf 6375989319) (lf 13208364209916567142438)) (node (node (lf 4228112411) (lf 3244369) (lf 4228112411) (lf 4228112411)) (node (lf 4094124061) (lf 119859250413626) (lf 4094124061) (lf 4094124061)) (lf 1540282755446358086) (lf 139104127639781))) (node (node (node (lf 237585) (lf 1144052859522465978) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 3539325) (lf 100617059360931) (lf 100617059360931)) (lf 125907571876035) (lf 139103322218715)) (node (node (lf 83417800140907063963435012) (lf 3260685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 14630838362) (lf 11879702695) (lf 11879702695)) (lf 8560262138234951729288) (lf 123709890961569)) (node (node (lf 7969822186296669536392) (lf 3424565) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465886920854) (lf 136349643374616) (lf 104465886920854) (lf 104465886920854)) (lf 53331750412365) (lf 66527500754985)) (node (node (lf 8191210140627843104918) (lf 3359067) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665309) (lf 16107765832) (lf 103916399665309) (lf 103916399665309)) (lf 119311441764553) (lf 61030076833839))) (node (node (node (lf 385041) (lf 17249067247) (lf 385041) (lf 385041)) (node (lf 89464347826474012186542088) (lf 12214255621) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630151028807) (lf 1826911)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 131953275027600) (lf 2080903) (lf 131953275027600) (lf 131953275027600)) (lf 1053962173398221003) (lf 6913024035)) (node (node (lf 837756402579759250) (lf 3309887) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279119913) (lf 16912449576) (lf 66524279119913) (lf 66524279119913)) (lf 6107603027) (lf 9150666052579048063176)) (node (node (lf 1008894837821505680) (lf 3309923) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 34638576148511) (lf 125358687682646) (lf 34638576148511) (lf 34638576148511)) (lf 123709622395033) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597587) (lf 679987) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 3211631) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 138553498501216) (lf 4765294659) (lf 4765294659)) (lf 12765561280206010400794)) (node (node (lf 663569) (lf 1157564759124345056) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 1966085) (lf 3020251173) (lf 3020251173)) (lf 8486466157489772093574) (lf 140202699612375)) (node (node (lf 118209782210711) (lf 3178789) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447589) (lf 15033573472) (lf 103916265447589) (lf 103916265447589)) (lf 15906513101) (lf 130307497435301)) (node (node (lf 12684894365) (lf 3424585) (lf 12684894365) (lf 12684894365)) (node (lf 34638576115755) (lf 119858981978166) (lf 34638576115755) (lf 34638576115755)) (lf 121510599237829) (lf 1941613))) (node (node (node (lf 581639) (lf 1153058409375531192) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 3449251) (lf 1368103) (lf 1368103)) (node (lf 46734412128323) (lf 17047568490) (lf 46734412128323) (lf 46734412128323)) (lf 53332555767885)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 12080701492) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 1585320401457348640)) (node (node (lf 88520954929301) (lf 3440943) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579666835947558) (lf 98966247473176) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448523) (lf 128108608413863)) (node (node (lf 6375858207) (lf 3375445) (lf 6375858207) (lf 6375858207)) (node (lf 68723570860085) (lf 128655343566906) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755446259734) (lf 132507057823949))) (node (node (node (lf 9887797121271134814212) (lf 208915598770236) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819750800901554310) (lf 1089543) (lf 819750800901554310) (lf 819750800901554310)) (lf 117111747322053) (lf 121510733455517)) (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 15301927012) (lf 12819226795) (lf 12819226795)) (lf 50032947060803) (lf 9445746397716005191888)) (node (node (lf 50031738724379) (lf 3359031) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813337) (lf 12214255656) (lf 31339772813337) (lf 31339772813337)) (lf 12396644407632502292496) (lf 57731139051561)) (node (node (lf 53328528793625) (lf 3178845) (lf 53328528793625) (lf 53328528793625)) (node (lf 851282596235411612) (lf 117661971955796) (lf 851282596235411612) (lf 851282596235411612)) (lf 136904298930391) (lf 140203907735787))) (node (node (node (lf 647215) (lf 17114718431) (lf 647215) (lf 647215)) (node (lf 58826892337187) (lf 13422362629) (lf 58826892337187) (lf 58826892337187)) (lf 56630687948871) (lf 53332690001999)) (node (node (lf 47830836387863) (lf 3424537) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187603) (lf 1187880) (lf 3557187603) (lf 3557187603)) (lf 5436448843) (lf 1876069)) (node (node (lf 1286173) (lf 3440961) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 109963242962996) (lf 8120639513) (lf 8120639513)) (lf 6107619411) (lf 1117024664621465800)) (node (node (lf 2885984291) (lf 3424613) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866551) (lf 136353804124246) (lf 140200551866551) (lf 140200551866551)) (lf 9150593986187843240088) (lf 132507192107217))))) (node (node (node (node (node (lf 286739) (lf 132507057856721) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 3408231) (lf 3422904355) (lf 3422904355)) (node (lf 1144019321196298398) (lf 126458467762266) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 52233044189267)) (node (node (lf 1302663) (lf 141304359002353) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 14362386518) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007083520195) (lf 12913148743045081579550)) (node (node (lf 84023517438318590189256710) (lf 3244315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 12482723857) (lf 3959840787) (lf 3959840787)) (lf 7315529805) (lf 59930430971973)) (node (node (lf 4093911069) (lf 3391811) (lf 4093911069) (lf 4093911069)) (node (lf 136901614280857) (lf 125356405981236) (lf 136901614280857) (lf 136901614280857)) (lf 102157552558725185994768402) (lf 59930565173323))) (node (node (node (lf 172037) (lf 25233924152) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 3482023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5570617411) (lf 136354743648356) (lf 5570617411) (lf 5570617411)) (lf 999920078253801626)) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 16912523388) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 8265145767599913156766)) (node (node (lf 7896026205551422750854) (lf 3375401) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103366442524836) (lf 15704342545) (lf 103366442524836) (lf 103366442524836)) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 8117414157133615939732) (lf 3244363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834534455803985946) (lf 16107618358) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 990910679573102740) (lf 68726792478765))) (node (node (node (lf 40134926082057) (lf 2072763) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 3219847) (lf 56628003282983) (lf 56628003282983)) (node (lf 55531042054213) (lf 17047683192) (lf 55531042054213) (lf 55531042054213)) (lf 68725718556749)) (node (node (lf 29138736029715) (lf 3211529) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 13422362631) (lf 7449485359) (lf 7449485359)) (lf 119311039013061) (lf 123710025212113)) (node (node (lf 119307817394325) (lf 3309873) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015777091735) (lf 117657945423896) (lf 105015777091735) (lf 105015777091735)) (lf 14966972619) (lf 127558852591782)) (node (node (lf 14966595743) (lf 3539285) (lf 14966595743) (lf 14966595743)) (node (lf 8389107765) (lf 116561655005256) (lf 8389107765) (lf 8389107765)) (lf 122609976533143) (lf 139104127590573))) (node (node (node (lf 1417349) (lf 17249050861) (lf 1417349) (lf 1417349)) (node (lf 57727112241189) (lf 1187973) (lf 57727112241189) (lf 57727112241189)) (lf 8412634141899923931268) (lf 139103322218653)) (node (node (lf 99516339658901) (lf 3490067) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 1966087) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 9445746396616225063072)) (node (node (lf 87421711769747) (lf 3522871) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772715033) (lf 14630469672) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353741) (lf 136905372803303)) (node (node (lf 6509830169) (lf 3318163) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 128657088397396) (lf 1564735) (lf 1564735)) (lf 123709622493385) (lf 132507192058031)))) (node (node (node (node (lf 1204357) (lf 9445818464107210014896) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 3539303) (lf 11476967587) (lf 11476967587)) (node (lf 11806195463340117327904) (lf 138553095848026) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 51133398278171)) (node (node (lf 1695903) (lf 141304358904033) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 15033475168) (lf 102816082649251) (lf 102816082649251)) (lf 118211393151171) (lf 123710025195679)) (node (node (lf 118207768879251) (lf 3522847) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661834773) (lf 14227767313) (lf 33538661834773) (lf 33538661834773)) (lf 100344827939109294114947140) (lf 13134568226422340206628)) (node (node (lf 6241624093) (lf 3195205) (lf 6241624093) (lf 6241624093)) (node (lf 136351858475160) (lf 136351522422836) (lf 136351858475160) (lf 136351858475160)) (lf 46734814781461) (lf 13355938164705535475786))) (node (node (node (lf 1220741) (lf 141303956185273) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 3473779) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 16108011622) (lf 13356277955) (lf 13356277955)) (lf 68725987057755)) (node (node (lf 5570207763) (lf 3260675) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 1105937) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 9371950412022486253726)) (node (node (lf 18143619768329) (lf 3506473) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163456660) (lf 16643981329) (lf 846777897163456660) (lf 846777897163456660)) (lf 5302214727) (lf 13208364209916567371814)) (node (node (lf 4228128799) (lf 3359055) (lf 4228128799) (lf 4228128799)) (node (lf 1548349) (lf 109963645616186) (lf 1548349) (lf 1548349)) (lf 990910679573102740) (lf 132507057873125))) (node (node (node (lf 684626317392527492) (lf 1925339) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88858040197222780681601030) (lf 3441021) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926681115943859833552900) (lf 105181121517887267174711324)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 14362001415) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769540) (lf 141302345490641)) (node (node (lf 6789122479188201341064) (lf 3309875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465954168982) (lf 126454038577176) (lf 104465954168982) (lf 104465954168982)) (lf 16040845519) (lf 57731273498697)) (node (node (lf 12819095703) (lf 3473751) (lf 12819095703) (lf 12819095703)) (node (lf 68723570810909) (lf 125357748158536) (lf 68723570810909) (lf 68723570810909)) (lf 999917878962077846) (lf 9298226494919463764140))) (node (node (node (lf 1679533) (lf 141304224653533) (lf 1679533) (lf 1679533)) (node (lf 57727649128485) (lf 1089576) (lf 57727649128485) (lf 57727649128485)) (lf 47833655337027) (lf 9298167940976811278492)) (node (node (lf 6641530511650192507012) (lf 3326229) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11215841098488869093392) (lf 16912449543) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410416439491) (lf 6778806307)) (node (node (lf 120407060603027) (lf 3522875) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825639449) (lf 15704342568) (lf 3825639449) (lf 3825639449)) (lf 8855446076609906966672) (lf 132506789388489)) (node (node (lf 123705863954585) (lf 3490145) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228309039) (lf 17047388244) (lf 4228309039) (lf 4228309039)) (lf 119311307448473) (lf 140203773452495)))) (node (node (node (node (lf 1335431) (lf 9445818463007429755056) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 3309933) (lf 29139809902627) (lf 29139809902627)) (node (lf 1441185969377509408) (lf 128657893703776) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 12765570287955625001034)) (node (node (lf 139273) (lf 141303956250849) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 15436128358) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7896134315035445444742) (lf 140202833862863)) (node (node (lf 100615985488019) (lf 3359011) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363446580124630417428) (lf 14630469649) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480331) (lf 130307766132933)) (node (node (lf 12684861595) (lf 3342663) (lf 12684861595) (lf 12684861595)) (node (lf 34638710399003) (lf 109963377180726) (lf 34638710399003) (lf 34638710399003)) (lf 1531270608053633044) (lf 16040960235))) (node (node (node (lf 73735) (lf 140754200363192) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 3375481) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 16108044394) (lf 1613893) (lf 1613893)) (lf 51133398294557)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 327687) (lf 15906250925) (lf 15906250925)) (lf 12101532530700077006856) (lf 53332555735073)) (node (node (lf 10330428896601853558792) (lf 3309867) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 30239992635415) (lf 2080785) (lf 30239992635415) (lf 30239992635415)) (lf 7449731143) (lf 13208364209366475784230)) (node (node (lf 6375596059) (lf 3260753) (lf 6375596059) (lf 6375596059)) (node (lf 8389107771) (lf 123157785346106) (lf 8389107771) (lf 8389107771)) (lf 12617996332616565440534) (lf 130307900350669))) (node (node (node (lf 368657) (lf 2072701) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 3383707) (lf 127005338427555) (lf 127005338427555)) (lf 117111747289283) (lf 123709890977949)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 15033171975) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769480) (lf 141302345474257)) (node (node (lf 7969822190145161576584) (lf 3473717) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 138548666662936) (lf 1515577) (lf 1515577)) (lf 53331750412361) (lf 57731273269289)) (node (node (lf 1318945) (lf 3391835) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 136352864600136) (lf 139100906021045) (lf 139100906021045)) (lf 136903762043093) (lf 1648378493627121710))) (node (node (node (lf 647185) (lf 17249067231) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582280) (lf 12214902838) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630687899719) (lf 53332690034775)) (node (node (lf 30238247673875) (lf 3277079) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691421747) (lf 10200743953) (lf 3691421747) (lf 3691421747)) (lf 1053962173263995074) (lf 7181459523)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279119897) (lf 2080808) (lf 66524279119897) (lf 66524279119897)) (lf 5704933443) (lf 1117024664621465828)) (node (node (lf 1008894837687255184) (lf 3342691) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 11732412989545260630046) (lf 126458199326806) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 136904298930329) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597603) (lf 203416228479026) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 3244399) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033730115) (lf 17047486560) (lf 5033730115) (lf 5033730115)) (lf 12765570287405265141786)) (node (node (lf 1187977) (lf 1157564758855909600) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 1966213) (lf 7315234859) (lf 7315234859)) (lf 8486466157489704943750) (lf 122610245099679)) (node (node (lf 6715326495144419672198) (lf 3227941) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447573) (lf 15301640209) (lf 103916265447573) (lf 103916265447573)) (lf 14832738501) (lf 129757943210180)) (node (node (lf 14832378013) (lf 3457353) (lf 14832378013) (lf 14832378013)) (node (lf 34638576115739) (lf 123157516910646) (lf 34638576115739) (lf 34638576115739)) (lf 121510599237781) (lf 68726792478821))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 25841275035683) (lf 3473785) (lf 25841275035683) (lf 25841275035683)) (node (lf 55530505150531) (lf 16644964472) (lf 55530505150531) (lf 55530505150531)) (lf 68725987057749)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 12214255623) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 110514274869385) (lf 12986944728738600452128)) (node (node (lf 101715094462613) (lf 3506479) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437260579666835947542) (lf 100065759117336) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448519) (lf 131407143297191)) (node (node (lf 86441664369572614550798358) (lf 3391829) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860077) (lf 16107651130) (lf 68723570860077) (lf 68723570860077)) (lf 12617996332616565440534) (lf 132507057823917))) (node (node (node (lf 1286289) (lf 208915598639164) (lf 1286289) (lf 1286289)) (node (lf 1035923583015338118) (lf 1106053) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125907840344261) (lf 123709890928845)) (node (node (lf 117108257235091) (lf 3244303) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 15435874311) (lf 16040452267) (lf 16040452267)) (lf 58829979623499) (lf 8302034753247350751392)) (node (node (lf 50031738740763) (lf 3408183) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136309) (lf 12482723880) (lf 66524279136309) (lf 66524279136309)) (lf 123709085573321) (lf 66527500509225)) (node (node (lf 6509830175) (lf 3277149) (lf 6509830175) (lf 6509830175)) (node (lf 1135011022429913260) (lf 119860995244116) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 123709622509721) (lf 132507192090831))) (node (node (node (lf 9961593105864873607174) (lf 17114718399) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 13422862408) (lf 58827831877675) (lf 58827831877675)) (lf 98530627489893313900199942) (lf 53332690001951)) (node (node (lf 47832447000599) (lf 3473689) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 12080021521) (lf 3959873587) (lf 3959873587)) (lf 5167996997) (lf 57731139264549)) (node (node (lf 1946378261) (lf 3473729) (lf 1946378261) (lf 1946378261)) (node (lf 66524279021593) (lf 116560312827956) (lf 66524279021593) (lf 66524279021593)) (lf 5839151171) (lf 1117024664621449416)) (node (node (lf 3422855203) (lf 3457381) (lf 3422855203) (lf 3422855203)) (node (lf 140200551833775) (lf 138552827412566) (lf 140200551833775) (lf 140200551833775)) (lf 9150562459341049888920) (lf 132507192074449))))) (node (node (node (node (node (lf 548883) (lf 141303419347153) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 3424615) (lf 6644129827) (lf 6644129827)) (node (lf 1144019321196232862) (lf 128657491050586) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 52233044189259)) (node (node (lf 1433735) (lf 141304359002337) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 14630469637) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 84023517546408279781031942) (lf 3277083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 92484965266054652776169490) (lf 12483436602) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241755205) (lf 57731139018789)) (node (node (lf 6241394717) (lf 3457347) (lf 6241394717) (lf 6241394717)) (node (lf 101717040857240) (lf 126455917625396) (lf 101717040857240) (lf 101717040857240)) (lf 1744981) (lf 59930565173291))) (node (node (node (lf 303109) (lf 206716307046456) (lf 303109) (lf 303109)) (node (lf 88255274414894044026257412) (lf 3359091) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6644359235) (lf 138553766936676) (lf 6644359235) (lf 6644359235)) (lf 1810525)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 2080773) (lf 7315365933) (lf 7315365933)) (lf 57729796874309) (lf 9371954918371161194654)) (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (node (lf 103366442524820) (lf 15704662122) (lf 103366442524820) (lf 103366442524820)) (lf 5436465223) (lf 1892455)) (node (node (lf 1302559) (lf 3293515) (lf 1302559) (lf 1302559)) (node (lf 11584825526706189451290) (lf 136351656640566) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 120960776315028) (lf 68726792429645))) (node (node (node (lf 79790579942186610048679940) (lf 2089195) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 3375485) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042086981) (lf 17047715964) (lf 55531042086981) (lf 55531042086981)) (lf 68725718556701)) (node (node (lf 46730922074131) (lf 3227913) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 13422878792) (lf 4228243499) (lf 4228243499)) (lf 128107132035269) (lf 141302345490653)) (node (node (lf 119309428007061) (lf 3162419) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107859607) (lf 119856968712216) (lf 101717107859607) (lf 101717107859607)) (lf 16040714443) (lf 130857387475110)) (node (node (lf 10671579287) (lf 3359063) (lf 10671579287) (lf 10671579287)) (node (lf 8389107757) (lf 117661166649416) (lf 8389107757) (lf 8389107757)) (lf 122060287959238) (lf 9298240007368016167116))) (node (node (node (lf 1679493) (lf 16980484317) (lf 1679493) (lf 1679493)) (node (lf 26940786663433) (lf 10200743941) (lf 26940786663433) (lf 26940786663433)) (lf 8412670172895966150788) (lf 139103053717709)) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 1966215) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 6913040483)) (node (node (lf 102815008792731) (lf 3359035) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136297) (lf 15033172008) (lf 66524279136297) (lf 66524279136297)) (lf 132506252353737) (lf 132506789404873)) (node (node (lf 87046200935750735069642768) (lf 3375457) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228341815) (lf 16107864148) (lf 4228341815) (lf 4228341815)) (lf 136904298930389) (lf 140203907735759)))) (node (node (node (node (lf 1335429) (lf 8892402629997261095088) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3359083) (lf 11476983971) (lf 11476983971)) (node (lf 1441185969646010416) (lf 17047437402) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 51133398212635)) (node (node (lf 1695919) (lf 141304224751857) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 15301640197) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 123710025162959)) (node (node (lf 100615985504407) (lf 3211553) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140480991253) (lf 14228267092) (lf 29140480991253) (lf 29140480991253)) (lf 14027432139) (lf 13134550210374361710628)) (node (node (lf 85837127663781805736280084) (lf 3227973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136351858458776) (lf 138550545711156) (lf 136351858458776) (lf 136351858458776)) (lf 51132995510293) (lf 13355938164705535475754))) (node (node (node (lf 1351813) (lf 141303956054201) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 3506547) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (lf 53332555816989)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 1187975) (lf 12684992683) (lf 12684992683)) (lf 99135754491495030974873608) (lf 1843297)) (node (node (lf 18143619751945) (lf 3522857) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 16644186232) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 108202919607636519910162470)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (node (lf 4094124085) (lf 116560715481146) (lf 4094124085) (lf 4094124085)) (lf 1761367) (lf 132507057873101))) (node (node (node (lf 7379382255801213173892) (lf 1925307) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811084653856798556166) (lf 3473789) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713432342723) (lf 123709890978005)) (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 14362402902) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 123709890961617)) (node (node (lf 7969714099905612644488) (lf 3375413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101167352037526) (lf 128653061865496) (lf 101167352037526) (lf 101167352037526)) (lf 8781650092566125297862) (lf 57731273498665)) (node (node (lf 14966579351) (lf 3490135) (lf 14966579351) (lf 14966579351)) (node (lf 95509714816837451367415836) (lf 126457259802696) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 122060220711062) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 141304224522429) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89462576903014139050622984) (lf 12080021509) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56629748359235) (lf 9298154428528259072156)) (node (node (lf 7822122132367603810436) (lf 3162391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 16912539772) (lf 132503030849709) (lf 132503030849709)) (lf 981897982156300482) (lf 7181492323)) (node (node (lf 102815008776339) (lf 3277117) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 1966120) (lf 8120639541) (lf 8120639541)) (lf 8855446076609772716176) (lf 136904835899593)) (node (node (lf 123705863938201) (lf 3514795) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228309023) (lf 119861129461846) (lf 4228309023) (lf 4228309023)) (lf 136903762026649) (lf 140203773452463)))) (node (node (node (node (lf 1597575) (lf 811091) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 3342701) (lf 55528088969251) (lf 55528088969251)) (node (lf 1441184869865881632) (lf 16107962464) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 12765570287955625000986)) (node (node (lf 270353) (lf 1157564759124410608) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 15704342533) (lf 1417261) (lf 1417261)) (lf 8486430125394151096454) (lf 140202833862815)) (node (node (lf 118208171532435) (lf 3457315) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464594523139899412) (lf 14630920282) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432133) (lf 130307766132901)) (node (node (lf 14832345243) (lf 3375433) (lf 14832345243) (lf 14832345243)) (node (lf 33539064487979) (lf 116560447045686) (lf 33539064487979) (lf 33539064487979)) (lf 12544200348022960848916) (lf 15906726091))) (node (node (node (lf 188423) (lf 140754200232120) (lf 188423) (lf 188423)) (node (lf 1026919682161262724) (lf 3408249) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734143692867) (lf 136355146301546) (lf 46734143692867) (lf 46734143692867)) (lf 68725718605901)) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 1105960) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 1585320401457348688)) (node (node (lf 10330428900450345598984) (lf 3391789) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 34638307581975) (lf 2080913) (lf 34638307581975) (lf 34638307581975)) (lf 7449862223) (lf 131407277777095)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (node (lf 33539064504365) (lf 125356808634426) (lf 33539064504365) (lf 33539064504365)) (lf 1540282755446358038) (lf 130307900350637))) (node (node (node (lf 630801) (lf 68726792364093) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 57349) (lf 127005875298467) (lf 127005875298467)) (lf 125907840311491) (lf 121510733455565)) (node (node (lf 83418980840616371454885892) (lf 3326221) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040468655) (lf 15033491552) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443753096) (lf 141302345474209)) (node (node (lf 7969822190145161560200) (lf 3506485) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825655861) (lf 17046896664) (lf 3825655861) (lf 3825655861)) (lf 53331750395977) (lf 66527500738633)) (node (node (lf 2214846493) (lf 3440987) (lf 2214846493) (lf 2214846493)) (node (lf 139100905971885) (lf 138551887888456) (lf 139100905971885) (lf 139100905971885)) (lf 119311441764505) (lf 1648378493358686254))) (node (node (node (lf 385055) (lf 17249067199) (lf 385055) (lf 385055)) (node (lf 89464347826477860678565896) (lf 12482723845) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630151012419) (lf 53332690034767)) (node (node (lf 47830433718291) (lf 3375385) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959857203) (lf 10201735192) (lf 3959857203) (lf 3959857203)) (lf 1053962173398212802) (lf 7181459491)) (node (node (lf 981886983952629915) (lf 3375425) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825541145) (lf 100067638165556) (lf 3825541145) (lf 3825541145)) (lf 5704933395) (lf 1080992019110461640)) (node (node (lf 1335331) (lf 3375461) (lf 1335331) (lf 1335331)) (node (lf 105015911309487) (lf 128657222615126) (lf 105015911309487) (lf 105015911309487)) (lf 136903761928345) (lf 132507192107241)))) (node (node (node (node (lf 873787397950718084) (lf 2039929) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 3285391) (lf 55528357437477) (lf 55528357437477)) (node (lf 5570601027) (lf 126459138850916) (lf 5570601027) (lf 5570601027)) (lf 14967087323)) (node (node (lf 1319057) (lf 1157563659344281824) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 16643981317) (lf 3288703013) (lf 3288703013)) (lf 1646665) (lf 140202699579599)) (node (node (lf 7895918115861830975622) (lf 3309861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 15302008932) (lf 101716973625493) (lf 101716973625493)) (lf 15906480325) (lf 129757943210148)) (node (node (lf 12684861589) (lf 3490121) (lf 12684861589) (lf 12684861589)) (node (lf 34638576050203) (lf 125356540198966) (lf 34638576050203) (lf 34638576050203)) (lf 119311307415701) (lf 59930565189709))) (node (node (node (lf 1237127) (lf 2089213) (lf 1237127) (lf 1237127)) (node (lf 30239321546787) (lf 3506553) (lf 30239321546787) (lf 30239321546787)) (node (lf 55531042021443) (lf 16913399932) (lf 55531042021443) (lf 55531042021443)) (lf 53332555767837)) (node (node (lf 84672462880915) (lf 3547567) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 12214919222) (lf 1433647) (lf 1433647)) (lf 119311039013063) (lf 1585320401457250336)) (node (node (lf 119307280507029) (lf 3522863) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437233557518980268054) (lf 102264782405656) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966989007) (lf 130857454854342)) (node (node (lf 10805829787) (lf 3424597) (lf 10805829787) (lf 10805829787)) (node (lf 68723570860061) (lf 136351925076026) (lf 68723570860061) (lf 68723570860061)) (lf 122610110881991) (lf 139104396091597))) (node (node (node (lf 1417361) (lf 1711436585126035516) (lf 1417361) (lf 1417361)) (node (lf 1035927981531652230) (lf 139269) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 125908377215173) (lf 139103322218709)) (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 15436144742) (lf 12819226791) (lf 12819226791)) (lf 50033081278531) (lf 9445746397716005191840)) (node (node (lf 50031738707987) (lf 3424567) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825655849) (lf 13422362664) (lf 3825655849) (lf 3825655849)) (lf 132505178595529) (lf 132506789404901)) (node (node (lf 2214830105) (lf 3342685) (lf 2214830105) (lf 2214830105)) (node (lf 1135011022429913244) (lf 123159530176596) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 136903762043081) (lf 132507192090799))) (node (node (node (lf 1302673) (lf 17114587327) (lf 1302673) (lf 1302673)) (node (lf 58827026554915) (lf 14227767301) (lf 58827026554915) (lf 58827026554915)) (lf 98531217785703672605851654) (lf 52232909938767)) (node (node (lf 47832446984211) (lf 3490073) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405347) (lf 12080783412) (lf 3691405347) (lf 3691405347)) (lf 7315497035) (lf 59930162520133)) (node (node (lf 4093878299) (lf 3506497) (lf 4093878299) (lf 4093878299)) (node (lf 101717107974297) (lf 117659824472116) (lf 101717107974297) (lf 101717107974297)) (lf 5839151123) (lf 1925227)) (node (node (lf 6644080675) (lf 3506533) (lf 6644080675) (lf 6644080675)) (node (lf 140200551833759) (lf 17047404630) (lf 140200551833759) (lf 140200551833759)) (lf 9150593986187843141784) (lf 132507192074417))))) (node (node (node (node (node (lf 548899) (lf 141303419347121) (lf 548899) (lf 548899)) (node (lf 87650737709102135901454371) (lf 3457383) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228259873) (lf 16107913306) (lf 4228259873) (lf 4228259873)) (lf 52233044189211)) (node (node (lf 1695879) (lf 141304358969585) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 14630821978) (lf 96218878664867) (lf 96218878664867)) (lf 127007486189767) (lf 123710025195727)) (node (node (lf 87421443301523) (lf 3490077) (lf 87421443301523) (lf 87421443301523)) (node (lf 1482805) (lf 13422362641) (lf 1482805) (lf 1482805)) (lf 7315497029) (lf 59930162274341)) (node (node (lf 4093878293) (lf 3490115) (lf 4093878293) (lf 4093878293)) (node (lf 136351858475188) (lf 128654940913716) (lf 136351858475188) (lf 136351858475188)) (lf 51132995625029) (lf 59930564976683))) (node (node (node (lf 565253) (lf 206716307046456) (lf 565253) (lf 565253)) (node (lf 88255274414894044227608580) (lf 3391859) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6644392003) (lf 17047519332) (lf 6644392003) (lf 6644392003)) (lf 53332555817045)) (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238059478307651620) (lf 2080901) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 44535120437257) (lf 9371954918371161129118)) (node (node (lf 18143619768341) (lf 3424553) (lf 18143619768341) (lf 18143619768341)) (node (lf 101167217803412) (lf 1966097) (lf 101167217803412) (lf 101167217803412)) (lf 6376005711) (lf 61029808136231)) (node (node (lf 2214846491) (lf 3342667) (lf 2214846491) (lf 2214846491)) (node (lf 12819341499) (lf 138550679928886) (lf 12819341499) (lf 12819341499)) (lf 118761551593620) (lf 68726792429613))) (node (node (node (lf 79791760533807327459983364) (lf 2089179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 3391869) (lf 56628540137507) (lf 56628540137507)) (lf 97926090784102505085681668) (lf 105180088500219139439820828)) (node (node (lf 46732801122323) (lf 3260681) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 14227767303) (lf 7449468971) (lf 7449468971)) (lf 128107668906181) (lf 123710025179345)) (node (node (lf 101715631349897) (lf 3227955) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642742935) (lf 123155503644696) (lf 105015642742935) (lf 105015642742935)) (lf 14966972615) (lf 1908841)) (node (node (lf 12819095707) (lf 3408215) (lf 12819095707) (lf 12819095707)) (node (lf 8389107741) (lf 119860189937736) (lf 8389107741) (lf 8389107741)) (lf 122060287959190) (lf 9298240007368016167084))) (node (node (node (lf 1417373) (lf 16980484285) (lf 1417373) (lf 1417373)) (node (lf 57727649128487) (lf 10201636888) (lf 57727649128487) (lf 57727649128487)) (lf 8412670172896167501956) (lf 139103053717661)) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719401) (lf 16643981319) (lf 3288719401) (lf 3288719401)) (lf 120410416455883) (lf 7181475939)) (node (node (lf 120407194837147) (lf 3391803) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136281) (lf 15301640232) (lf 66524279136281) (lf 66524279136281)) (lf 8265082710607389065360) (lf 136904835915977)) (node (node (lf 88521357631641) (lf 3408225) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341807) (lf 136353669906516) (lf 4228341807) (lf 4228341807)) (lf 123709622493337) (lf 140203907735727)))) (node (node (node (node (lf 1597573) (lf 9445818464107209818288) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 3391851) (lf 93469629776035) (lf 93469629776035)) (node (lf 1441185969646010400) (lf 125359358771296) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 52232909905947)) (node (node (lf 927837191354318982) (lf 141304224751841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 15301910628) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 140202833862871)) (node (node (lf 118208171548823) (lf 3244321) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608782372) (lf 14362001425) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13758980293) (lf 13134568224772871192612)) (node (node (lf 10805813403) (lf 3342661) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 17047126068) (lf 1531963) (lf 1531963)) (lf 1531274456545771588) (lf 13355929156955920744490))) (node (node (node (lf 1613957) (lf 136904835801273) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 3539315) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 138553901154406) (lf 13624729795) (lf 13624729795)) (lf 51133398294605)) (node (node (lf 3422740499) (lf 3293443) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 10200743943) (lf 11879686309) (lf 11879686309)) (lf 12101532526851584983048) (lf 53332690051153)) (node (node (lf 84626873552489231146975240) (lf 3162411) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772796951) (lf 16912449553) (lf 31339772796951) (lf 31339772796951)) (lf 7449731147) (lf 13208337187768711561254)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (node (lf 4094124077) (lf 117660227125306) (lf 4094124077) (lf 4094124077)) (lf 47834326425623) (lf 132507057873069))) (node (node (node (lf 900799099506311300) (lf 1794235) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88859811120685952352403462) (lf 3506557) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 117111478853827) (lf 123709890977997)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 91277957943850287122169894) (lf 14630469639) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560226109437932765320) (lf 141302345474265)) (node (node (lf 7969822190145161576596) (lf 3391797) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855785096552431766) (lf 16107372568) (lf 855785096552431766) (lf 855785096552431766)) (lf 1712209) (lf 66527500755017)) (node (node (lf 14966841503) (lf 3539287) (lf 14966841503) (lf 14966841503)) (node (lf 103916399665325) (lf 128656283091016) (lf 103916399665325) (lf 103916399665325)) (lf 123709622509781) (lf 61030076833871))) (node (node (node (lf 253969) (lf 1153060608667254972) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582308) (lf 12080685108) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 47834058006599) (lf 9298167940976408625308)) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318457409680) (lf 2080775) (lf 97318457409680) (lf 97318457409680)) (lf 1053955576194228418) (lf 6913024067)) (node (node (lf 120407194820755) (lf 3277119) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638497305) (lf 16643981352) (lf 31339638497305) (lf 31339638497305)) (lf 5839167571) (lf 136905372803273)) (node (node (lf 725166411895472272) (lf 3539297) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 34638576148527) (lf 123159664394326) (lf 34638576148527) (lf 34638576148527)) (lf 136904298930377) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335443) (lf 811059) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 3162479) (lf 29140078338083) (lf 29140078338083)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (lf 12765570287955624935450)) (node (node (lf 401425) (lf 1157564759124410592) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 15704563818) (lf 3288703019) (lf 3288703019)) (lf 8486466154191170060422) (lf 122610245099727)) (node (node (lf 118209782145171) (lf 3522851) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608667668) (lf 15033171985) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832771277) (lf 128108474179749)) (node (node (lf 10805813397) (lf 3408201) (lf 10805813397) (lf 10805813397)) (node (lf 33539064487963) (lf 117659958689846) (lf 33539064487963) (lf 33539064487963)) (lf 1531274456545656852) (lf 1071986469458493610))) (node (node (node (lf 319495) (lf 136904768684216) (lf 319495) (lf 319495)) (node (lf 1026919682631049348) (lf 3424633) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 55530236715075) (lf 138554169589866) (lf 55530236715075) (lf 55530236715075)) (lf 68725718605853)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 12080021511) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 12986944728738600452128)) (node (node (lf 10330428900450345582600) (lf 3457325) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93694038668630720082395158) (lf 10200875032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 100949364644900102929465414) (lf 131407277777063)) (node (node (lf 6375596055) (lf 3162451) (lf 6375596055) (lf 6375596055)) (node (lf 33539064504349) (lf 126456320278586) (lf 33539064504349) (lf 33539064504349)) (lf 1540278906820018198) (lf 139104396091621))) (node (node (node (lf 630829) (lf 208915598770268) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 1105925) (lf 127005875364007) (lf 127005875364007)) (lf 125908377182403) (lf 139103053766869)) (node (node (lf 86321931657363) (lf 3162383) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 15301640199) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 141302345441489)) (node (node (lf 1269787) (lf 3522869) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 12080021544) (lf 31339772813353) (lf 31339772813353)) (lf 12396576851988690042896) (lf 66527500738601)) (node (node (lf 2214846489) (lf 3490139) (lf 2214846489) (lf 2214846489)) (node (lf 139100905971869) (lf 17047289928) (lf 139100905971869) (lf 139100905971869)) (lf 123709622509769) (lf 132507192090855))) (node (node (node (lf 647199) (lf 141304358756543) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 12483338298) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 53332690034719)) (node (node (lf 30238650343447) (lf 3408153) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187619) (lf 327697) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 106993846205060452603936802)) (node (node (lf 981886983818403986) (lf 3408193) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639529) (lf 102266661453876) (lf 8120639529) (lf 8120639529)) (lf 50033618214979) (lf 1117020816129425608)) (node (node (lf 2617548835) (lf 3391845) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309471) (lf 16107880534) (lf 105015911309471) (lf 105015911309471)) (lf 8265118743802991411352) (lf 141303419363565)))) (node (node (node (node (lf 1089541) (lf 25233924200) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 3309935) (lf 55528894308389) (lf 55528894308389)) (node (lf 6644342851) (lf 128658162139236) (lf 6644342851) (lf 6644342851)) (lf 14832853147)) (node (node (lf 1450129) (lf 3162371) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 16644087928) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 140202699579551)) (node (node (lf 7896026202252887867526) (lf 3162407) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 15435874321) (lf 103915996881045) (lf 103915996881045)) (lf 15906611405) (lf 127558718357668)) (node (node (lf 14832345237) (lf 3539273) (lf 14832345237) (lf 14832345237)) (node (lf 11584834534455804051498) (lf 126456051843126) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510330671253) (lf 59930565189677))) (node (node (node (lf 1368199) (lf 2072811) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 3539321) (lf 56627600613411) (lf 56627600613411)) (node (lf 46734412161093) (lf 2081008) (lf 46734412161093) (lf 46734412161093)) (lf 68725987057741)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 12482723847) (lf 3288719399) (lf 3288719399)) (lf 128107132035271) (lf 1585320401323032608)) (node (node (lf 101715631349911) (lf 3178801) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437260579666835849238) (lf 109961363914776) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 130857454854310)) (node (node (lf 10805829783) (lf 3473749) (lf 10805829783) (lf 10805829783)) (node (lf 4094074925) (lf 138550948364346) (lf 4094074925) (lf 4094074925)) (lf 122610110881943) (lf 139104396091565))) (node (node (node (lf 1679505) (lf 1711436585126035516) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 1187845) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 123709890928797)) (node (node (lf 117108525670547) (lf 3293455) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 15704342535) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 9445746397716005126304)) (node (node (lf 10404224882845128286226) (lf 3473719) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825655833) (lf 14227767336) (lf 3825655833) (lf 3825655833)) (lf 132506252353743) (lf 136904835916005)) (node (node (lf 53328528777241) (lf 3162463) (lf 53328528777241) (lf 53328528777241)) (node (lf 1135011022429847708) (lf 125358553464916) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 119311441666201) (lf 140203907735783))) (node (node (node (lf 1433745) (lf 1153061708313116862) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 14228168788) (lf 58827831894059) (lf 58827831894059)) (lf 98531217821735768159698950) (lf 52232909938719)) (node (node (lf 47832447049751) (lf 3522841) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 12214255633) (lf 3691405331) (lf 3691405331)) (lf 5436448837) (lf 59930162520101)) (node (node (lf 6241361947) (lf 3522881) (lf 6241361947) (lf 6241361947)) (node (lf 136901614297269) (lf 119858847760436) (lf 136901614297269) (lf 136901614297269)) (lf 6107586627) (lf 61030211084363)) (node (node (lf 3422871587) (lf 3539301) (lf 3422871587) (lf 3422871587)) (node (lf 860289795624386718) (lf 123159932829786) (lf 860289795624386718) (lf 860289795624386718)) (lf 9150593986187708924056) (lf 141303419363537))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c54485e514fa356c5368d5d138222ec4aa8cc1862e0f0c6604cf58046008409b88fb117224a46b28a6d1b4e35e4660c3ad19e926762bc86730c290006538800103c62a240e98d9d14da009c0128023004220c46bd874714f229a46608275124a24ac45a88bb129e26ec4ce831709660f0c2a78aa10dc6189432e859714f933063a380250046102418b8a9912a61d8c3b488b915222a344fd8cfa80030084011813711f622e44cd8929004e00944188d7b0e8e29e45348cc1095e09c413a82e708e60002685cd5f1a1535e61e18da69abf29c46af882d03c60084011813711f222dc4bc834b07c6103c552888107f22a841d98a749abf078c0108023026e23ec45c892914e2357c5368d791b4d357e012802119920dfc11c8d5f106d34766d08d1c9ad326ec52489e69a3b2a046b48d1c9adf20642c94d698ba629f42ec8d6f15113566492802500421d1c6b48d589b231acc63ecc7d096534760788a811ada373453e8d7b14f235bc54488310e8e364401380211a3a26ea6b7c027004600840f1813711ee22d44dd85970c76189c6b78aa09b9b008c0108dcd117223ec09b81e3151234c45524dcd90621d1c2e48469004e00844cd84af1af629e26e5c42b0929372617983129b8f0dfc41b4dc59b5a33ea6e1c7b900d924b645e892c9b831eac40649279472249a6dfc1cf05ba10126bcc3c31af136f66db885a9adb35b45524dbb9a3632d267dc027004a33ea6dcc45d0e35361e3de8d869b6f316c4a84cf599ea29d26dacc5b137936ce37287289b631b943974daf9aba29f26bccd7915413596012802119920dfc11c8d649ab7332411c8d5a9b5b36244924dab86f629a26d4c4890e79369e0128023004204dc18b8d9711ed369616e808e9b4722dc4f44da186ea29a26cfc763106136761bf88349b37365c4bb4d9991fa22ec51e88229b2f29244a74d958e9e20926c9ca7d1b23336c5428d8f8d0a171a6c6c469095d362e4cb8d89949227da6c3c7bf00d9361663489229b0728f46c0c9ed11f935fe65b89e49afb1dbc4184d7b90621dbc54c4d79911a2a626bbc4590b4125d64ac8a5312e935d645b8a36920329044804d73946e28e44bc4d718ec62a441228a689adf21045424d6d910e2a626b5c5d90b8d35a65348d67848a2a443b18a989acb357c4194d638bd220da6b0c76304b5357e3a38d589a17342c5444d5d804e008c6aa4d5b804e0094011802106fe20d441985e50e8e29f42b78593137622d44928d5984e229a26abc45f00d935562b785929aa70dfc1a54d518766216a6a7c8b91251353640d894d14a628926a5c88b1531114e22985a09a931f0c0364d478c76165a6a2c85b1a8728d46a0ca49148d34fe31588b5148e216a69ec5d3106d34ee2e9883499b7009c0118cda9a73174c4184d378ebe20da69ac5dd106134ce634894c9a5f17646974d318b9e34be34785c69a5b00940108cd799ae09c267bccf7125134ae34d85cc849f093c4ac4d299a460c3a4abc8bd12ad349e2ec8cc29a4b0c4c691c94f116a348651a88229a3f22ec4e04d1d916a265c25784690b91346e2c98d1993f6288c4df4d17862634564e08d1393da2552688ca491375343e3868d0d991a254a685c893153134263db871c9a071b946814cdd99ba12ba683c7291a0b32dc5194d03804e00943868d019936209267fc62b10b533f6238872899f71b943864cf9933633de5118a3a99eb210c5504a5d8abe1b7a127c8bf1466208a000ca5d0002295403d824f11b62486518892092cb22fc4b24cf385ea33c60128023062533be53c8ced8912336266bccd7125133ae22e84d499d31d7c4184cd191762672665c027004a008c6658489146a336445a8a7d137627dc2c988150e1a3342673c5e91061339623c85b10a6a1ca2665ccbf1995338e376881a99c311cc2574cdf8af219f423c85b099bb11a43a14cdb8ae2164a66cc5d10b91335e45c8cd594762092669ca331049334654687610e85333e3ef8810999b209464ccc99129d330601380211981332e4138a9c99930dfc1a64cc78bb233163b18cc3912620c2660c4af0a4a12ca65fc4890ece1d0a65ec4790dda1f3c3944cbb85ea0ee41874cb985e60d5c12283130e5e253465bca53140132d6221870c99671b943854cb1911217cc41a4caf8ae2206a656c5d30b8d32ae4d08a41131132a638f871d0a3a1eec0364ca78e3e1c7428e8460993f152464f4ca5937627dc2c9870d017e08441944ca38dce1e6c3c54ca1948a28365298a0c993f0b8404747918dce1e4264eca0114a6248a64dc9f71933292451a4c9786721cac64ac95f140f288c5034c93848e0924630cc610011324605f8590991f08443904c8d917227ea645c0fb06753226221858e990f091419c4c8199022712642c8b5129e0c42641c8b513761642640c8bf137131fe118872098fb1d1c4184c7b801208846374c798bbe172263bc8d9119b016445288cc98eb22840638c73913e0022638c00918df016444f8a41119531b619c8c6b946631a6529895898cf0f0c42c4c6589121712631c4431791318603d88a31486236262fc8d900f5317642b8c5b916e292a62cca2514a628ca62bc4690e5d315608885c898a7039c2d34c5186c2208a627c0e7064d31361b0837716b1312e1b0836d16e9312661d8c210e9230aa623c02b017206440b8807d00d9) (ReplayFast.packedGroup 6 0x21645984e778142027c040807f111a204c407883d0ec61fca73ac3d3160a39ce17d881a9ce30eac1914e6f80fe01f41e9883d080939b62ee85d31612110c5864e6b90822c52734c5b7094204ca733ca43114539960f1841498ef31dc03d4e6388d216da4d3c0fb0b6d22ce27188b3134d3986150829d0829397e179833a9cbb215c31588471629396e06483109aab03346aa4e599466207a72bc3ad081d39561b682f5075a0c3a729c8831651333e050809f1106333a728c80f1651393e46580589c9b0d4c4124e4b8fbe2ca2724c6710dbd391e1b988229c8b0f0c1b68e439c56216a62ecc5d146d39062b78e3f819a164271ec37b15f138ee3aa84430e1138e659a8e3791162ca271acd1b0e1131ce4508c729c6711cc2d84e2d9c5a28f2718c7991c5f204c5944e2d9a3e1642715ca4b1c5322dc51b88229c4f0f0c42d4e25819a0c42711cdfd165138862218e1f8e1234642c74e1d84f60a0430a861302b2057427084db18e131e60888c789343343438543dd948226821edc3dd00ce0f6a70dc5190a2a1c6a70cc2530e85385e3f182530e7d37962488de49c2b147c03686630f95384e0b386229c23146c2304e0f891e383439e85cd0fc61f8408c808e9c1b006c247873d0e861f8c12c4e0b981e17645f84e099c0e2f242ec8bc49c0f17742f78bee9c0b146c2324e038fc62042700c09d01422c4458c85d90dc137fe3ef8b209bfb017402f80a10f96204a6fdcbd70eb2309a6ebcdd7184137e63a3802d005e29ec3ac8df78e3e2a3a6fac36f1be7010c09b4df197fa174c5f54deb972221245d44dd797a21d645b64dcf9b9e2f343ac8b689b9f1d2c3a68b5c9b9b171c25e85cc9a0717c43704cef890e1cf2670c7df0e79253e4a789fb14d229e43ad8cef15020ddc0128021104a28ec45c89291532009c4cd84af08d233845488271047237343a24cef93f629a44a78a790eb60ddc0008a6501e2009c0108827146a28ec45a88b91376266c2578469199629f466d8a851b9e1732665c5d50b91253e53489fb199629b41bb80250046253c4114ccb94d227ec1bb800114ca332c5408d031522375c53e85eb01ce33ba6f0c1c10695340e4fd800114ca1d446818de1151a29f4696c45d0bd6314a665cccb13f629a41bb800114ca03c42ef8d2d1522374624485c89a5b29a44fd87511a5936be3b2873e9a5b29a44fd80f1004a00846f8882114e228ec45c8dd10699332e4fd8a6906ee0004532802500420df45388ccb150237ac53e85eb01ce36bc4128a3b117224a41388245152233be54c87651b9a34b2665c9fb000229941be8a7114d20ddc0788025004233bc4128df114762a4445c8ccb1ba324a411c827099df000453285df14d227ec078874719de1d4453e8a9915221224411873d146a1f8c45a89bb1ba137c64fd8a69004a00841228cd699830db4411494f946a22d44a78cc09bdf326c40f4ded90260b544044deb9aba26ec45a8a3518a137a651a881e9bcf288c4cd4de58fc21cf2692c02500460bcc6924de38f321c6a6f0cdd31ab9377e33986b89bbb11a43a24ddb88ba16aa6ecca950f362a32670c02700421d3c6704dd7904635746eacd111469374e4e08821117628f26e8ca5f14ae336c54285c90b8e1a6c2a3808e9b9f1a645524dcd8fbe2a92696cd6d151a1d5c6968dc584721cfa6d7c757151a35b622e85a69acf0e0c41a4d5b870620ca4fdca9d13f635b40008a651ace356c6d5c3531069369e11c834c9ab717b42f08a7d1ab62a026d0c8bf138a16c26b3c3531065342e2f0883693f72a746b6800114ca342c5368da11502359c419883513f6369a6b3c02500460e045388a6905e60c4c4a78955116a22ec49289c11ace20c46d3c5ed1b5d36860008a650bc220d40008a650bc2342c536802500460e045388a6905e60c4c4a788b5124a20c46b3c02500421d1c6b34d938e3621ac2d04d6d9ada2a726bdc3c319fd35e60128021048a1d4c13849c99472272264ec72f193a09c26accc810b61347652989c49a1734740008a65070603c46b68833106a17b453e8d5d137626fc45a88b91ab2342c5384d5b9aba27ee4df88b913f6356a6b3cd6704e1359615a83269a3b2a040008a650706178441b80f11a3a29c466482391ac935c665b89f49acb1d1c012802114d209c449288b513ee356e54c8d4b8e8e1d8c3b48cfb99f62a4268eca6915321d1c01280211ae21d8c3b4827115223714546400180022a746d58d1c99f733ec546496f91ba28744b74d1d9a3a03ec5388001153a03c45528125004600844118a35147a22d445d89bb148e23f46ae813714fa074c0f18a891a96297c52b83fd07f20fec53a8d5b011d357e23987289ab71a4c41e887515420ecc42d86250dbe157c54c4d4b94be295c00f8351047229a40258d2d0eb61d5c3a38a9914f22a342f1856519d533be3a8875b19dd34760008a9d06f22a0407880230042352c5528d99026e074c0f18a891a3a208a6a5c001153a0de40118021154a366409b81e31a962a2268ecd3114fa1a3c0138023004228d451d88b5117226ec4cd8d5b1a39277e52089de9ab7175c2cb8a790c4a173436f84690a9e12aa677ccef1521351e01380231a8d238603d88b311c134766988d929a1724a46b240019b42000267aca0114a62652000c0f11a3a03ec53880f91a160004012802319ea)) (q (ReplayFast.packedGroup 6 0x2cb457c8a47144e2c941d589e111462cc43cd885e91471d5c108821f15fa16b46278af506f6209451e88bb11fa28ec45c899b125208543738aa914be024403e8aad07a62c144768c6f1632178c5848043064e02fc0708137026604740d480fb160226ec235846f0012228c1a688a50472236413982e700f526ee0218757095e12c427f89ba9c6303ec652c3e5067531be1088e8893c30eac1088af9043e2bf434185ad1152313c57a88b3165a1d5c523862513c22ca46378e89163131be050809d010201f444886df107a210435548ed8afa23b24f0ce95164926ee1bd8757042a08745548a5f01223a1c58c85e31612010c21b81370012077463748a991662cb43418af90eae087c57e8215043a291c51389f713760844592805b14c62c342b78e8513c22c644548e7d064e0c8c22180bf07562c242c885f115ea03b41bd80a3104a28dc51e88b7117625e447e8e7091532c944dd8a27148e2be410e8215043e2bf4459868313ee2cb43ab8b0d1d0a2784373856f04222aa452f809100b6298c7268b3111522bd473a8e3106523294076843d0146002444f88a1119601643198e6a9ceb3a1473b8591087a333a718cb25042226ec4fb8a4715f2087410a821f15fa22cc59687570d061b9c5138b0d0ade3a144f083531c9a2cc41e98b0510360c0c1d585ad115217ec57a8825147a22ec47e8a37116e25e458c80a1013e020403f8e710e122ca43cc88911c62203c41e87650fe539c610a821d1552297c048843d0b1a002444f88a1119601640ee8e789c9b2c645868e850ade1b9c5548a5f0122016c531879b0e1238ec21e8b090be22bd466785910c8a016446588a1113e002405180ed06520eac74949e18dce2c342b785ad04221ab42fc89e10b1e164438380bf064e0ca445483ab10ba2cc24f0c6e70ade2aa452f80910c7618f459880591196228444f88a91cfa0c8c21e83d300122c14476c303103522a60a2837d065239d4580468395f222cc5968757043e2bf410a821d13ee26ec59286e7162239c41a988a90bbe17542ed837d1d1e2c245868b1916021e6c3ce87071c9a2cc451b88b712f227a474d8aa914be02442cb858f015615cc2b88009113e228c45088a51196278402c81e1030e1afc35c840f0aa60fb434148a9962239c44598b2d15f2087c52389f704222c9437388a9161a23b4598879b1c762c242eb8b190c76215a476c21113ee2be410f821d042a22cc5888e7111522c3457a8b2d0eae2bf44dd8b250dce016c53188ed017e0c6c07680a31d3a2c642eb8b091c76110c3cc8e7716521894750c89110dd3a767428aa914be024474e843d0012227c45088cb00b218f42c88e9f8ae239aa74ece771d37189c73548ed93ee22cc57c8211043e087410a8b111ce222a45868afd13763a6c4768b189d372bd457c8b2d0eae2c9437386f90142027c04e807f00fa175c5848e3b08861e6473b8b290c4a224436f83291c62203c2df868f07a61ddc202838b1d331cdc1a848ed964a27dc4598b2d15f21d5c108821f043a2c4473888a9161a3a1457a835315fa2aa452f80911c9a28dc51e88b7117625e447e832907563a1c1e9838b018a032c58281e3065a0164207841511960fa413488a1026a23b408248a995ea2c4457c8b2d0eae16142e885cf16122c647268a37147a22dc45d897913d223f4454838a9d2f20f45984e9596623a4e3cd88589153010c1a98afd1552297c048832d03c604dc09a80bf014a0ca41d5840f082a06d4173810511da23c445088a911ca236c06a807b0312154c35f4e91848a1cba741c83d166939c657c821f15fa291c1088b251d062cc43cd8e7110b13a3e2ef85d5161238ec5864e8395f222cc5968757043e2bf410a821d13ee26ec1088b251552297c0488e8315ea177c2ea85db16122c3458c84431d0a0c9c05f85970b2618f4746c5730aea31c2745cc6b06753a0e57c88b3165a1d5c10f8afd1376084474185cf16320c8c744ce7b1d0f0eac73f4e83843e2bf41088b0d06460eac73d8e8316513a16373879d088a1c22741c7570142027473f8b191122175c58484430b2e164c31285710dbe1a1458a4e7f86f6078c4138a37147a22dc45d897911fa39e620a8269026d39de37387090b2e163c3ce8e8291672be410f8afd144e27dc4dd8211164a1b9c4598e791cfe2c442ee8b090eb239da741c573199d39fe73e8b0d0bd22c243ac8e7e9d031d8c446883292b3256452988f49cff2c943738e778e121e643cd8b311cee2ca273ec56f0b2639ee05f83269cf32c94373882d105e0dfc5808e310e121d6458485e90bba2c34588856f1cf138c6050809f1c6139e659286e70df2027c2c980bf065239cc5828e2387a6388a459caf9043e2bf410a821d144e26ec1088b250dce2aa452f809100b6298c7368b1111662c242f485ef0bea2c3458c8af5088a10f42b78ccf0b2218f402c88cb1142227c00480a301da0c9c1bf8b0105fe206a667caa914be024406280cb18e122ce7368b110e0e2be410f8afd042a291c5078211164a1b9c37c8aa914be028404f8443088210dc58685e50bda2c6457a8043165239e41a9882d105e0dfc4088dfd16021f3407d81e3026a23d445f8959138a333c40c82ff0f1616d4004852d0ce622cc4584ccf867a09145908ccf166939e637c805f00ba39e43e58867064539e619183ab1cee) (ReplayFast.packedGroup 6 0x2c2458c8af91642078c23987530d7235fc39448b59662028404f8ef90f9a1f7c3ec8ee516422c9477588131bfa1e6442b8a47116a28d47808b091e071d3c40f4f018142026c22e84d50bd6208c77fc37915e93be6050809f1df93bce31286690d322c447708ee3166219c4050809f1de62cb477c8efd9022203c454879918b93bee45a8a4710ad3be659887cd0fbe1f647728b21164a3be4775c747115228cc51a88bf116a2804523872910ae11cc7754ef996620d84050809f10261e6477ace2b10ad3bce5988ef30f9a1f7c3ec8ee516422c9477a8af89def34744f24ef5848a3bd441885ed0bd2179457a8b091632078c23987530d7235fc3974ef58e8e1da43958b1d14021e6c45f8a4510ad3bce050809f00be0174408880f0ed23bc642287ca9ddf2c943ec880e9ddb1d1c4124eeb8f362c243b58b1c9dd30bec773c84916093b963ef87d916421bb45924ee38d3219a4040807d0cae19743514ee18d3219a4040807d0d5219343554e918dca3a4276fc85b043e29444ab830e9dbb028404d87470eae135422e8b1c9db7039c0aa4ed990462cb234cc69916693b5e1e18ed58d72216c769cd4113cd3b4604e809b02223b3e1c081529d9b1bb43944ecb85e60c3a6f7c4691bdd3b0e05f8ec29d93249c4f4469980b6017c3478699107a19aa763c11119953b161c380e707153b0e21985a69d2b087c659466980be016c74a8b350d1e1a643344ec1843e1c3275fc5e11acd3af63b188109d77163c65b89b89d7312243b385dd09a53ade2ee88369d6b078c35c4eb3819a0c4a758c6e51d5f0914395495d94722572502ca3914093ab610f830f1a1a32d2755c0cd1c5a2092754c37910453a9e2348da09d4b27344f689609d47271c5248a269d3b279c35c4e9b8ade11cc22185b11902163a74ac08100fa017c02d861d0cda20f43554e8f9022204c3ef87b716421d2458e4da386f2078c41186b9146f368c51b4d599ab222da744c76916513a1e1bd8e7c9cff34745194e7d8eb6209273cc0bf019a0c9457e4e7786fe2c0273ac0fb0b6927164dc80fb117e27142da4d619ac20c42736c6890dbd39363b78e4d161138be2b7858e9bdf1f343944d619a3a25324f0c7551bde32d2131c0bf02561be4050809f00be01744f08e830f96358459682630e8e39c471748b78ade1642131cb250dce04ac1318b1916621c2c4fa89f9117e22dc5008a4b10ae18ec58685e90ba62c245888e6d1ce32ca4737c887166939b67268b289cd7076435e4e4d80be017437c87cb164a1b9c050809f1bfa203c3b187cd1abe2c82711ca351049358659286e7115a33766f7870a98df326c3854c59903631644124c4f84aa1d124fbc2550e85098e2ec826316212786592879b0d0525fe6918316917b22f44bf48a3911a2ca2131c5ef0bca2c24586856f0886346c387412b964a084409588b511ee25dc4518b2d04c62be410f8afd189e0c9c19180bf07560f4c4f08b3116221e6c6378af506ea27dc07880fb16020d2c1fc8b3498df17b42f985f5161a2c64584856f088618ec2c98c5b9b6a217a627c6e704222be410f8afd00ba016c582899b017e27845888c4f15ea17b42fa813d161a2c242b784430b2626e445f8a251ce62c04191834b1cde0f7a627caf9133602fc4f08b11042201fc03e8aad00ba016c531812506ea27dc07880fb06462c041d583df19920d2c1f18405110220cc62781e3163217940768b29002e3582627c375026e09a420549e18bb217742f08b1916122bd44ddc1e300860dd409b499b84220c9a131c8a3165a04ac45a899712b60d4c417899b15fa0dfc1c18af916022bd44dd8b0507ca0bec19d833901f608e41318261048a2c4459085dd1cda337458449bb91462cb409588b513362bf41c18af506fe2c0457c882f105a0d4c47b821113762c4407d89f7017e278419449f7826604c402181e3161217bc58c49e18df2027c71149bb825622d44518b2d13362bf41c18af515f220bc416835311ee084437c809f0bb2177458c8b0903c6010c09b80bf16520ca41e98dfc9337087c57c496d90922cd247ec763165123b617d833a91b3316c4fc48cb86fe0c8a451c12b116a28d445148bb8e92207a45cc4730e5d22ce1bb8af8915b1d5c57c48a98e8e207a451caf911431d5c40f489f8c4a16a2095cb25148e04ac1d58e930d073a0c59845778672097c206412b95f222a410f8afd042204ac57a83cd81ce0ca2095caf9043e2bf4108832911662cb43418af90eae228c1a98825147a22ec47e8a3b1172266c4548215043a27dc59286e71552297c04880bf11b203d4095813703c6077458c85e316120e44004889f1142232c02c879d072711043844391886e11ac257412b95f2087c4518683164a22cc59688a90eae0d4c4128a3d117623f405f88d901f603d451b88b713d225e410a821d148e289c4fb89d30dce2aa452f8091008609a40958b090bc62c6473f841307220e4c59888ed1036232c2bd8c72872716145928aa914be024442989450d721af40c5850100b2232c46888a1115a227c4b689db00120f3432585770726138430d49458ce62c54494c84716690e465928a5f01220e445828305128a228446588ed10862cc2476c6e70f360f1c38488570a0a016246cc353026604c40218b090bc622960f18b1891472be410f8afd04220c8c45486831166))) (q (q (ReplayFast.packedGroup 6 0x1b946b84e218e963882707c0151c1d383600a8e0c992700dc6494f8b80823e2a755c3731d553df63728f7c9bfb027c6fe4f8980823e227c6c7611f193a563a68e949d1f220c7474d2586b63492081c03502050bae04b82ea83cb02540f240d38046034a06ac02301a908960128224844f00941134223804a088a082c0350209093601b824c849700dc125447b807211ea23fc03908fd11f601c847c8893009c2244447804e111a225c0270895011e0108046808b00840224559813215622abc0990aad0126010804881a3008c0684fd18eda3ada7b7c0a11edd3b462f08ed09b831d746e04dcb8082372a708c02f1c2138160178e048937010424d44938082124a24bc041092d12660208498892b010424a404f8076013a2b6c0a10ad9159e05085668ad702842b54569814215a2075c02b01d503b601580ec81df00ac07742ef813e0bba178c09f05e107be04e81ee809700ec02541f3813a07ca026c03b0099327e0208c9e823700f408d411d807a0472090c03d0241047e01e811e84bb00fc12e4259807e0962091c03d024511860178460846f00b411b41f1813a07c212dc03f04b51196017846488c700bc2314467805e119a119c02d046508d60168234846300b41184f518a1e3d427e7cf791ee93f362ec88349f97078c1b5840e99c701ac1f04a279492289c6714fc9901614fc4094fc786b2322a508ca2314213f1624485d709953f0e7df882292a328e44a84a0f9492283a7e0c45b0e453efe5238a348f5f15e45ec47ad8f5a1ebc03648d791ae01ea7c8c4731f213b362398ecc9f7b12c4259841908953eee3208fb98796216a7dbc2cd05960ce27dac0c907960c427d9c1890621234e02c89e311a53ec62bc85b09f5f18ac5ed4fad9a82271a7d5c0f1067925be4b7807a9ccf399c004498d94622632521c2c1057e0ce24c5c9af1486262a7d4c5f510753e9e234873c9f4b18ac42b4fa381f62d027d0c01701760ea44268290948f292452388589f3f17d441b4f9d848e1bc43954f9b8a261f227ccc4810b893e5e2348f969f233e443944f978a9e13327cac3ab10b13e4e2bc8bda9f2320542db4dc388b61c6a3e3c7bb1b851f163e2806b0f8d264652089909f1f09541a84f8d890e1d0a201c1cb039e32b2200c40301121002796ca4b13d21904796885a9f17124c29d854910193e261fb8c9e9f0f0ea442682db05213e16333866500d91986330866300d93e0e33c86bd0a4a16c27c0c06900d60f627bfc1cf08093df63a488211a0a1cba7bdc327064606740764f79908e3dde4278bc09eeb30347b9c84917613dc61d98bb8994f329c017871e9edf14642b34e218dca38827b6c35d1ed70bec7b4c3e50671387e2b88e1e9ecf289c40d4f65893e1ad264bc6ed192d362e6c584ae9b4b00fc6d24f63805600bc2d34f618ae232227afc5dd1af93d7610f84431e893d6e3b487229eb30bd41798b909eaf174c2d24caf888632bc3848c8d14553d4e10f8f531d293d560e585cc9d471b943738c289ce739cc7518e7491af290446b4f539a1a0c3a7a8c42d09dd3d3e60485e9178d35c63948d710e113d3640d8ea30b613d2e015802f0b51285e5208a16915b22b45964f498eca2ca2080c07b0202237450e88f29e8f0bd41874f458b1e34643864f4387f20d427a0c88710613cfe3cd88569e7b0eac42f4dc18142027c3eb8dc099d717a46754f3b9b6a163a4deca3913793ce673888309e6f236438549f9947227e247cca3911f13cd6207897506753c961798e2706aa3c92760c6e50e9a3b024ccca3913313cce2e88c649e633c8c59a4f2f8142027c3cc880f10261f5c3ae8b250f362c72796c1830d713cae1948afc9e53213c5824f2790962c92792ca4b12ba0cea4b1c98112c53c8e42388649e43078c35f4f1f88e63c762d887291e37281c4e548659d0619a40508865013a016c02f866b1c721b8278ccd4310413c5e5248a471c4d3c563af873e99d71db46754f138ed62ca2788c89316513c3e2bc8e3299d7028404d8cea9e1711a42d84e019c022ca277ec81f1de737542c74e518ed636e2700c7b70142027c4468d138ed2204a432cb150cd2016c02f86251de61ab43678efd162238042e785d70bb62cb4586866d16122bd42b883791e162c744328e509383270468983109e1b10cc2c748658142027c03f8081107a20fc43287f10fe61d744094e518142027c4328e509e171d542218dd30b1d3bf659a8ef31dfa2cb402f805b0bca3c2a77ec05b00be2cd477e8f0b907a19b2782c6e70e150cd619a873091b7236c03d4efd966a3bcc36786250bc6197477e8b309def1d1c77b4efd9612028404f8b291e0a3bf2784c0fb1e0f11cc2db4f058f9a1f7c7728b210e9e11cc683cd07103d3c066a1881e9df31d7438d4ef790221d3c6ff4ef380b6017c741866a9dd715e43398e749d1f028404f87471d1d3b8e3e6880e946f078c35c8a37104d27ae4f689ea9dc3221c594473588ae1c6c39a84308cd319a45944e4d813a026c1c185ed1db535fe0f18e7514033bdc35c48bf8f321c7245ac3ab10b51a661dc885a8cd33b844398ee316623b8434c8b110cd219c43128ef3160222d45968d7f0e8e1da458e8eeb10b6291445f8a01108a3932775c6691dc62cc41d583c315fa0dfc6ce859b064935fe050809f106220442f685e90bca1f343ef8ee515ea) (ReplayFast.packedGroup 6 0x10cc3cc862909b615543e6823907ce0b9c13f850b059d41be0f183ad12f227a47e58a490d721af41f383e905d218b4314906d8aa631da835c769187d41a63b48b88a0cb1da45fb50618a92124a49ac75f0e7922be3b4871c8f6340f46228b8f0df2401417a8c43154a2bbc5b98bfd181a0dc42bc8823146a28cc6cb89831a3a16c42da8425075a3954188821104260294457906520c230e449a87b108e61c84833c45d17ad419638e90638f6e30fa830c6ed1862417e3ae8c3ea0bb1edc38d505b88ae10c27d3c75d1f4d416629d8566a07b40f4613505786e2208a81ecbfd207a303282ac0d3115623a2829c763106541463b78c3e854f08741d782e904f60a9a827c7470e1541362f6904b870220d281ed03d171d4126078834aa08f0574638503d96e60bd42bc903d2049411647388cea07b40f462250438bd241063b38830a07f026404a86bca07b1b9c81dc83f187140e61c085f51069261648289850aad40de6078bf10ce6300258acb15002a004400989aaa06b0dc417a856f0c4e208c51a8a33147a34444c18d1d13d616c481386b4a0671124004898ea04f109429285910b1e031c24f84ff204d40c617a8982a05f25ac5068e1d0f190a9e3cf82a6a05b0e04419502b8dca1bac80f50298a5e317a813c4491312264463986f108f9409640d902392ae298a810cd9714c5407e01c852b08fa00244c9501d85ea34446cb898306263d1c37486eb019e031c1da8c731c9e406e31c9019888a163a80bc83d1719405641e8c18a02720f46125011907a2fea807cb7f0ce62df2806cbdd17b619cc5ec500b907a302a804c377200f0db45ab4a63875a298a802cc1b17fa19cc606500385f60ce2800c5a7085617227ffcc170c5630227fec69d0d3e00527fdc53d0a8e134a7fcc3e5076610327fbcd431d253fd607d85b886cf0d9c5ac837b16750d9e1b38365166d3fce5d0879b17393fc61bd804304e93fbe60d862b18193fb66138feb8eae2dca7f4c7c700da117c3904fe784a61d127f2c7650e793f8e3ab8a369fc30194030866b1e953f7e020803d0b913f762a3849a9fb33f647edcc390f36309a7eccc3915e2309a7ebc26316393f367518f678f361c227a9cc39184e3a461d98e9295e31b9c3844aed98661e6c6104ae9984e2dcc6188e9117512b9604486a88d4b00b401583268d431a9404586a095c3073408e4add8136013a56ccad916b20d7c59b4ad986ea0d7459d4ad5981e18ac6004ad1973a2ad45ba4acd959219ac2d04ac98b4e067c2d04ac5822e0d2a560c9ab0c562872556c01715592af6020803f0e8916be4c1872f0b5e0cf2520c20b14812ae659c838116e92ad610f8cba95632e741c08b48955b0384555c327064a2a8e15a8232952f17a4543c767106d298e17a8369043e0c3a52dc3e506ba103252bc5e914a71db441b4a4983c60dd420a4a41855608c251cc2fb07ca0d74122833912ea1032518c21d196528be3a68f52945b22247e6401d95360072515ca83145528a653f8a28944b29cc5124a239546288a50eca8b143927ce54f89f293e32a9c4f849ed952e27b24f1ca7b13c5275e53789d693a7299c4e949d1952627424e6ca8f139926de53589b6936729dc4d949ab950e26aa047ca63011d26a653189a8934b29844d2403b805200ea018ca59006125ce00f8972809f00a4027404b8052012a026c0290099011e0498046808b024c022404981260122023c033008d01160198044809300cc024408f94b6023a00ac015011d004e009808e80230044047401d95ca0072515cacd003928a6564801c944b2af400e4a2395da007250ecad5003927ce574801c93e32bc400e49ed95c200724f1cac50039275e55c801c93a72ac400e49d195ba00724e6cad9003926de55a801c93672b0400e49ab95a200724d4caad00392696555801c810b021400e408381060072020c041003900fe01f801c807700ec00e4031806200724b9ca570039021e043801c807b00f400e405992e60162004c973001123264b988c891d725cc475407b93c601ea457c9e3115d261e4f189a491a3287446848b1943a22c2455ca1d1155261650e89b2918f287446349139462244a453ca31114d246e518891a91e328c447848e79462239a462ca311189160e5208582925f2904497491f9482247a49dca391275260e5248f66922f292448b48e39492238a4c0ca4913a5259e52489669273294c49c453794a614da46eca5311b925ae52989d09213260448448df9302237a0ddc981037506364c0818c929726044b548ff930223fa285c9ed0a1524564f6891491ab27b446a40b593da02d24a4c9ed13ad251e4f689cc8853288c21442a794460a9a103ca23040d206e517881a927b28b440d493b9452206a49cca25103524de515881a8def27cc37b493593e21bda2c1c9b70b0514de4d585368a1726a42854429930a10a248bc983085124564c38428860b25241824913928e0c12485c94b06090b3e49d82ce921324f4167490792720b3a153c937054d238e49a82a6840f245410348df922e081a46ec913040d06ee48581ba831b24240c648d5920e063205ac8e3016901ee46f807a91a3237403d405991aa0162467c8cf00b122c64688058801322c400448af915e0022455c8ab0011229e45380089fab1d445b64fd388ba1c7a657c6e7195d3ab63ac8eac9ae3)) (q (ReplayFast.packedGroup 6 0x43ee72784391ccd43e62b985751ccd43de3b78c3ca1eb25546c08d1f12a6379c64680cd0086110c8698df50d6612ca879c4330e3d43c649a848f194d43be106828ea1db033c0638e4f119e31cc462823f008e09c2875c4610e4143a61d690b6a18317d486050e78ade2ff2872c3e51751438e8358c26a1c3270445b50df927227d438550dd8bc2412a86dc903120a229c45886390871436686b82550b9a1a5c8554dd18bbe374286bc255092242aa86ac093012e09d2869c4430eb2163c40a8cb4a1a30b0c165826e887315cc21c858e8aef28cc51f8c69117a15da867c4330e413b465808af51da22c42866ce011639432e2218710a193177482050c78ed22a6a862c6e717e9430e2218596a1831db441850bf8bea410285ec5dd09a942ee3b48832a17315cc379893aa16f03347e58d9b9b360c4285ac56f0b6942ce1d681db081d42c62b7893aa15f0bd41db90ad819e0c42855c015002200fa854c31102f60e82853c04304e541fe38f871b041241fa852c0a702c1428e3d5909ea143010c259509f8eba1c72666c21f0eae33347a35099843e1c42093c127211f2104622464b80b227743254127824e2e3a63cc48918f1418e4d685569c5b38b441150358c5e406280ec7d70e79049e0938c1a840f1d8c60a4127840e049c5528aef16662dcc6228beb181a15c4313903518860dc44118a351a22365c2c7901d184e3954219821120c61c8280ec21f203940d65f586270ae22dcc5998aef154a0bd48478c27213a2d541b780cd1a2e38fc84c8211138619c447f90350bba2f5c021813301e241ac38f8ca70856173284ec5e120694266313857105ea345c71f8213043626e4688896b1272279c30a86130d6a05640ae842709f231c2847c2f5043e42645aa85e11062298c4a689390dca423a84dc37120f30bd483c458b862620542c5870c9a6734cc531509986de345e0668d171c7d425e2b9857518e532262b886271911425619d8b58840f081c60d503b8b02229a810c3710eae20848108a349fe32c7c56d8c76876b087c1da42cf8eb62f2a103c2cf024e31146068b8f040e19c433a867720760bd46138b73043e1b9c7f88c430ba632b441888350b8a03c43a3835308d20ed447b8a0320a220d4418874716e62f5c84a8ae91b3e30fa84ac35307022d54849c0432047078c09a4ff1984e1b9c17a8b73043e2ccc5778aa51fda0dc44108a35147636246cb83b51a9e1c2c18785d50ba21e743cf83b716aa2f5c72780431fe2235c15f8270840f2e3c6228b73184e081c62190232075296e5248a5b16aa0e045d450238ba620c48119091a0a22f5a811c5d31062408c847cc31211b1d8c61f502390621d1c41a835316662bbc552908d204627fa846c21f05ea1b9c1da8a0313ce1c2c38684330b4e168405f8625062625344b589391eca1ca439787d10efe08fc30b87cf20e50ed66c48d970e1a3b0c189423b817e169a103c2f5184e2dcc10f8b3315de2a942c28fed06e2208451a8a3b147a36246cb89eb06260c3c81d83ab076e0ed4373908b0e16260c38687990f3a160443788cf1c9e229c31288e7131a0a0435a86b901a6111c103855303b208ec46b42cf859e306a83ac5d520df04442e342cf859e19c483a812718862a945778b3316e631146068b8f107e0dc433a8677187242347998c310ea2208451a906f147542365b9837116662bbc5528bd70eb6208c51a8a3b1b2e41bc8468c30a1171bcc841c57f130541be50382f50dda260c2c0857f20be1cac3e888db114e0a041098206a0bf090c11f8c60859f41d40938c4318362dcc6228c0d171e20fc1b882f51872417c61887510dda208451a89830b0215fc1678b8f06e21d444108a351b2e422a167cc4316e60dc46188751104228d46cb82f5166a2a9c837845d0ba2169c16780bf1f0a0c4c3e18c8ea0df310c5b9837118621d444108a3d13d628d46cb8d7517ae0bd41b88b3315de2a942c283ad1caa41bc188821316aa31cc2ea88e5059e034c31281e10d71417e5b9837120be420c5eb8e7d146a365c846d05f211730fc3db871d04223952844d0091045421e31490858aaa1ad2841cf3319da36a42a581cd0d4d420638f871b20ff0adc118507d9c36159a167c2cf0b4941ee088834aa0f30ed483bc21b061d41d681e8126a0e716042bf815b18c140f62e99035a0d620c2167c5a1017e1c4c18883ab10dd049e81e82cf188a1be480281271886306c5528aef16e62ff45f58c0d206a2e3a6d0cda11465049e8028c1b17fa2fac6068b8f0c4e15bc17a906b107e30e483986ed1e9a260c49c846908e6271c4f389b917ae16d435a86b90b22163c2a781270866132c2fa8b54a0e70bd45fe8beb0ade306c3138aa5106220cc8398b550bee033424e88b7137234744b589390b6216d430986f30dea03d480f507386a60bd45998aef154a0e045d483e5075a38744de89510b1e41cc7a34e1d92d2275470e839ea0e710cc108871ea0e3006c1048ca68f63033431385908a1711cc5e842cfa07a1ec4622900518362dcc5fe8c0d171e0bd42bc906b059e30c441f8c390dda3d342398ce717ad0b3e2bc82f520d60da41d68b3315de2a9441885ed0bd22d545eb81e3008620fc61c906f11f225444e4893b026a37d47a385b10de61bd407c80f50192084410d846908de399c639871f0e3a393c49a874318be) (ReplayFast.packedGroup 6 0x4d42bf88ef18be3e0c08251b588ba46c28d9c0bf0b5146c62e885a0a35f029408151ad8baa1692833c2c104e5192e312858516662a9432585050a0216a48509066a26f195c2d24205840a44da529c5f514a546ae6a0895aa3531c74390876d08c1469e6db8698a34b0dbc71251a39b6e0c428d0c57b0b61467e34c8ed30d6946763158698a33734744ca51998f4e393a874c36b21d1465e2b785b0a32b1d9c6d44a878bea2a1a767c1110bc23b3a8c9c5dd18c927964b589e4a3230dbc72d90791199463e29d856aa31b17a4896518b8a8213ba8c4c7ab0e35461e47380d2a30b18ec3c34d098eba34228bfc62d22fd460e61a86e7184546061d68fcaa2ff056430a4ddd847237728bec043095d45ee0e480bca2f31af428086b8a2ef095c3a2517584a20d228b9c191017203aa8b8c2f5075a3f2c1d0896712ed31ae3a88245104231ac80143b785ea0eda8b7c7611b513ece37586e90a1231c21dbc3b71f6545b623484b0a2d70eb41d0516986e6391c0668a351b2e0eb41884e5b85ea0edc72d50e985ea43a28b3c841188145961b88823193242ba88fc371223d049e0938b8ea2c30eec42c829b073d456e2a9846f096145663d38a30a23b0dec411511b8766078c20750a5887e12ca84ecafd0022005400989d6a07b1dbc5c44e8d9046348e51a87039a82354226cd0d308861e9410a8e8d0b1d049e093870316e642945f58d2316e60ee47f78699148a259417a911b181a0e840ac815d214a2fac52789eb12d6292c6ba895118363d1c83c8311156a084c6138823188640f475a8b3315de2a945aa80d3213a23944748bfd18e622c42bc84d90c25446e5b990a517d6348c5b990a517d63fbc34c8a4f13d6292c6ba895118362ad46138823188640f48b090a99d6a2d5281ed03d2009429688d8c1a9f5f350434c4d918c763eba20ec8cd119e263420e4703a23a2dcc5f587031a470d5c1b8836f1752310c8268b548e0744745f58b7316662a9460d860105ea049c1dc87032152069c6218d2312a625344aa8957191a379c63489651b0229441d0839f0d32216414d863f116224148a4833b175241345aa8d910bd22f5c0218135026607648525149835e02b40b04d2397d6069c62190a905ea0ee41888d2314962914528895d12ca22f41d08fcb014e2fac5aa80d30bda412c4728ba912020cec0d781609a470ee417a8311017e42a45998aef154a1a6442c86250c7e3d5c2d285a917fa17b42f4843316aa2f5c0618043225615ec235915b20f2234c4998f4704260bd41d0839f224601d40d991371e99069e69181a70f0f38ac34c41a787720bd418880bf20f22fac6668c2721522ccc55286250c7e38a42d488cf12d2117447383a110462f5c89180a7147a06bc0d380d31b02010c09a4703a23a2fac5b98c1b0c020bd409383b90846310c3818a4b148a293c4a8899912ca27ac1888ab5184e45845aa8787229245623c3c63f0f0d456617a895106222d540618b731e8e084c83c8b3315de2a948ac88d322560e9449982c5050a1bcc49d857b207a2ff23c3c0bf17d61e1c2f48bd70aaa3c8263ec7470e3d1e1e2d3843308ba2f5c021855518f91c0e5f58b730846310c30083b90d323eec42c863f0f0e254c4a68955191a379c68e8d810e061e8c8b1c84b18711c0e5f58b3315de2a9446688cf131a45845aa8d911be217a45eb804322c60f9c20ed15f18be154c23784ab0b6212c4381841d0895458e0da81ab026912ae2a9846f0955457e0dc867918bd364631285a50b42457c05f843317ae010c6c88df4a2c317b482590e4a2bf1684219912d2082309c7608c30a2bb1b943a6870c8f0f18945998aef154a0bd47a390790622084c46980bf12663d5c2d285a917fa17b42f4843316aa2f5c0618043225615ec235878722b20e948adc9691332272425586af0b6145660d891228f0f0b1414291370f0e245449e44239c560ee434c8fbb10b2189431f8d2307722fac6668c2705ea38a44b48b3315de2a947a390790622084c46788d3017e239c49985a9086611744118bd7146a28ec3ad8de722b2034c8958043095e10942118982a2b3029c05583a513060b1489b51578c8e22c44ed51559a460c428a9c5ed1069454600989b6a29f004c4f9514d92ce0e82854c2f5077242a2692cd2514e1452e4118ae6a1533eec5258a4512a2259485451499f7636dc7da5045a08a034a8a3ca4f13d61ae2842c63f210945165c991438ede2e8a8a0c76f17c944fe052857d0b6944f605f85a4a277154c35e51398ba617b45a151378f0a0a1289ac02300420004099513388ba1c8a898c11102a144be4aa8d81026544b622e85a0a2573d1c83c9129842631c2893c57d015a16d2892c4570b41448e17a9079062222c4053890502c144864258c34a23f348c84d511d824e306c5b9911b86d218ec34c8a4b1aea25444de8b3315de2a9417a83b910463d1c857907906222ad462182110426031c0668c2716aa42745fe856f1c5e24ec219841f0e3e31cc3b68e4f223310fc5eb51178a76202288ac9011c9d444617a8a4b148a25444b291110741444e2f0906ea2230bd48578311018e0582887c575018e1642886ca07126d20e62fa87671071442e3728eaca21314cc2d850fb91ae43ec62f5107888a31da882c6e7170d440e0658136a203078c59c50ff8eca36a287ec0cb018a)))) (q (q (q (ReplayFast.packedGroup 6 0x39c192524380d2019c3e5524187560ca291fc5b71e373c6c397523d88e61d4c021872f19eb33d42584407848a03ec23987530086269c4e589cf1a9e23fc4b18273026a101c19f523b8ede135291cc47708f2318291bc3d507ae01b291ac3e5067648ce4b1881a8f6315c43d852318ade0334917c9c10b2548b62b284d2a45710ac24d522981f62d52642c33b190a256a913c21f16e548961e18369043e488e4fc89510e16488640b830ea43f070c0f7521da3821c2250ecb190026004450e4c7b843231ea90dc3c90f4e216290cc6eb05ee260a90bc37f0691483e01c88cd241d48561dc863124270c4468a8590a423071408d520f8a6248360dc8c5ea4170cec164833ca41315ec23585b6a40f030c17c8310a40b0f0c1b5895113f20c5c18780c90186205c17b870b0e1a1e943d3843718e1355e2d285a70342355a901c7571041480622c91b0a3ff004c00a803ca3fb0dc466651fb847247e63eb873ea3ef00ac01785aaa3eb212c7a88622a3e717248f8c5471b9547be3a88820a3db0c4c8f5cd0d22b947a640186e2a3cf10cc77c51e588be3be28f1c099012612cc58351e1a11644aa8efc5710c29477605b80eaa3b7033472391d999320c428ebc1fd044547562b785b5225f39fc411417f82fe455a45fc211117d27ee011802113f633c48978a64a3a704d48e8c8ff139d473e522896b0c2547364a58a50a397347c49e4e2586d638928e4c4b9238f10ac23151c59a2a164a8e1c6910d1a42aa8e0cc8d126d46fe019803715ae46f610f8270a37702740508f310dbd35263e08d48a33f435410f8b1a8cd319a48cf51b7805600bc53f865d0b5519a604e80a10cd21b8a05ac57105ea031c0ae80b4a33f027405086e0a2e3178c8b2c65d0b4944de01c80350b6d448e4608046a23301644da4c758c36184c0ae81590c5e31c237bcc751c9d002600486f698cb175c632404f809e2e3a888c729102a16c286dc763106d3d4e3208a5b877a216a161c2c3059609ca358c2a310b118e61ba81e3082515de1229002883f1bc411f872a883b16840d3c42d0a1e118a093c7611b71013e0938b730aee0da45b9804f184e2ad44ab8a510d323d4c4258fee809f2dcc0d38c430772306c0278953129a25544ab8d971bce34746c08a5112ee1a647dd88590c4a306c31d8beb0f322cd4553841d16aa17b43c385a101b6039422b845f13e201b4115906b0e3910763128c1b0c762fac8c68bd70c7e0ee45b98b3315de2a94021841f1be2446c52483e707d20ba420e441f8c4a306c31d8beb231a2f5c3c380bf03c637d2027cb73034e310c60d86b117d618ec34c8a4b12ba0bd41dc8b73234a2d5465d8211009e19c431c89bd05ea0c4406390af16662bbc552858f127610cc20f871f22561db488c404f954a2dcc65d82130c761a6452589bd215e2ccc83c8aef07720bd418880c721b6294445e91a516aa02fc8cf8fd303b6296c206804f07ce17d487d855317ad296e522896b149626f4173840721f6444429185710c251ac652d8b73034e310c65d821107720bd42118bd70b0a214c5998aef154a306c44c87690d6217b46f88b550ce619ec33c8fb503c6448c31f85550d323b4e76986bea24746448918c5f07ce45c2358ccbb04220ee417a8311017e108c5eb8b7316662bbc5528c1b0f0e169c34c8433149629444cc88bd009e0b9c1358269095e12cc29886b10aaa103c1f283e91752317c8c8883707022d5252dcb73034e310c65d821107720bd4188842317ae161483c86f916662bbc5528c1b14b617b46f88b551f6a030c0f18fd30c7e234c8958a130af611ac2d88f4d138e1bcc6a087a910b13f4e8a3869894b702fc1dc8b7316662bbc5528c1b0f0e1a648cf8a4f14a215542a989eb117a46dc35c804f119a076c1738c5e8f0f18942d244238eda3f4a0d3c3710f0e306c1b891850c56108c0d34577824e31142bb888d187d18e62b78bfd0bc2444c2e38ba901e23292027cb73166a292420a8a5b16aa074c0aa8a53009d15de5b98c4320ae28d46cb857714c6309a2bbcc450aee18e288fc841181918e660d8b731886415c51a8d971a2228cc61f8beb05ea0dc41d68311018e459488f8e55042608443db8b3315de2a9441f8c39108218e43908c0d0866192e2b8858e8c7318e42c488cf12721bcc453457796e6310c1b88c4505ea0eb44118a35147a28fc6cb8d81117a3954325867123762d5489b907517520f942bb51bb875a2dcc62183711caa306c09281e31f9629241c683e307ca09a45d49049026944de42090048c97306c5b98c4306e231144118a351b2e16145778aa50c962d5489b91bd181a46ec5fe51bd8baa2dcc6218371075a333461382f5062202fc41185a50b4e28f4312845d13d62b7435c81d302aa05340888386a3770eb41b882f5198215e451a8a331272365c4c08d1d1caa0c448bf85b1042644fc2129054a26f2d541b883ad05ea46ec2ea9137017e0c4464c9056a3770eb41b882f51c5227a45aa858515de2a9460d8bfd198228d45198d971a3a39541888213017e44fc89b85eb17ae46dc06988e518e646e623591a0a36f07840c486b88c970dc41d68ccd184e2ccc5778aa505ea391c6d181e3223e28d451d8a33147a28fc6cb8de71a3a36044f588bd1caa0c4472d86bd081e292405f80c30a020f941f383e904d609a4325912b2322) (ReplayFast.packedGroup 6 0x28fc36e888924fd23161e185db005600a4007800d001605346988d8f03a629fc4d5840f0c623c5c4bb4217954e20f4007800d0016288c1e18217154e22246b08a670be64a649668a7e80cb0f0c0078065005a25e44bb89511a820c3c633821f0f324aca10bd29914fe29cc3568d6114ce0bcc1aa800f001a002c4f992c90be229ec5538df7104a28d45198a3f1b2e31a445e90ad258e085c1f58a4308260794486890f118a4292963c2f306aa0fb407f833a842f29cc1aa929914fe003c006800b13e6358453392c90be22a9c6fb88251466347453d856f14c2296410b8c5f08de16c433e9129908e26aa460c21b2251085e539835505e64a6453f800f001a002c4f98d6114ce4b242f88aa71bee209451a8d97215a28cc68e8a3b1bce29ec2b78a6114b2007c85288c1118a235c23785b10b6e149c07e84a9087e10d44678e67077e085c18750ad878242b2852c825146a3444007800d001642941e192a49bef29ec017802d0e8e1d546fb50a5904a28d451d8d971bce0c4418780c714c2296400f92c71cce084c10b804521494b1e530801f086a11ac71784a9095e1404963804484cf099c53552d9904635ce6b9840ea14b233494790a4a5ab074c0a652c9801e003400589f314e635845338355005600a44118a33147e31a445e92d525924b5e96b814ca59329cc007800d0016074c9648e5786aa0f9472b52d594e60d544118a3f117a28cc6348d6114ce00ac014800f001a002c51183c325ae05340e992d5081d24fe49f82eaa5af29cc1798355001e003400580f106764b561f289b3255721245534fb394c2296400f8e2f0e223ecc386529d8aca007294ccd612532299a943c1bf0245358653992ab0016003c006835505e635844f9928714464b4c94e52cb887a229a943c00b001e003453983551ac227cc955862525960bcc007800d0016476c94352d38786476a955ca73154e002c007800d1ac227cc41e8a231c4e350c6284e69a4de288a6b0ca7305e60d54007800d00163584545926f1446497c7348a28a4bf0f0c066863b22bf0c444a890b79496389a734ca731cd20fb41f5800b001a003c9378a230786358454583551ec64ad42f48a8314f642dc52592bf1c4d44ee33c913aa16f03ec1798a6114b2007c4a8895d1392481c187833d241207dc733915f18be11bc7fa4e6980160034007926f14460f0c6b08a8b03c629cc1798355216e103c5148979256a25746458a829ac329cc1798355001e0034005925f150603ec955888f255a03349678d6113820c4473486710c4a25544f18d810bde04c40e986dca55729cc92f8a8301f60bcc1aa800f001a002c51183c3255617942f78a7f14f639a6066856f24620c444a689551a3a360473452ab801600340078a23078629cc92f8a8305e60d54017802b25a6189495589c1819a270472052d3878629cc92f8a8301f60bcc1aa802f005616ac53f80cd1ac20c4433889551b0204c40e98aa711121b72967c00f001a002c1e183ad2592288a92fc5d91ec629fc183800f001a002c9698a2324be4b3a969c125111e4b461c28834a59f0f0c966ca7305e60d54007800d0016499a965c3ad2593210c4d950f5819a43d2863c02f005a431c38f51c5843e1d648e251a3a3462162963c21b119931f6017802d18f94b164c488c1008e033422352c38f4a42642828856a583029c0af52bfa5122a2a95ec8231cfe16da95dc02f005215942eb84d4a573210c5114705927a206c4c18d1f12ae28d42c983130e0a2092942c02f00564a128dbc00b001e003451485e7236d3d2e32e8f4aa56f28a495ac5d31ec54ace8d48a8ea49f493c51152b18dca3d32957c00f001a002c2ec85f30bde2a0c4e98a7b088648c2956c00f001a002c51485e5236d4aae2d38a28a5530d6c8c252a792c60cf2952c83d14454a8e2349261a4c2258290ac57124294a7e3568e2b253d4a8607f85b4a53f2a2c007800d0016461434c929d94524a6e3128f4aa42b033490a52998bce3d8a94bc93914654a563528a6ea1670fa485952938ae21642948c41303061032947c4ff0a0238ba0c0d28f081e06140c088b6a51f062c0c388b6a51b177c2e3528b87723f0a944c00f001a002c312863b250f3d2c51452858cae16a237ecd410dfa215a941c58d062531be3ab8c6ea5031f5c87f46fd9a22260c37e858ea4ff208c4f94c6f86e2087c3738c6ea4fb1d5c10f8c6f98de208293dc1d302953cd6015802902aa05440e980f11e6949e60f1840f12f235d475452778e7a49d63a187e304b13b8e37282452006256c4af8d891a9e379c503870904e612cc395879905ca153c7715273821e07c2938c6e90dd631ca87ac21f21ea0c4a937c83d154d47162218cb5062620548e24ec1801e0034005876313a23b044db5131805600a4898526d902a164a935c6e90dd631c2934c6df10521b6a933c831221700743b4910b151d49962f28f62a4c724f4930c947134d497e449801c9ac315bc0668d611ce949760aa8151037e07c28c7c4d1231e135292dc1e31c8249666b486b8a4af1bb47a652559a2a163a885c00f001a002c3b1876f13a226dc8858a7aa4a7111421e8c70a4a324e45224c818ade39d46408e3ea49f21044d5524d838607c2925c7a7078a2182782c5cf0b491ed61108f048f671ed43d9806ca4930914377833d01fa229a923c383248b)) (q (ReplayFast.packedGroup 6 0x2a2c7a5808f0aba12142674f4b801e00340058ec113e63d2c53f92e5008a4b841a58a3d1b024b52047c04507ee0fd404746f7801e00340058ec113e63d2c53f92e518fa2a3c3aa8827146a36246888d970ded37861f0800d0016003c016802b0642275c76089f318fa2a3c7a58a7f25ca208c51a8d891a22365c6f08a7b0eaa1bde37b8a6a9bc33d2c53f800f001a002c76089f325ca208c5198d1d0ade44c40228de108d216dc96f80f115260d2c1a68257090e0fdc0474de18b5a0e3c017802b0052133c26885650bf23784545814b01e24bde9768fcea5bf4b9463e8a8f008a16dc7be8da781e2369a1f0c84307c14b56022800f001a002c078811125aa274a962c1e302610f86015802d00c6018419383e0a26300ac01692df25ca003c006800b1d8227cc3a388271476353c51a8d971a2236247a58a7f153644c453552af88da12ba898c74718fa2a3c5308a59001e003400f800b043e1bdc4f1876513a23a548ae8445087a442c17c82f718e6229c8768317077e0f0446750ed98fa2a3c21e8445043e298452c801f019a4b14876829f04e9442e63e8a8f043e298452c801f0626085c06690ec8def31f4547821f14c2296400f8443196a434c84c8815102e1bac37485090b2642b410b86f69d8331f45478f4b14fe003c006800b0d4a275c8988a8b2216288c4478835106617cc2f785d913a629ec54180cd088615bc2c989bf191a3b02885d2e51e9629fc8988a8b154e0034005800f0d4a275c1e18c7d151e22244248a7705ea4abc885883aa2630034005800f0d4a275c63e8a8f1e9629fc3568aa725f6299c89892f70bea2a0c53d8443107a288c31d8e2f137a292c97c52fb954e0034005800f0d4a275c0228f4b14fe4b9406681e325f60d2c078813111ee344495292f18c764bc297dc04507c60fe48748a769d833b0400e52f780c200ac014925ca5e3497c40c8e3e9e973d2c55352eb81e24bc27a5c00f001600347a592eb13a61a944eb92f5254a2a2c95a8a83001e003400592bf25ee4be634c88c4a5ef078c52789eb25c61ae297ac5e525df222441a4f4b801e002c0068f4b1446003c006800b13e64b944118a351a820034005800f0d4a275c94d8e269e973d2c007800b001a4bbc4f952f3913e368a978c3e306954bbe005800f001a1a949708e69146a3504006800b001e275c9778ac11c4d4bbe1e18c7d151e003c006800b146a3504749884b13d94bb62bc86730b6937860228061028237840f851298ce644a455352eb8bda3d8a898c0450bc244c2974c44325cf18ec71752e5801a002c00783530d4a275c1b489b6a5c7003c006800b0ce644a2970ca6b18fa228454752df864e29ba96ec56f0b6d363e08885db1b1d4b6e0f786e0a5af0b7412d50c7801e003400590c70086278c2f785e9151629fc96ac1e3019a04c2863c133026a03340f192ad151531f663e90c7153d4b3642c92959a8225da63ec00f001a002c00e800f001a002c4db929518fa00bc015802d0e421e643db8a23104228d46a0885918ce0eac1948a6ea52b0d4c1b89294a5670b2495952c983fe07dc18752b3857e1032954c75d0e3d4a7e75285b6a5330bfc2ba8982a4df14942ac526d94de499e015802d248143e635f85270aad429621a8c70a0ef110c9368e3a808b01145534fe181f642d2724c04312b6257c4b08d111bce36044a38e2f214204d485a86250a9e074c7244045808a29bc015802d0652018c030883d1ac321241ef4cc185f62312539c02b005a290e1e98328921f189436c453394c2296400f872f0e5614cc62f88cd088a457438482150a1243e42c748c78c62216a19bc88d1b3d099e2b886310b210116553800f001a002c02288c4842f0efc83b4181877e0c3c032c29d0819011653983371506085c5458d6114ce0bcc1aa8a6114b2003c006800b07ca0eb40328a29030217b42f589f314f6208c96c8a35147628cc51f81e103b6365c6f38c69117a3d1c188900306761034052825f04ce290c06988e511d2235c463804522b50606005800f001a01947b18a2880cb29cc1f282171516358453382f306aa00ac014800f001a002c2c28181121e2a7c4db8cc1144618ec792806501e24b5472b4cc1801e00340058181121e2a7c1d68a7305e60d544409266921f0eb453983e51ac2299c1aa802b0052208c96c8a3303a631a496b4181842e2a2c007800d00160604487895a8303358453383371506085c5458fe119822a7c2fa8a7b14e60f941798355001e00340059003067603f4952856f075a298452c801f0c761a645258a4514a226f44a8893b12ca22f40c08e2f1e8e08041cf843f086a0a646384fe1842e2a2c007800d001628d4487cd41107a288c31d8698866f085c5458d6114ce29cc007800d0016243c53f83370bc227cc9558a77255239a219bcd6114ce085c19b810f00c200ac0148f35829a49342e34f178baa169a6fbc63b1c4d0cde19b8aa6921f17547b14337842e01840f88a8b1ac2299c53982f306aa00ac014800f001a002c41e8849108e3f845118a7714fe0f0c31d890f253e389c54f8a4b14a217844a8895d117a0534187840d01e226dc12f8336842f2a9c10b890f94e6003c006800b07ca231642489b2842f29cc179835500160034007926f14460f0c6b08a67042e28ac2ed8f35154e1a3c46280f1027e0cec79289630c4a) (ReplayFast.packedGroup 6 0x2c22189e314ee2a0c72080290bde2a2c95f8627249d00a663e8a8f25ca04b4549808f060e04941c6800f0016003422189e30ece00bc01484d51536159454592f1066e288a53bc767005e00a424485dd09a129ce2f788308def0efc11083168a6711cc190c5790ce616c2163c4950b9904b637b8a83001e003400589b718fa2a3c0178029025a2a2c29985850ade0b1c53989f3117628d451d8a33147a36246f38d1d13d60c844e985f903c6499c4f18a770b623e5c35e4a77801e002c00686f7150604b48948a8a94e71bdc54185330ade04b4545800f001a002c4db808f25ca01141bf838113ae274c06681e3199a23dc4e389e71bea278c4b792e3154d25be047802f005216c435e84690a9e133441784ce8a6704b454586f7150631f4547800f001a002c4db874d011e0114017802b145214cc1bf838113ae274c2d48f63043e078c31285e914f611cc4b78a23250a26ac2bc8673140216c24b7c00f00160034022808f0702274c1bf89d718fa2a3c5308a59003e481485b45338016003c0068a29025a2a2c37b8a83136e023c9728c7d151e0114530801f13e622ec51a8a33147a28fc6c48d411b2e34744f588bd0a6626ac9428a2312de04941be89d7043e3a541e187a50f4e0c5c1878fbb05f241124b7c00f001a002c4f989b7011e4b94022832d14c22964015802d13a60e340f192890d7e0ca46d18d510a4e0eac33d8a49081e0b9c434c96f07e514ce007800d001627cc545802f005615e43398e3313c63d8c2f592f313a504b60478c7d151e003c006800b14fe26ac0968a2924ca27cc45d8a351a8214cc4eb838d236e179c51191f70c4a389a299c00f001a002c017802b005a0ca42d483ab0c4a197442d8a22825b31f4547800f001a002c4db874d011e4b9402282c7025a27fc64689571476209c54f837f0702275c4e9821f259d0b1e63e8a8f0e9a023c9728045001e003400589251a9e28ec4138a9f06fe0e044eb89d3019a3332096cc7d151e1bdc5418579001e003400589b70e9a1b9404792e5008a298452c801f0642274c734821f043a0854537837f13e622ec51a8a3b146628f451f8d1112ce281c68e8d81117a339493685331efa1cac23b812d116e099c319862f144623347278a7318be31cc53b82cd058e21a4181839e825b31f4547874d14c2296400f80c524720b9c1668273025a104a299cc7d151e085410e8a6114b2007c121826118be235c29980cb21fa18bc4664e69801e002c006832118fa2a3c37b89b70e9a1b94392808f196a278c7348a9f0bde4a747ee4e6998fa2a3c007800d001626dc8ae843d088a1d34372832113a61bdc541857925ca298452c801f117628d451d8a331a22281c68e8ce524da39a439591071f66434445b8c5f0c662332734c6f7150631f454788bb146634749368579001e003400589b70e9a1b9451d8a0719ca28d46888a6114b2007c82f80c504ce39a2936c0f924d906ee0ad83e903753ece06280cb04e209bc0948fb324db19fc85a432198fa2a3c007800d001626dc3a686e5011e4b94022838106fa27cc4eb88bb24fa087c51a915d196a365c190510785d208741374fb398fa2a3c5308a59003e0ba41738269220e3eca299cc7d151e15bc2c9843d0e9a1b945308a59003e04cc09b80f901ea077482f827104e608741738532a4cf1d34239910b888645f27eec061005e00a400784d5099a20ac24d8fdd01164b6a876c56524750c866668507087a43b4190910a999b31f4547821f1b12365c74a915d062e0c4c15283c125a91bde37b8a7f908e2a9a37bd2ab14ee1bdc434c3ad24d91bde007800d001626dc4d592ab14ee499c63e8a8f0dca4b946668a6f0dee1e9c73446f7801e003400589b713564aac37b8a7724ce31f4547874d0e4a023c972804514c229640178029003e0dfc1be89f313a622ec51a8a3b147a28fc6c48d111bce22f48ae821510d229fc2b885931dfa032c06285090c4e23347278a8b18e63d2c4f185d7255e11a426684d10aca1dca957cc7d151e1b945308a591efa2454121825f09ba317c1f4840c9e97010c957486980c60184017802b005a21a237bca7724ce31f454786e5011e4b94022800f001a002c3838ccd14de0dfc97d89f3060208fc45d8a351476260c6a785710dee3d2a666cc7d151e003c006800b14c60bd4666894d12722a7c2b892b6a5f729dc0228c7d151e1b94047806300c200bc015800f001a002c016837f06fa27cc4e988bb146628fc97d8a2910d316a4194886907bd499e63e8a8f25ca4b845379267154e003c006800b011e01141bf89f325ca3f0c95252fb98fa2a3c5308a59003e15c4222843d12720c0c45388cf0c66056497cc1dd01960632970c3ad05ea28ba967c0cd259e0c5a96fd2411f854ae61e192b8a5ab31f45478a61003e141c21e83211c9d4aee08c83509e9728a47a589e2a3fb0bd446251318796032418b4f4b8ba23d8a760c6311df9378610f91c5102e32d237bc7551efa128413846a598fa2a3c10f800f001a002c84c870d22ba1e643738a9313da1f5c80e873f08d208e4254826f0a9e0b9440643e1886e1ba4386432194b2007c17c82f718e5023e007800d001600740478a77001a002c00786a513ae0eb476089f318fa2a3c8fe8a6a811f44c4017802b0052003c006800b005a0f8419089d71bc228ac37b89e32576))) (q (q (ReplayFast.packedGroup 6 0x163a388cdb504cd080657a8201163a38f45888eff1e622c447418b310142027403f807d01021b6c2eb8b090eaa110c4138a351b1234446a08711199e2c54318864a999f3a0c598879b1e4d1c4622187551c7641dc42c88570e221ba437586430542333a100cf311622028404e82010bae1b6c77fc68f166908065848af51dfe01f403f808126260804494c929162908067418b310ae218c44118e2d146a28ec5198d111a82353c2c788c710ae10cc21f8435054a1c6c3908ccf0e8e084457c804304e208040ff8938a62b084413853139dfe1e647418b31262301fc03e80811f86208c1d98a35160a350442b8631109e2c52987c3b310b14c361e2840ca6170c9c05b8a9e9adf0dcc8ed80cd1add4c2614f840ca60f207c64d870c893746c424d53058142026c22e84cea607075c20753019a2237a297fc79b0e154bf62218b08a5f73c6442b52f39aa22c1288cd1190aad4b964d78556a5c701fc03e80810c7618c458c868916294b562b78f1ea59f4a542074e019c022cc295fcd1d1c654ae631d92b89ddf028404f87990f363bba95cc4430e1232345268856a56f02fc09b52b58bb219a28ddcb110d1e46ea958c98312b6322a957c3c31f854ab6234901c860b22ac18252ab825209c294ec4930e794a6e219871aa51305540a980b70245378e2198de310ad4a162ab86bca4ff18ec3138b3110822c5293cc0e70b49499638688170625493e1d98b9093431d6410f89a114c548de1a692d7069548360cf8e11003203b28e1c327064606748e151ff864647de1e783d100d9471619383230e3a1c7c0ce851d23870ae40365111996e347488851b78706012a8d3c5f70096133a8d0c5d30b4144a628f81a100d940ee2bf903aa1fb188c42781bd031e05c286cc7e10d1a153286bc86f0b521c6419450d1a4421c32863c5650bc61b62855c5cf0b890e4e3d28392a08b421435a86b90aa6060c63b4fe99602004c008801514493f7e7998ced039a046a7eec64d1e093da65df8f69174d3ece01380250e213e5e39f873d090609540204f85a5320bf44534f7b80b228543d44f638dfe4882747c0cf1c2a35a445b49d395ea004c00a801113a539b617992b09cd30bcc1aa83389c2b078431e86b89bf3072c08e48c9833a03aa2bbc47d06720cec12280fb169511f65f98577175d098e2638e10809310cc4118a3d13d636045198d1d1476281c6a78a351b1216b40f181250b0a1ab440e8aa90142026c048807f00fa297c04085a90b4202fc2fe8131026e127407c80f504c62c542bc86730b623e0c6d18dd508d214143168447099e26244c787471322232423e86a50091098e21985a90b42212c1314dd588324682005c00b246d361e00591c29aaf002c8ff4d49801635223d9c00b0f65346e0058d56999b002c86b4ca9801642aa63fc00b21b131f60058fe8810b002c04240838016020a01ec00b0079021e0058086807f002c01f4c7b80163f7a020c00b00812af60058abc954f002c7c247c780161f1a330c00b0cc11eb600587ac953f002c7bd4a9b80163852549c00b1b0d2a3e0058ca89517002c63f406d801601b2541ce8f165129fe050809d1cd929ee28e846294df0de493c4a6b832605c2533c6ed12750a3e155828e94c3149c9064a5984660ca24ebc3c310c125be222843d18f51a963728129011e0efc35248c58b6e14c42da408f996628c404746a5a0be317c137829f11990efe12190d10e5504b60e986de82530874047c21518e1018e10c82f70625011607d8130805b1dbc539402b8bde4102014cdd50b25007e2b7800f819a29da006d1a71975002e553800b001e003463e8a8f008a023c00f8a6706fa275c4db821f070227cc9728757104e28d46cb8e551189007e553883d003e29bc015802d248200a2030c9af005f010c850926f095d00a6007800d0016288c0478045003e29bc972837f13e631f454789b70eae209c51a8d411d2627b40318061005600b4194884d07bd007e092800f001a002c0148a29003e04a44bc802f077e288c535800f001a002c95689b715160ba452441299aea27244a8892718fa2a3c00f82210016003c006802914520494972802f077e1bdc511830f250a20644d58823153e4ad495689b715062a2c17481e30ce64bb4524812912fa09d44f5896f1bf1007e005800f001a00a45148125025a2a4c972802f144629fc4fc88f9124e26646ba927f0016003c0068a29255a2a2c00e81e318fa2a3c007800d001626dc10f92b51506298452c801f0ec60cdc2f490c714f637e407c80431bea1a948ad827104ea032422082bf18ed29fe005800f001a00a45148125005e288c94289ab13d229ac95a92ad15062a2c0f1867325361ae2535c125060e0e34047402f860e04b4549808f005e29ac5258c6694d7023c0968a93060e00bc972800f001a002c6ba927f18fa2a3c007800d001626dc9128df90bd23d8a017cc7d151e003c006800b0f321e6c54d89ed0fae0114031800f071a4ad43b1901d0e7e095c177880d1f1612f47b14029819a31f454792e5001e00340058a6b043e00a44e1895714c60c5c95c89b280534b940968a93019a29ac0478307024a0e3401780290b2529de3ac84431a363782017cc7d151e087c007800d001620642b783131456254c53b8c8d238a29ea014cc7d151e023c1838125071a04b4549800f001a) (ReplayFast.packedGroup 6 0x17842fa863b16222c242b78e211c79119659a849b08ca3a5a71ec8fd1641126e73880f3966a03cc729849a915b039c2d4449b96622cd424d8b2d115a2a0e59a881f146a35049878ee681e72cb459a8e3d0e8e2a0c0794e3d965a3a0c5988af906ee209c2328a351a8237f6987931e9a033efc40f4b258786489452588589353005c077488387ca23b2079c4d9165101260798e831662119404e8b19009232345268e5d166917e64238b1488cb2cd47778b2881e701246468a3b01e62c8459a88bb1dc22cb2024c0f316421b9459a8b291d062cc40248465110e2cb43a48cdd09371e6c98e446596622cd4777904f09b1012659a8845009104ae207841505820baa024c12b1e623a0c5988b250f36119459480f316421b9437c80a1013602042fc8b091dd2012426c874709361c22024ce8316621e6c59480f316421b9459a8887165a1d2440f8709146a012477d45f99d062cc4592879b0df211940798b210dca1d2c38484331105126e219849b0999119659a883d161a2ca40798b210dca2cd45988465110e3bbc26c87470ede4bf438444d9966a1be4050809f10221f646fe4465961a027458c863b01e62c8459a8b2d117628d46a0932480930de4219809d1632189431d8b0d2362012458840f389b22c247a480f282eb005c1048a9e81e729fc07984d916122cd409286f91c960274050809b00be1cf46d484830bf2119426a40f389b22c24798807f00fa020453f8b2d1fae2c94079931b1c7a095457c875702ea4274680821f0dce2cd4050809f0e162ca43cc87df0eca20320bacb350df201f402d8ee913522ab407083451092211c0ba80bc9dd3113c44140f394fe2cb426c8b0901e62cd4580931325e64c8c5198c691dd20cf2991d31310454c66179833c9faf211459a4a7f91fa2cd226cc4d91651220e2d08fd70b51136657c8a7f26322cd44528b2d06f2209c51e8d811476353c51a8d411a22362404e8b1903c6220c59880f30086441c09a813704e2029410f84d926464c9679f931ca647027458c809114be18fc32088b111d2035226cc09d16322aa40488a5f019618ec26c8856a6332cd44528b2d14fe2be41bd8d01013e028459a87df101e1e644528b2d14fe4c8c38587091c7610cc98c8b0ca6472cd4373931d908a2c9298ccf31166a1684422812a94ff2cd43aa8b2d11fb2ca4452c88714fd03ce59a823901e61d1c725873e81e723f45809313013a2c6498c8b0904724c743a2873f08d22ca43b18af9165a08f41208043104a28ec51e8de71b0212c42578553086e03cc452813481e72aa40488a5f01ee03cc63048a5813a2292990c6eb03ee1c2a98ece4b166923f659a8e4b263a2cb411c88fd0e7d4c7e4b68b04a63b4c645848af900862cd471e8755013a2c6411c81e3104e28f451f8d81117a04d4078835107c60fe42078b0507663a5a98ccb3504724c6298dcb35263336bc594531386c62be26d7c7df1b5d4bce07880fb19da2c426c2c33d1b0a09c27e3c2f31f8d4b8e00c80eaa5571d8c39e522b823a48da8ddc5ed21b53e5691d922b09a50a7e14f82a50829140e28485030d7d3cbe47b81369e571b943954f2386d64bc277bc79b0dce3a4c38583ab04220c8a778c62b1e7d3af61048232813b027459a4e37830a103a04ece370139219605f831101ce2bf2334c3c305e60c42100c7991f290276050809d10ca1b7c1008689166908065948201161a19a42e78b1100fa01fc0408b150af23a0c59880a1013a219436f86ab0bca2cb42f18b090bce2bd43388aa9013e024452f8ebd103e28d451d8a331a82353c68e85b51c6616c48dc80f5164211a41bc87df1e5e20443a2885710b21d7411c818b0c6a2be458e8043255521961008b0d0c9a219275ec0a1013e3bda71cc1b518ed261e77d89c6921715bc77e4715878e138e322885a872b190c21f858e8403080459a432f870220da100ce370401080e34786da84032ca474180a1013e017402f820304022c843ef875d1de2203a100c20309c6080433485f1161217cc59691bb1d062cc4197839489c73a0c59880a1013a189497186de872b027c050880f0f321d1c2b78e21163a1eac38a8b2515f20e5451a837710490e566888d41144e164442f80bf06160eac795432f840219a42f88b09237611cc10187470be62cb42b780a1013a026c3e68ee51e3a1ca43388a031412281c36f8d11128e28ec31285b7104a16440788353017e052a101d1bb040219a42f98b2d0be22c242b78e831662028404f809d102620443cc87cd0fbe1f647728b21164a11cc3a78f1d0e5219c45018a09140e1b7c6888d41141e289c4a38a3b0c4a21942c7878d0f1616dc412859110be180421f843504060e5429684e3014a0db41978987121529fe050809f0fbe3af2100caf51e4608047548b2c84032cd471c8669040215bc57a8e831662028404e807f00fa020479885ef0dbe29fc584867125c62c5497989c71c6639d42da8b21160203c49898a4b137a163c720844315fa2c741bf93178ebe20ca989ce271aa22bf458283f91aa54bce2b78d111a8216442c788c710ae10cc22183ab0f322c7438d882f1cf14ad637e84489e4728d459a8e390142027495a8f230dbd4ad66a08b351d062cc4971884925e544260788d529e4f033418b4f118a6a442277fc22d065108065888201165a3c4495a4ccf9bc6)) (q (ReplayFast.packedGroup 6 0x119258ec36f163933be1b991da99d70ddc7f14af98ebe2be2654c77d1f991ed63cf87b498eb15c463a4b31902e3e12596c7591bc12c763ac90f482530094094496f804a25ba203c35d080d2c6601c9238962300dc82f4b0d85ea4852584c37925a52c061b8927c95f345bc8784af595223fc251bc379146d2af61b492e095530dac92f421786d2085a530c7b923c928c63a68a308843108480f4427884e40aa4e8c74d22b1271604c8a608537173c8b242058536081247ec2d721dd0a3e105828e914702ec90846838092004c008801513a10276677809b8092004400a8013157902060248da480ff004c654405d8c76016e6a28826809301745848049163a3c4c02d868280fb23fc4e1405b810201fc03e809b213a012458e809d1632016c1e1879911461c7458682110c7623f45808dbd160925b6525885a91fb016c3cc88a3161a012458e871d042223f457a809d163218ec040807f00fa026c84e896d1c8a2cb24b6c05d1612012458e89458702294a47ec08100fe01f404d909d0786027458c836b019a0c5c68a92f0916710cc39148a380ba2c240248db91639026e04d88b315f2026c6e0835d1601136617d833c81430bec513409f875602fc192409b8d06026c5968049163a0174584805b10461e6451a8dfd0e3610cc22e84d91619026e47e8b0100922c7402e8b0919d61db4586809b162215bc4518a5315ea0284598809f138a344a451cb11013a2c641c18af503c6012458e805d161233ac586876d01422cc46898d1113ce2512050c0492199026e0248b1d00ba2c243b685dd1062228c0248b1d00ba2c243b680a10136177426a88fd160210cc6758b0d166213644bb8aa891fb25b40248b1d00ba2c2422e88fd00922c7402e8b091e261c6a4b6c96d1662016c3cc8b0d1b822cb40248b1d1bfa1c6c2198d2109b3027458c863b00fe01f40408d111a82163c6a8857109b125b60248b1d00ba2c24789896c9bfb012458e805d1e262c224b6cdc1165a2c3404e8b1900922c7403f807d01023a7c4208b150c4e208c51a8d110b1e10cc4b64dc180922c7402e8b09013a2c64675876d06fe2c347e88a5316222bd40f1894513d226f47008d1380922c7404e8b1900b618ec3cc929b1c5d2ca600b822d153d251604e8b1900fe01f4040809f24fe1ae204fc09d128a2c6202ecb2900ba027c5968e6f1a25369e47c8927026a369c1384b3587862c161aa8eca813f3a0c594805d013a028404f881d160a1d1c6e0889710252c1640f8a351a822cd404e8b191d062cc403f807d0102211c4248b15160a37263158d509b832ca402e80a1013e1d1c3a78dff1019344e0248b1d0142027c6894d618f4231da623c04306ea09d2590cd5b0bed2bf6104874292db1c6c47ec05d165117e61fc8348874f04441be834c8123005c075405d80922c743cc87b700b9017e54f930b002e48da02ecb3100b723f46fe8a4b1aea3b646fe8a4b11f226f447e809d1632024402f8b0d0c76214c02e805b0bf22c041bf83a7162215bc2c880bf064a25b41ef43a796020dfc57c8049163a027458c805d00b616b47e88ed11612078c0218137026a39e407883df074e354a2fcc8fd1bfa294445e85f916222aa659a809d1632012458e8849160a0f9488d8b2915ea1da452fc5e11e8117e6048885300be027458c8b0d0c7637f452589bd139201fc03e80810ade164405f8b3514be0c941c18af501f64bb42fc4a5f80ba016c6b048fd813a2c64048805f161a18ec429885711fa22ce4598b2c91fb292c4de835300922c7403f805d00b62be41ba835d1da22c0445b80bf064e0c9411683df166a0fe41a488fd04b5024603f807d01024274048836915f124a64de8a4b10ad024698f8afd165a020403f807d213a017c586809d163218ec1dc885f149626f44a880910ae224a2048c2f507720c440638cbb042242bc04e8b190c76012458e8aa90122297c2c784330e3e1db45848af9072a10d48954afd80be4c445864a838c763bd253fc3b9234522960668359062103ce1dc885880bf012458e809d163201fc03e808100be2be4079874714fe2c844528b2d0eb62c245948edd08ba4c142448dc10bd6120c57a84ef223a28d46a088570c4a18ac2d48b15013a01f402e808100be211c42786a9188e188a452caf901e6229453fc049163a1d443a98b2d19d62c22079c0f315062cb2432ca351a824c3a079caf910ca03cc452ca7f164103ce59485d301e62c4224dd2a7141503ce0248b1d0ed233ac584847301e62bd4021809d1632028404f81e306ea2cd4443883310221f347728729140628246a08d8118ce126c73b8afc90cb012458e8e891e7113667948b1489373cc409b8135017e03ec7ab8b1081e73cc40248b1d00fe01f40408e4d0bda4274594876918ce0f0c1b48a4b12a220dc1c08b010b4a0bcc4324049966a03cc770804888cb1b9495c404988ca03cc0248af5166a027458c807f00fa02047418b310936427459488a509b21dbc5908af916123a544fe8d1f1b9217b42f08b0d25d22c426e4cb3501e62ca44528b210dca3a0c26c876f1612373c5988465013a2c646e492b916193726232808100fe01f424d909d165203cc57c8b35114a2c8474a89ff12ae087c798804915ea41342d28835160202fc1a98dc889373a0c5988465166a03cc0248af5013a2c647268d67161a) (ReplayFast.packedGroup 6 0x4f6e9ed8bdea7db1c346548b87043e2daa9f5cc43188a207c64d8fd8a7d3402441353df988631145f593df18354f9e1778897101d142e2858c2aa7cb3a8c60f86ed18394f8e9f18bfca7c34f8461e53e398364b9c5f553e197ca30ec60a93df8c763bf29eec63b18294f6e31d8c0ea7b31b9c98353d789864f5628a8460a7a71b9c90e53d1985e18c46014ce18ec633829e7c4730ade12a4668893ca79b087c1b48270a7971d247958d0510414f261f783f118bd07660ec86b9036e04d29e3c243278b1f44395538580264e128aac5a9017e4552286ce2f0b1e15c45f6444d889a133c28684309a07159468153c38bc64ed29e0c30312714e8621993a0a77f04542e653bd8baa49e24b8c5c50b8e12440878d56913b21fc41e889c87e725c41f953bb81ce3c5a823c159208d4ee634f93b8827304e493f53b98d3a01fa9dbc83d174d4ed63b09210a76721fc9cc835126ea4daa9d8c69f0d3a21f443c8fe701354ebe60a862b180d3f9e12b835122b2170c7f353ad868e1d128e6d1cd07414eae08885db0b8d4ea6480815ea74f3234386501f8ba2407a9d2c3fb07fa0052075c5a7159203aa9d1c21100194e7e364939ea74318942d0539f8d8a16829ced39722b20fec43d93710e893ff600a848b1ff94e6e2478040a73304649a65159a72e0d448ac934d271600f29cbc3fd25754e5621a8c74a7270f0c207539195ba05329c7c1e318354e366f08742a717123c3a2538985a6203a9c3d05b0e2e4c2a9c2c011002a27c29c1c06505d209d2881c1dd22054e0608b85cca6ff355c1a6537d8fc21f8c6ab537b9022202415982eea6f3246c46753779a86231a9bac69f02321cec2e653738f8e20329b8c48f09220044020536f833207ba515c0150022004c515536d8b9a124404d536b84ae33342e65369814a04129b3c62b1da934fe1d9911b1a7e25da937c4af24de12ca7cccd57022e09447cc803ca6cb01b422f85a0a6c301a40cb9360a6c70f7c034819903424d862b486da953f2a7c076806704654d7e6a08fa4a6bb0dec02188271b0604ca9adc8ff14a14d661bd804319ad4d5e39f825701394d5629d8492a6a70bbc7c553518bce48942d2534f845a0c9a9a6c7eb0fda355a7fecffd0b994d2e0718324a69318c430c53478ae2189c71649199eae46840ce851d00d909361e192b3081a0c3c0c0825f049a2464111534587023cc29a1c5d30b89487e371921f0db14d062f4876f1e814cfe1568292a67b0fec99dc25706914ce60f583fd021a07426a6ca630dca3532830c73f20c21d0a146c28d00254cde12a8778a66b1d8404e533389b631da762c3231d8a0ca2998c37716c14cbe2398f4ca6130a94984406585420192996c353064e312a995d32b16ce1d4460e532b8e921d5c5b45129984a1d5c5b84049809244a28dbc049236d470e02491c2a3ff01248ff51a78092469a8e2c0492389002e024800a9b0f01246c34d49809235223d9c0490f65346e0248d1a999b01246664c7f809231fa63ec04918f9004e0248012802301240084015809200527fec0491ff92a9e0248aa68f8f01243e34f8980923e22330c0490cc11eb602487ac9c1f01247074a9b80922a6a549c04915252a3e0248a8e809b01240264c9f8092327a036c04900d94ca62b79327a52e208a636c751048a31b441053258eca1f842438740a647012403f8011002a004c0208740a63f1b943a48708a63b1eac3cb531b8092196432a806ca627066492252d386fa039c969511f907a447a97fc6e725fd4c461b59206a60b0adc194514f809200548a752fd80922a9c3e452f3996e31a48f2881706794bc65cd824518214ba636e86e10a2e15a2970c8931ebd47de02491f6a5a7491419392c1856a4ae60d083de86570ae415b832aa54f18ec79f404b80921d9c26784cb0bea012a94ac5c50b9a177c08d5151809200548a84dfd80920d343a18dfd0e7d3ca6794911aa523171c93fc0b7023549f623885530961497e16f8258a47316942d485e308c54896024865b0cbe01b290ac0490026004400a89b2a423012422e912d0e361c7c564851f056e01b28f2c2450ea61cba8edc541085e13b28acc11706a14476044808d21eb124c878c01902393a260e28e88a1df1b7440286daa1b312442af90d8a19b04e482fc19703dd413e3ae873ea05718c442b50278ec21cfa80fc4850b893fc617292909fc70ecc4634919923e24627ebc3fd07f642727e6cb3113053efe30c861303664b02176c2ed101d3e563738c589f0b04540414f67949626f47174f498f32153c4044f399f2a3cc6024804a9e534a546a84f13820e020a77dc5690db13bd60278b769ddf0aa41774ee98bb21712773c2570e7d3b963738f669ae3110c239874b1ae13b862b78e209dbb1dbc2f784ca9db30bec74f4ed196ee0bec5ba4ecb8ce61ad2652c35519493a7e92888569d2f2ed410f8b5a95a32b445ac4e89817605c2741cb7516722ddc73cc35f07ca446a6abc0490022355a73bcbe1170a30447918b4a9ce31d345b64e6f9b222f743188bfe9cbb221c61e4e538cf62c42726c5390a1a15aa725c10f0b8d38f60f192591c7d3806066836b258937fe0248013002a00445114dfd8396327a6f0c2df00fd370608c85c69b4b2aa459d407f809201fa68ac0490d3e3ff400980111fd200fc01e83509a27205481344658e96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c28d84330e8e1da44f9862523ea1b3436791a9105617340e58404a3eb17148d4cc4305b33c0416c8d5117d2242c5fd49f38cde512c30fc19f280d0b4e3b880bb05a619342cc8657108e4b4c8fa84010c9a167c38b8747280a4c6c193861f06520d041a180bd055a083c8d489f2a5a7211c05d82d30ee21c5c3a38769080219342cf8c4327e246a632b864d0c4a0f8c9698329075650da262cbaf01f62cf2169c7710e2e02ec28d87471c22098c8d484b9098a1dac423884105a50b665d693f71df90b4e200851b27f2067c337806d112a1b840e0905f080a0b7416c82d305760f6c06c820f01094fe62e2851b08664fe4329942700d950a65c486991775509e44a86e1038207bc202938905b20b4ca1853f98cde4fe4a03c1a106514e261be83268ee3212c3b84c6b977e2e9c6178c4118d62dc2934cd5117691dc605d861d0ee120ae17093888ee3211c05d94070cae1664326862508661d1c41587710ede49a420088991b391dc641587710176146c8e494070b32211c32b864d0c4a10cc231801b285210142008899011620d43f88341284d50a63a3876325ae101420081cb199249a60278bb9176a2efc915c79b24d137a6613943b188920ae42380bb280e10cc32b874727d51dc605d851b2392501c32c8599108e171432b859f0c9a023404482e105ba0b4ca198de90032006c22787450ee210040f88775101e2b74415944f245537a605d94070c9a0234a19851b0b32211c32b862508c637a43b791f5a85210026f4c74705a60b8444b880f187637a4a0b91f4a86f207c51a8d4110b630645378b52a80f2104a0354358ade3d12a03c0bb0a36119c31284330e8e211ca0393eaa8470bec90e541385f64ca2a03c76f187a505c934c857149627e4a1151f59a82453642b8c3c8177212c05d50fda3ee0ca27eec361104102ee42780ba9cb31e041cf46c997822ea417d94128c43143c2168460898f3a24311447d972e11f45b040bb908202ec8a68847080a02348fa82d305b20b74170942b0e2e131c22b845d08be021472c85a5283a188405e85bf0e8a1aa436485e50ef1396607080df07b60aec03644c7908e50ac835914d108e101416e82e1011a131c72c943f0e8a514a72cc4c7108e02ec342944a898f211c05d867123ea453420282d305ba0b84046840128561c5c3a38fdd098e0df41a680f11886396468e8beb216a2ff2263d14d080a0b8416e808d287e1d1435484010c421c5c219874721fa0d4c1a19269098e13143b58451112a021490f93e181ba02f2934cc43104228ec6f38bd716e62d545fe8c3108e645f27eec4010d0a0e9ca198897101e43f47ee8c3ca1fb4c2c1a64fdd8e8e0d4c61d805d97d62f0460d83b300b902ee8a68847080a02347a891f505a60b6416e82e1080250ac38b83e308661d1c30086231082502487e85a50b0a115c22e845f286e021405d816b069a01b41a9829505760f6c1be8fdd0bfa1ab46218c450756209c7e18a35147628f451f8d411bce360445e88b523c6142489a8e3722ad44d689a8a649fbb3f74a1a8c3ea29b022c7a89410a1fb211c200942b0e2e47d41f18405011a0b8416e8f510c46055ca0490fd003202ec0b5834d24d250fc3a2914d23523324a03882f1056145436c514d86a61c5c219874728a60ca41be83ab281e07bc23084c7098a1dac36d8c3b27c2209c40c93f7229a28d28b5c2f522d549a61a987170e8e17342e384b9105e118424a940f0eba0ca41c68d8f1712013c5d68bbf177a2ecc1e1805ca1fb10140468f510c46502416e82e10e2e021487e81710856114422a81930e8a0ca4a2694530ed2501c2b49268a8a72fac5e08c3917fa30c45c78c4305ea0db4a28c6ed2651513e0a6834302a9513620085c50b9a04448b487690bb25012a25c04f178145a6a248bbf17d231045a98b8d05ea45a2679ccf314e951265f58bc1171e2d5462182f51611511e04683fe8ee3225c40787709d2f3a5c5bb54418b9e5102a1ed43d0c4551165d4835b171d510e34b8015002231eaa20c5c70b8a355c08b848b008150fe25c9438a87b50242d2543b9ef22e3c5eb8fdb13422dca364c6c70d92203aa1cc42b092550de7ab85ed105e0d3405d811ca86b50cc4078829112d50ce26285150acd50c61ed82baa85f0db41aa8ba4a85b071c202540981725022a15c4330e8e506aa14c8991b3a5012a13c7450ee9506e42088471ef231147ed941b284550966138beb17ae31146188fdb08ca306aa11cfd9188950865df8b8d14c62dc2a0fc211260d503e034806b07bd4fbe1e18b82a3eb4fbc8fa801305b20204a078717041d50762de8492a3eb073c0e391f4a81f212c9f78f51108e503c3a3821110823de46138c39188a4bfc3cd941b991a293498754198516083aa0bcaed187950564508b72a8272dcc6218b8f06e22dcc6188c4318da2ea2a07d40f2823073c0e38622a81f004c04082d9041d50361fe83fb0025502e045808d080950260c88170a80f1da4a02c04f177522e65fe8c3111722f5aa01c32306520df482f40298052207a9ffd3ff17c903be0a88153032e03baa00c6ed0e554ffe5dd8b89182a43a45a753fd97ca15bc5fb53fb97c61bb45f052f1a5e22d929fcd3e1009e4fde5d7856f17594fd600d80170c4605c4034846127e7131c25c85c4a7e3013c7bc53ef909e023404588470809) (ReplayFast.packedGroup 6 0x211c00d884b109e188c21580190e8e1c5c3ae944b284e0224a49825b1a561b22a13ca6b287d45a68b4942aa7cf1b9c9f38e92a2d3514c21686b31082211c4278623003210ac38b8457284e17342e294930bb629aca04832922d1509e05d94530032006c21686b31096213c38b845108ae1d7442386230e8e509c044949304b61b261a886c8a84f29aca0494548d6721043b89453109e211c42586b3284d52c628488588d6710cc3a3871708a2115c3ae86b30ce21a14a568a33295f207c62154ad9a3a2f5c5fe8c3121ce38caa55c3e51769527e5e08c450766527aa2ac32928a952a65bd821f16bd529e1e18eaca94b03ec98c54a38ade38ca640cb8917ee2f943bc8ba319022d3aa50c2ef101d527e6138c3928e63112a4ec2f31745526e6188b7317ae2ff45d4840716a94b4e9698b70a8a7213ca294143828605249a7414586520514191547f8c762f8aa39cca911b23a4aa0cd41900255196a49811ca8a70614a154ae5811a2b92a0dc84b28354fd675e940f064506160c2884720d5131e26385c6a7e730745b48a63170947ae10f91eb14c54f9e46c8708a7bb3db48d5d1ab1aa14cb61f28b9e9c2351cc5fd477997ca4f7461e46cfa8ca30ba131c32906460e0c0764185908250ac131875d1876211ca158263030a1d7431287470d9e3112337cd4104b9098e423818528561c5c3a382630ed638442cf8c430c9a1894337804f103e2efc51a8d41257d19be3128329064e0eac1a98821146a350416cc85b1889098e61d8847030a50ac3bc82630a36189438b84330e8e12e422e82d90cde171434294048cdf19bc9f94f6d848a3db295fc85b0766389c5bb4f0187660f0c5bb4e39821a355a367cf0104bb35445dd41859082211ca1584330e8e212c12e87710ed61d740c286cf0d924f9c5998aa515de2f046218c4518622dcc5eb8ba91836013c9de8365048a0bec40f8b5518da28d451d804326b20fc41f78d411a9e379c93e82730966317c7a9829d0aaa2332132c6ed06ca11cc13246cf830a50ac3b8875d0ed6097442588470e2e1d1c95f84330c42118403486cf0d67310c359944a8d9f1a1431194091d1217342348c43187230c45b98bd717524cb43768265a8fe20920c2c84728561dc43ae876b04ba212c38b80bb030a09949f3944b108e50ac425825d030a02ec38b87710ed61d7413293e70e8e2ccc5528aef1782310c61c8c4518622dcc5eb8c1b277a1bb41d9837716aa207c7e181e3008628d451d8a3d147e1e843d18d411bce281c6c088bd1ea649f49e381351c72446a132c46104ca1a1434b8495289601a49ef837d0bfe503c2e481170d9d4f7e83d805e8d6731145f58c1b0c76207c51a8d111a82165c9ef885a84cb1184034862127ea188c74485cd06a21254046825a830b211ca1587710eba1dac42584330e8e4afc0c28c43178231146188b7317ae2ff460d945308e6207c1d98377146a28ec51f8d411bce22f442d84a9095e1acc1328414830b18043a384330ed61d7435685850309525e2f39278830b2ccc5528bc1188630e46228c3116e62f5c5fe847307660ddca29881f1f8628d451d8a3f0f421e8c6a08de7117a216c257915704ca061420a52bfa8561dc43b584610c42211c3ae825d10961c5c21992bf28ab2f046218c3918622dcc5eb90e7171e0bd41b88a27146a39f295fd455017e5024311867118622fac5eb8bfd21ce164c95f89b8a87b151c24a543399f242829f3c6850b9e50f47a885410b894f7e1d580bf06511b266188b7317520914a29425d811250ac3b8875d108e212c0458f5129261dac24a8d2b0e8e1c5c9ef94970fe60974311868b28664f9c44b880f05623b14a25425d811209740b78083041e4cfc76286c9293343945e054978eba022c7a8949301760d4411c876b0e8e514e6218c391862207c3768a3b140e22e29efc08b1ea2524c24a8d2b011210cc230806b0a2a0a4ca29825d041e020c0b786230d164f7aa4acbbf176618ec5d653dfa1ce4f7aa29c08900d601a404587f3281e4f9c345862302de1b3ca295493839a071431150e7a1ce2faaa48c68b0c4606f436f548f81ca4d42a46c36d171d522e1ad91d8a9134d441c5548797e639d45a542c5874a0e841628284a90b1f6443f548399e229b2a40d471177551fe51d8a0723c951f61c3814aa8f72ebc5cb83e508f951e65c98e33173d51de5f08bd91c662f0aa3ace7f216951ce5f7863b17b151c61f28ba2a8df0f945ca546d8052062477e5297a52e207aa35c2fb174947668ec8820a8d302dc01e546787162aaaa32c63b1821518e1ad8373167551865fd8be9171a35545a9545f82de020aa2ec0f31701516e2b7921ca8b315147a854578452083c1568328a8ab503c194542b909650aaa27c3b9074951362e480b718f550fea048328a8772fec6178e3317a950de1f28ba69da33d64768543184ae0d42a13c74708664faa943c155155a4a1c0a8522b984e30e49158c44a80f1b9c38653f987160c92969c21f171938163268e0498d72efc6208b71174e0d941f28c6aa3eb49a442d8f3f1ee13a0e7418b808177213c05d50c58ed21dbc2314599a18a2fc2131c59904c535166a2881e85a70d9463640bb81761874169466f8d0a187c33742d385a61dc24f9c85b18791dc64238c3e8d9f0ca4191837d01d90b4e16980bb1082211c3b884570856)) (q (ReplayFast.packedGroup 6 0x11cc5998aef154a2dcc5d48ae92ab60bec5018a07088210dc49b8d891a8215f47a9808e9bd32f045eb8b7327ca174c9a184691bd23674a958ba8aad308e41f1921691b34a9c46c8af0aac713a43b488032ac5559e889805eaacb13a43b49563908e55863b79424a93f017c10892fe900713a4a4f864d0bca1b642d088030175557e22183b328e5527e2748769108e1dbc3a3949eaabb0bd41d68eaca93f2f5c6138beb0886527aaadcca913ea32dc5745559935a1562aabc4952aab072caa9c0190235536ea6d923eaa5b2efc5ea8b712a5a2e9aa2dd3e5176e30a4a2d8c2e9ba7374c45b545b983a2f845f98bcd173e1e6c22182fb28b5554617d849aaa9f03ec1b1833ca1d30f948744c8581fa031c64251cd85f60ecc98783e5239942c68588bf8aa9b08bc390554b8a8a13baaa4cbbb1856551e5d18f6d16d955166148ba11eda2daaaa1cbf519162d32aa0cc1303c62d32745c3e51d15511e0459446aa7f0ad40c9806ca42b427472a9214aa7b2e545ba8e3f1675533628294ccaa772e0c3728b84aa730eb45c4553786fa0472a9ac5490a8a10c404347ef811602243f75533921a0792a98c1c10396054aa97d30f17754536525914c89d3211c2745527aa4e30b2729c4351ca61cbaa96c4732a573db464a91e4aa532f8436794dea9272eb4a49900317294f06372863b10b6292c4fc9453148a25944de8443196a11942c785970f4e20642b983a1073e05ec0fc93c0aa4f3db45d245af946631a451d8a07146a0d9412282fb0b5d54961b88ab4aa472c7ca90d4e5160d547e0098015139928c63cf8a30aa2f545c5e5551d8b522aac19382292635546e397833312711b263648c36aa33298c5af5517983a2f7ca518bf0aa2b022c04687e507fe21faa89c2fb07413a468fa949527b63a4436454dd96ce3db45ce547d80ce51f2a5ccbd529725372a88c6b92a15543e6a889b2aa1b042c01e550b9aa22ecaa84c1a903c942b640c90ac93bb1b94659896f0e110cae195931a8c9301644ee864886b70d6c72f5507832e06641925505909613baa81cb3d1aa22d4aa80c843178153fe05580d29cff39fc40f54fd940e2ba22d1ce270c4a168aa7dc5eb24f14f0672788a9a12e4f0463944e9908222a45258c4509d2213c5e0930f10963f6a454c8a9188553e63868d0d160953de17a8938a9eb26e472054f392c60cfaa78c95b0671287600a8a1c8b1736246cb858b130553be00b80eca9db0c3401454eb975e0bd45be54e997660bd45c054e78132025435f54e58132024c58784730961538e1c9881507295386186859294b7191452d54df9aa22edaa6ecd51175539ae02c88cd136a317c2ab8e6aa9b708e41a454d987ee0fd48a754d7812a025c209515180224542a6ac2b105dd534e984870aa9a328f44f58a351b12078c28186bf09fe4c7aa66c5090e1138de51f88bd146a35041e38e3710b5532e01c80370e5d4c36174930c89c70f2c2715453888a1e9438441bd9b12350477b418f837a063c0f74d8f8aca175c36c4c6d843e4bfa274cc3f0ed62f5c4258c391082311462186011f9e1c4c3a384e918d91636078813489d32dcca688b8f18621bb41d98377104228d46a08d5110b218943cc87a30e420844117822d0b1a2faca3e85a1299a16a403689f1063a039c274923720b61704a32458d87662dcc1bb8821146a350442c8d510a1228cc68e8a3b1bce30c45778aa516661c5431d8059119e26d42c680f1246e0df45aa804326b249bc11f84350b0e532c453458d9836514c5fe8d8f16aa010c9ae858d24dd53461b88821191e28d2a67c37706f22cdaa66c0e10b510426084803ca9970c0c4c14f918dde1ca2647cd971a8203cc65d8799191d0cd623983351f2151f6074947ca98323844da94c0a98706dca6154c987720bd41cf54c791b649263789248a98b0dc41bd8b38a0cf090c83345b986f6010c07c8825146628f468e8d810b72530e0d68134a98312bc25884ff0ab152fe0ee8c7698db30c45b98c4317520bec1b283e518d91c4e38980baa97b03341b78132a97352e45ea54bb9f5a389aa5ccbc30c762f22a5bcbd508e62feaa5ac499086152be3f2887e915335d4454547da63616a28a7c011229d514e2b78f06858f00546ab82c6a87f16842d480e70bf946a611790fc91bb084c17b823f11b902ee3a384330176506a0a2c3c3171502ee42381450176146ca29943f187d18760df92e8828b21040a2418595ba51f20a2c84728a6213c0c287170c3a02ec3a384330c4a46a400c842b0b8a52bc0a28c44a95f292c6ba94ae828b189495f88b50c3e0ca40a280eca9673d9c6a8549ba1ce526aa49cb5f048a2e52a48c6e51abd514e4239452a86f50dc5df547f8dda1cbaa29c0bb0cae1894219874728a6212c915545587662f02a29c45728a550fe3b4876f08cd50ae5b68c3d18422eec5c48b4f043e0dbc006542797562d745e68f6d17250bb63f382ec8c3b187405d417182e25024535806714b145a68b48b8ca7d7224ca4840bb908e02ea3bcc77904b902ee05d8c3ea2d32f545f48b71184a306458e8b529a572e6c31d8b948d9351fc60946b38d662bc45c346b395e242645b5401f979e2dac5fa8b8717c6007c5a640bb81761da4a1540bb8ee2514c3598841108e212c05d84330e8e45a4364876b27d51b264208847109610cc3a393eb085a) (ReplayFast.packedGroup 6 0x4694425894d186e1bb449c523b94ce44345fd8c2f1002394c4258c370dda54b2886ca67221a211c61f88471002224c72992311c0a526a918c5f3070620ea197c5f3065d44363b88a671002224c423910d205a212c5fe8c3117822fac2b783b316aa2e3c17a8e25129a24e43768c38a21b20044238bfd221a30c28d3c35506be2ce2886c893106217cc4258ed117820ecc5f58ba90ade2d546dd895b1b2e289c7128b869ca7224c5394a6794ce211c6224a6794ce38c64238c3094cf211c5e08e311096211c5f58c1b17fa15bc31d8aa516662f5c61c8b731aa211cc37687531496291453389bd13922814a56830325ce33947294f398c763ce46a88b97149625747b68b609e7318ec6a88a4b1e7226f43d5929b25cd43b63768c329e9308b46534ea3910e2f92731c16b017938c64238bc110023a8c7188801028e211c7518beb1e920dfc41b8c1b1652212c91b80f10c762d540f18d511496293c53389bd139227ac40c858f0d7e10cc5fe854f1cc6469a7a4c84717d6306c425863b1aa23ce65338f2585f62ea2718c5f51c613a8e423944a94cf292c8738a671871294e1c18a529c9351bc5ca8b4106be2f745ec8b951682446c0bfc9751b75051e792817f028e17644008cc31879051e0bf8be9177e3c944008c3d17f630946178893028e2f5472482fb05ea2e9c7028b8c9c9315bc372910c828f224c2f7883b028e3ce2718c383106d05fe0bf87709c0b0dfc4194dbb85f60d7c718417f9e4a224c400817f0bb220c20bfcf252b1a05fc44988011b760dfc1c08e05176a4fdc5bb8b5b167a003c5398baa9c0b56346dd934507020dfc792817f0766381460e8bf3170a2da45a5856f05ea003c9188bcd086617bc8764e05ab1a36ec1bf83b3065a3c940bf8e0515622fc45c18b670ade0bd48d2894d247624e2702d58d1b763c941bf838102fe0d4c4239591171d36ee792958d02fe0d4c4008dbb176e2ed49fb8b910dca38142f98383028e2ddc7688b5b294e2eaa702cbaf176e200459e8e05175617bc79c4e05880e2d6a6ddcf252b1a05fc1a98893100236ec60e8b9f17e60f9417d856f1c0a39246458b4b028e373c618884528b539264ad898310963a8a702c5ef0be62f342218dcf1c922da26ddcf252b1a05fc1a988011b762e745f883e505f615bc7028f49028e2d9c5e584732a5648ee9f28845184d3d261a98bf10ade38145a480fb191625844a385b708e63ce45e54e058bde17cc5e58b4908e649846454dbb9e4a5634aca8dbb108e2ff26ddc6e502fe224c400856f1b760e0c768898312b6280c0a38f49284d051e44985651a061b640a3923b09a610ac7024dbb8dca20047a08dbb1e73224c2b286e10db2066c0f7808b1e7156563728f250bde17cc4238dba82ff2eb40bf8893100220c20bfc3b317be2f841a986ad0bde17642f9817f06fe2dec5af82f5145e2fac3cd884517c505fe300817eab2715bc007c36f001d36ee8738bd717fa2d545d484731b7544368868f48ab230ecc37282f516aa0334188894d21ce24e2ac6cf251002224c419417f97c229f45858bdf168251bc5ca8bc317b21b941d982fb06be1d2c645895b1b1235044b383931aa245840bf83a0ab0f084465a558194a222f473c557da8de56045ca4f25908e3c929eec2fb24663db2792cc3118363114792944b06fe2fac5e0863b17524f745b953c18e9651ca792cf251835444eac38b8e9e4b3114abe93c117822fac5c782f50c762aa45aa91130bc22ea4a4c85c701e23c92abecc31188a4f045e08beb184e439c5c782f50c76389c3729250a78330c440093c1106e1774ac6553f81720c94193940f2a7d4f3e15a806ca78331149e0863b17d54f064008beb106e4f042fb849d10964f948fa8a4b149e26f44e489eb1a8e3f6c9f18aef1782309c5fe90e716aa3a7c222843d03c60c0418188a71f061afc4d88556a7832fac2fa8aa515de2ccc5e08c2717fa439c5eb957d07661b943a5847327820f8ca6d4f498ade1b9449b8c8d08861d2ca4893cf0e121f347a440b981720644076558f8e9a4bfaac6c84b2849562e1d9874b2781324640c8c910649562617a8aa8ab0f2aa45aa5585a57e36d4791558390962ee2ac0c35f223555fe37284432ae955f66228c271752439c6a886e505f64942abdc04f175955e63a98b66aa8f2db45dd8c2b18422e246999546900321044005577822e48da58ecb8f17ae2dcc58e8b54aaeb472c2c75573971e2f5c5b990e71eb955c61f19108aadf44346af556d84b6485aab5c64d0bca168267accf50e51559e1bf95669003211c4005569a8d22aaaab2c44317ad20064008c3eaac70abc1588328a9b7354c07894daa847110ca11551f8022547aaadc95b1ed939ee1088e7a9003212c400523186de48c2724cbb705f62fcc5a5836301f639242bb54f392ea3db2943c0e7070617b49435263934e03ec1b194f3139d37a62f9904a9b770bec93149bb88860c9419180bf042236ea401c209007d20064238c31108e31144018801017613a44498829108e1da43b795650b42169c31280bf16e62f5c5e08c2718723f6c60d8f3f157a292c5c788f918a626ec5aa48b983c604da401c8471862211c62295631006211c274876927ca1dbc3a38c2718723f6c6f48bfd18362f045eb8b732896556c826837f16aa06f44bb8a0311720dd4ab4911aaab7))) (q (q (ReplayFast.packedGroup 6 0x48daaf8c81310120b54177516997d22d4c8b48b8d184a2dc45ea8819001d57be3cd8b86abdb216c42c86c90f364f6a889d113171d57ae3e3871aabd3134c26885150ad5579e1c18d0aabcb2ecc5ee8b4717020eb471255e3999202046a94b1d97822fac60d8b8f05ea2c72889c2f3222516362c685cca8871a5c34d8013288557861aa835d16ad397e1aa8e5eabbf529c61555dd81020d32aedc03d007e0d32965c9bd1276163c17f82fd259557661fb81131aa535662b78d58820f036408380bc9b871ee46e155d780d2019c3e455d58ade18ec6bf55d380ce08bc54755d1a3ee47fc192822f01c601b2718c81d109e38c27a1c07f1aae3d0c7f455cf9bee3112ae3cbd7128a2ea27c8c4771f2156c621984aeab532f3c3a98b6aaabf1da48c44ed385e624ea4ebced313ad077e0ef86b8a93b00e401a8037247d458ea4e893aa2430e047cf4f258dca3c92344d121028e1a245e05121ab52557cad881470d12458c0a3868921ce2ff43388c3f11261da49188e052241557eaaf95b1828e1a24618555fab5221040a3868917fa051c344955f0dca309aaafd55f028e1a2461f555fab62051c34488932b8e38143a3876f109631146138bd72abe30e2ae3c56f17520bec4c1895b1eda2dcaad8c1470d122faaad4c1470d122e3a6f1c63b1a2235046f192e6ab07256c19e4e319c6256a2947c1e306be36ec4ac8044a2432ea47398b549e73280c8f24f2585f64cba718ce311e4a1bb4ac18f2522423ce442081470ce22fdc5f28c15187a459e37886ef0dca20541d9863b10b6292c52789bd139227ac9738d5d116e528c89b90b50d6a029494790329e731b940a3884715ca3dfc5c7884117d6309c3b48f3906fe571c90b4f398dca309c60d87691e723112792d1211e4a2edc5f98be11822051c33888412b5e30ba792d5b12242459c7928770ab9b2d245ce95cb9cea3a946dd55c9938e22d66888d41116a260aad7c63b0ade35445258a4f137a272449d89eb1aba4b9c45b91371baa0c0c1808e150d7231cc0f194db91ca0342a5cc1e3228d3c960a3884710822b947bf8671171e3c946a980f1242e0dfc5fe856f2b5e16d44e38d41297211cca6d87470e96309cae3d1a504b556be3b788370bea4c2cad5c20904b53c9633895ab1e4a0e0c7cfc76f1f3d3c965fe8f252b8d56ae5aa8bfd0ade39cc5d4552daa5a2fea8b3c84717d544866f695ab22421a2462151219bda30b489091671bdb56acad78ded0d1230c434491638dda458a6f6d5ab2b5e1a2461895ab2b5e1a245e088411bd9571e2b7893d128e528c5eb4dedab5656bc34486870d1619c45f58bfd0ade0bd4622893d1272251c52294a3261e4e143cc8bd7187e224c3b785651bd957167128b48ab873a947e355c190223dbe7b7880aab7f0c1c02755bd9c822d524f1c011002a004c4f155bb86d62cea82ac355160a0c4410c9054a11f211c84755b99b2e3892adbc3ad05ea38945318b36ab6b1dbc2fa8f40ab67443c4ee45198a3215aaad7d5af2b63211c5e055af860e394aad6c57b08ee3d32ad5c1472b53211c62143159c9e233c639891b018e0c4418a8369044545264829148a2431bb4890516797ce459c5de55a7819e18f42c85577819e16428b3cc1717f215bcad09166811f1d3404743358e9e0cd27ccc1191f314e1e2169386a923005cabb54438d36510a7f3c3fb1fcd4d663ad9358a6931d2ca48503f8ae24d2248cc04912311a963a686a49cd740fc7355045a07e4112771c74b1dc5023e7d9808e8b5f1d442d7538788564e1a689c0391a2516e63ad85b89fcf1fb47f3535d8eb64d729b0c19f26c1345634e8d14a5e709149794e8f8c7a3a3a7a5c7531e954f1e37693c69d97189c7654a7f85ea29fa652c2f3194931fe12b8c7e91bb1bc446e544f85ea513a99cc6952671246615c8918ab4b1d2441255a38d1e4eaa97ec51f25f93b762b28edc999b095c666541d8a8e5072906c59f2419012615c8048ab430bd431d92510d31567e1f481db25b1567604a80970829566e33d959983b61ae2acbc7d104925002acac0a70589564692892beab1b03347165487a90e2e7aac4cbd9168236ec5ca4b1d963a309aab3c8131f92159a0a3c841028d3e8e18894f712990586480816094cf3e8c5ec414794ce20040a385d91062224c3b84ea3a95a2f020a3c847188a3a8c0a3837f108e2f041c18353186252b660d8b5529322ea45b994f322353a8eab394ad1d45559e751888728953a8e4008a67106217844238ea2a95b211c44c4ea39d462faa7cdc71b1f3610c2a53cbd10ea62db20a3c847028e3112a2dcba71eda2dc20a3c847028e306a3bccb9b1eda2d920a3c8471782211c6188801028e299c41b85e11fa21de44238beb0c762d545eb8d5103c6292c52888bd1cf22ea4ab38b7304221d4c648c3750086369a3bcca67100220dc2f08c910ef23a8e5c78c451782306cac48b548ef320044198887187a299c4008833110e324441b85e117762e241d9877905ea292ca2d89511d45516e5c482f515522d3a751ce25168d32465f588011d4620ca45ac8b51921469611691c4a21b146c38d4e53908e013a533c80114ce44345f48bfb0ade469461e8bfb185e224c7298e05246248ee5ea8ba716a6101c5b851a5a21a30f48868bbf171a0eb417a8be917f615bc6178a67100248ec1978b7116a6) (ReplayFast.packedGroup 6 0x306c2c28df10ba65af45aa80e900d2303480285792d6a35fc62286250016435c41683249cc736e461880671cc54bde2d68bd70ed203a40f196c10e361c7422b8b73045a27c41ba80432d862ea407d813511ea31a468e8dbb25ed5b0e3b4806706fe0c940c980bd022658a49be808d26a624d2b60c1e30b5a1ab407487990f6e3114b60871928fa303480285790c565ad435c8ba913ce0dfc6a08f3d06495b06074806921fa2f048e1837f02fe2ea2b5ecadd2625398e5eb84730e361c74219845f08ae2dcc56e822d00da27c43a980e926262d540f18375008612bc4ca899f1a3a23fc2998135181a03c4731531381d20e0c2f6931302a90b56b5f871b011a0b54b5e8808ad7f1c6c7e488132d7b130c83e526b8ae2303253bc21f1e8a29dc06380cf24d555862e3810f2ac15aee4498c3ead732fac5fe8df123421c4c41b56b58d5a16b460690052d695ade35685ad1086213c7e78c45200a15e4b5ac62b1afd5ace35685ad109e2fac8738c0d200a5ac63138d7ea3a302fc7e7813123a24bb24b7c96f0b255abe18392bead5b211c5d856ab86d60f0c31889c094ff2ef453f8b8aad53224486356a7835606a419d428385061e3aab2cbeb2aca309ab43d68717cd5a96117871c9d170bec74554f1944e53c2b51c7a10f46233a4f6c0150022004c4f656a18f0a0e7ab4fc211188d5a761d690af062937166e28338910b222c4428c3cad370a041cf56999c9224a42c7424d849a39a2b4bc0152c514a7e241804a94cf2f645d68b9514ce4a7cac45695928e16dab49d5811aa15a463dd880cad1b1d7439e528d821e4a323bcc779182157ee6e5871aaac30044ab047c98e3657ec3e455db919e393c453968d01fa482a9d2c3fd274a0044aed42ab85560a42b45c4792d155a3e80d8d191d0959560869654a5bb00e401a92dd15955a3646b8c7301fa2312b45c679232d5a265dc83e5174152aea558b9caccf30ecb338c20ad0f2f4c2218c2298c72f746318c0ea52b00642409294a54319ec9505537869254dc1a85685875e2332b41c75f0a895a0601a8100acff4c3c5d6567d8eaa3072724cbad1c922fa26eec95d13920ce46ee9196acf70dfc99e48e3853e0ba473088e2acf353dc519567797a23d949fe5475904603c4a3a458d8b1a30aab3acc1117ba2f24a518beeace72f7445b8bee9a0b3414ad25671826a2bcab37d32b104159b6157880c917722ec7238b48acd7095c6d7519f95f6467c57b5669a9ba2ed2b33c75716d939965d98e6516794c160249304a94b2fec5a98b8d174e0dcca524c4ba85e312c5c556658ec257ea651c22d0e4132866508ca2808b078c1af8044abe757cc61e56638a0a13fc35a5661986e1b9c612565f890610c2b2ecbab176a4d245d755ad8dde56b2b2dc8190741596683e880cacaf1d3c3a88b5cacab0df41a5458d8e9e2f42251c46909461632510ca210fa5594e56e814aaca308ac38e564f8e921d3c5e5564d9176326c98f564b98322efc8c08b8cac930d9c411506d8aaa41b2b23cd971a8247d4a10d42118495176a2e8bb2ac8b30d4611879b1881590e3aa875716b9590624184caac7f0784207563d83c62d22b1dc42f0e7958e644390529ce339c4615563786d22cdab1ac3c32bf158ce0f8819703361692195c0db0b4d02ee2f6927901ce0e0c19585ed0706314c05d8836ac6330f45a78ba3182a2fdc5dd817f82fe39e2b17c49b1032101a4bacc8b12ea446ab16c2fb093554b6a968c2ea7e74fcc5db4ce78eda339ab15c49b08e620544d3449b88e609141b180fb09364792991c763264558a62498544ac4f329c840823100d61182b12c88f10612a7e54f8aaaac471e6438d9416a6471f7c991562187062a1ab0fd50703e158763f5961b891a1cf2b0cce170025585e87395f4ac2b271c2d856138f32427ab08c5470a961cf29fecbf727fa16c2b07c2d505a21cfab06c6c70d9620c216dc2d705b61cfa360c6c10d8a20c27e3cbfd171e2ea47e38b54ac172e245f293fd18422d3c5b6800f17a15826221821f16b956f65f595bd17f9581e3668830a1974bfc8654ce380d2338a64fc5450102327c39f5605807e01043a15603890e012aab0c01500265582865d0cb179d58065c182f3173957d65f58bd7171e2dcc5aa800f184d55ce37395728a8b1d0c6f0873c8a8315142a0873c8a931cfc2a4874290c3505c9f288611e6e3082addd1a72b751a261c18cb0828f57d43448685109e051aabcc6ed0f19373e6e795791795007e00f8c1eaaf355e460e559397f62fa46128bd5171a2dc4ac98b52abff0ac44094ded80364202344d5f5103a213c6f68688abfb57ec38d851300d9229617988a4abf71c7c15b871aabf30bcc1aa915ea4772fec91d8c2eabef08bc19455f5908e38c29bfc07f26fd57ce5dd83b91711577654a8adf164631daac5ca8d15ae2c6c63b47c98a3e1f22ab0c041007a1732a56c3591d654fc608883812bba41ea718c84f187e38c49f888412ac2562c3b495e718622f046228ad92959562eaf9876f2b1554a6a948c2eabe7579c618958b0bba20dc1a98ea31889544631d95112a051de63bc8bb2aa23078ca88545ba8b62efaac5cbc1293230c45f58c1b154a2bbc5998bd7188a562c6135561987e4fc44208e31109e051c34d869706fe212caf995e30b7e558441b55f386fe1da48d288370b7e)) (q (ReplayFast.packedGroup 6 0x4d542498e0304b21522794c7632c0a04847028e1310660d4c4188d5b022a574c2fb8dc300da037425b8487097a557c38f83191c06004412c81631b5e45ec0e581bf1f42068c79488509c07583c7014e13a4ea5a320b7c3832c42587cb2941219126221c44681150ec65814ae98121011602240b7806902c645ec08381cb039a044c12c873f0e861f5c3fb954b09260a4438d93bf096e214486d8e1306a63ca20b7c1210112022c443888d022a1d8cb0295d30f8e01b438d845b0a1e124c80e874304b257640b78850824304543b196052ba607cc98e81210f8e01b438d845b28723e2c9b8c08d05dd4c7639f85490fc600420f9d68d0fc25a0a090c7632c0a03740348887111a045439d81f306fe0e0c12c8121011a0b6c05e816902d613b498e885083e71cec06e8069110e22343b195d31a6e0c948fb8193257202f40f98a53013a048416e933a83e7124ca0e808d0a82188c17788510f563e2a08ac7632c0a37940f981150a8a004464f8de10912583c16d93710f6e1f1c3d587b901ba5b4c69395c1110e4dcc41685c1064a064c05e53738ec6349c06e8de1199a579c86d835326e6228c2e193bf10a25b54794c6251e513de61d9885c9e5331147bc8c1b16aa526479453bf87a20ea29b9c0bd0b8e05ac3535371901a202c449907c822b1d8c6f295d30112045417793bf1ad645ec8b7907d26e507ce3b196050e7e1d0c3ef87e309124dc408a8cc91ad645ec3e3970103e545ee0b193e09ad71a446b541f38ec61c6c2448de52bce574c83e95f1111a07cc8bd90da83e704542e9882d0b7a118403481f303a205b4a9f5701822a579c2008403039e071c42185c7017a176460d80bf071e2f5c6228fcf17d62dcc5aa804303c62b64133945980fa04da9dfc1150e760964b8193be8e6b1f5c3b1871b28b21f8c3f095d30856114422a80150e862b7403682591b8e0dfca8397010e6a383c08c9703839e354ab80c10d2e01079e08681e72e03038c0a547358e6a11442fb416f822605bc6a980bd2822037428d806cacb320c44498f41183545ee84f8de5045a0c74b02917b0a8a004424487e32c1e59628bdc11522f6171ab7fc68f0db15bf68f98dcb011649fa6cdc2f31b355bee8d084b91d8d5bde5c78ba90cd23112b7ac5c90b8a0734b7a4e57adee49fa6cdc3ad1b36395ab7cc625234147ce2e991f319595bde04581cd1b964d0ab7ad27f0236169400c866508c55bce2d380eb016e0064656943d0b91489e1798c27188a25441aa83c3244e0c3a195c5ed06555bc64218c44addf123c23156ed8eaa207aa80d501093a2fac613895113f22dcc1b4821f1bf6488465a550187860eb4a808c44add727c4b74c22f00d95b9e44682d52ace5b9615782eeadc7572c5d456e180365b6e1049060ac4b20fc61c8843178215fc2c08819102a259c6c48b3315de2a9438687090f3a1e7c61f888d16e6087c10a8129171e411c6ce949907620e82879c7b71ca116564a889bd06d62fac71280cd10320bd418b8bc10422213c60687b1183617bc5b9821f184e1db4b128c450c6243cc2ca56d99bea0ba406488cca45316142f692291be15a3e236847118c1077e31681deaa6339bc6058c190c4e2fa2a1ac4c115b93bde93886f30f51236690c82f70f5221b637a8982816302c46198845187d0c1692380e710da002c22c85aa816316b40588d112db6359c6a083811b1220dc3a38ef72dbe30f2058c6e7070215e433985ad15322b8c5938c3f0162220482590391ab64134b6d8bd10e8e2f944dc89bf0c4e110cb4789bb12d63234a1a83d30c2618543848bbb09c21e7c5b68215208d02c661e862b0df21df4a0b86e7060e0cb42bc867315322b8c5938b6d2db22364b108c2b1f4a3a7c5258a4513f225ac385870913a2184c30a821509f6106c82380b10609236637c89c72db230f4315877d282e279c2bc867317a216c4a988f650bda23645f256df910230fab6ec843177554c61bf86ad15ba4bb40788d5302a654c4b0f56db8c0217d42f68bd117ca110c313850cadb31d1c6eb85f51b8d5b5e73d85928b3b12dc23084930b3a3c12b6ac6231c2605ac04d82532c095b4e2a084eeada3103420782e7297d5b3e5f590e70b25511651a8c43288a208a267c48308a2133ab66d1471f491aa63728cdc8d471a8c42386a8ad971a742e256c7ad925b1c2c856c98ae215bc5f656c79cde189c605444d8906113231cc2e707ce18e2b62c37305f2030c18956c19b124bfc10c87b51a821b9c79f8e93299a0c241e58983119e40ec8ab56bd8ec21c6aab8c53f0a961b82731c0a9030e31c24f8c9f10bd2117456449f181d2019c5eb96bd16aa398cab88ba906be5b04194822d16e6010c2d28625154e489498d81951836078c56484570e2e1c644f88831017a2264078813511ea23e44f486b90d7e19c4802854f0b8a045423492f318624df49b896c3ac1e2032b60ce6301d2019c68d557181d20dfc6e38327064a1c5c0d085aa9cc75af45aa8bd701d201a42f285d31836078cb608ba906fe2dcc1928e6306ea010c00591f7181a40146228bc10c561ae44f489ef11f222f409a957122355b06b6096bd16aa16146f880fb06be179460d81e317ae18045b9804325ef04d447a8c691b763f3a731c84128fa1c4c2f28c1b0b0a37c4b5e8b5501d20c9c419871911324bdc73156c18bca) (ReplayFast.packedGroup 6 0x32bc753884123972fac3138c0c82df02e40b78caf908e20f4a98416f817204546078bdd17362d9458b8a890ec605bc75385ad2bce210419b8843107e2d1c5ff85dd1c122ecc60985710c5e18cc63180430eb20bec3738caf127a1e7c6688059233726d4937506d82de3a9c19b85dd1d020d4c08a884310821d8caf385ad017241b45b28b4717362f746078bff1c122ecc631857100861d6417d8e492aea26fc3738de718264ab4257506d96aa2fac606857129322a945778b3316e62f046fd8bd72aca010c2c789bf138634446a78de711fe22f44f390a1220618e49c181d920d93a9e3b1816f2bce3cc405c81150e6a3a9ca988c4517d62d5460681e30ae23ca46a888571782439e42690e49e532fac5258a4f137a27ac2c786bf2aca153c75c4ea78e6a1d8c0b795e7109e3a9c6228bc117525a4c5aa4ea78ec6213c39a80b9022a05bcaf39495188a3a9c4bb83b31a82212caf64ea78c7655f45a04e4997ba318c2c746fdaa163cfc4268c1282df02e460d8bfd02de213c05c900510861bf4a9886d10ec604546228beb16e62d54b108dfb2aca4b9c91589b91d4e4072533cbdf1e7e2f8a37ec16f109e210c05c95310da2401439a8bfd1afe2ea20b7c0b91f2605bcb1086fd108240145aa8a6717de2e6cae58bb294cf2d548028a67175e2eb45c896b11761299e80296e317f91bf608a80b91f2605bcb1087350dfa2d5239ac0b918351bf67248c27188a2ea45e0863b1cf20bec37e89768cc72fbc2b78bdc82df02e408a816f07063a0460d8c450cc62faa0b7c0b9022a1d8c2fb83372cb21cd4234901d02dd1cd67248f290cc718ec262d56517824f8c131cdb51aa102e608a8763112648c46938e05106220cc2f785e50172006400d927708d21cd487384c51086210441f86d10cc6299c3cc87bf10ce296405f82632aca2ea461c8c272d9e0bec37391ca8b332fc45b08b97178a16643ac9422898b1d8c69388931c0a02e400d90e724ee11a441885e5246213143eb873f0472212c42686d129322ea45fe8b7324c62d52262c7631a4e224c70280b90036439c41885e50bde045426250e791261d8c3ef873f04b20b74701960d10fd3e4e87388470da13ca65ea8b5316e22e9c5f48bfb184a384c02189a70eb2466c257473581721d8c4498e050036349c41988310bca17bc08a8319063a08ccab182b71016204c3ef87d70d9a21bc262c16f071e213c872873482df05bc2628afda49e2e9a0b7c4c502dd02e63b18893106217bc693898701722bf43b188931c0a349c41885ef24ee261e2499355011a261a05cc7631126381405c92768da33e4cb648bd8898b2f5cab28b7321ce30e45e08c2721ca1d6417d93d282df2e545ce8ba116b22e4c5d38ff30eb2110c9f340b98ec64074449883306a620c42f28e051a4e48c408a8017023e1cf43a187df0fc2378411c816f0cc63ca4345884f080202e419483ab281e5b4c368815729322ea4262895b1a82259ca898bb5177e3a4c5dc46d18d16188c36881d09fe73fcc5d344c5a006131419f40b9817203b40cb81d09e5304543b18893106217949188833002e198c69385ef1e5243967ed8c449f2f3004605879b18093ca6428838f0e6938d613385931c272f542218c248cc7198c19483d500161fe62b195f08cc70c6c076819f10dd05be3ef8763112620c42f285ef1c0a349c91881150ff205bc4218a930cc607a436f867117522ff487382b996aa572c5e04263976a2eac5ad8bb90dce110c3ac8e3482df005c921826305720f7c1c7816e8e6b2f5c622956517d62dcc61c8fcf184e1d64578863113fa347c286416f97ae3114ab28beb16e63f3c61387590c6248aa08ac763022a006c116909f0e6a5a343fb883102de17bc2f28ca682df1cd4b4687df0ec604548d2837f003608b484f87f71c261edc547879907061c7c4f8816e9c2734e47af8ca68e6b384c44987349c271d8c08a822d0e3e385c00d8831096e329c69c93550926261e3f0937a8e6b0454116909f0f6e1e643b191a507060dfc547861f110e20b43fb873515f203a47ab47358c3e1cd407485a48e6b1c7c0b7c433188a306c5d48beb17fa439c5aa96b30c765a6208ac763022a00644c3889321ca05bc6e3837f0e6a24d48278f97091e10ac24682570bee2b7438d969703ce1f1a39ac987112604543fb873482df0454709848f022a384c21589870ec61c6c3fb904f04721e64446888708d243940b790db07063ca2709c7631c2505be4c388930ec604548bd90e50bee006438d87c70fee038c82782590112048c0b74f93ad923e4a8bdc4831c2543964c381150ec6574c530845700da1c6c56480e9105a41762d480490649261e08a87631c0a20c4709842b0906123438f871b0f72261c2f2907d1c064dec3ef96ea9f432d0c75a8bee930f04543b18e051c2620cc215871f0e361f1c3db879906320c74aaf848d085e120c23488311c1a356c2fb8fa10e7e1f7c3f187f92d2e07a482e885102ca068c3128c4517522ff4873898716a9417632993ea9f4304543b18e051c26120c6ad88311c1a17dc215871b0f6e1e64234823904b21cec16e8e032c1a21fc794cf29109e31146068ba917d62ff48738b550c62261e4c389a69e532dcc5d48bfd21ce2d54a4c92628243439480141158ec604540908e051062384c7d085e90bde12dc82e8f289f43)))) (q (q (q (ReplayFast.packedGroup 6 0x19c4429804d06fe0d4c01f81151d4e309c5b98bfd03c63ccc6568bd701e2010c09a8a7b11ed069e01f8115034e13146578c2703c61ae44f38a7b9a82354453d4caf822a00fc0d384c529722114551c84923e913160268383007e04543b18b5516922d0c2628847110e292c5a28f5f1a7226f459f8f611681069e0268383007e1d8c0d38b55108e221c3ef8b450af213145258a4f139227ac2d886b508d2153c3a0937b05a22042262c04d07062d5408a8b49007e3cfc19bc8451699069e026837f007e04543b181e30d72279c6a08d511bd6279c6a089e91392214c7fa8eeb08d2215c80e8107a1ca211c7cb404d807e02e408a876321b658e47408107034e0cdc60d84c5200a3114af385dd009a2fac6068b55178215c40f18f291aa1131608a803f21b658e47408107066e13142ee8beb1096439461c8c27188a2f5cab28bc11ef21b9c52589f9137a1c3c73d90c294cf09fc1cf499b87625a12262d639020e2facb1c83371d0202e46228115007e041c4cd96210989266e74096390172311401f90db020e0cdc2fb8a671782354452589bd1335299eb1c8bfc933702e401f96391d02041c0d38337183619c497388b716aa10cc05f81e315460c9ca9f83250d7e503c15a92b90a9e188c94f96032a090cde0d381071d0258e486d803f0172045442790050b5a177442690e5188a215c52589f9137a0cdc6f895650c950cde5ed8bc71802301486184430dce02fc4cd870e834f045474081070ec600fc05c81a7066e2f745f48bd92bce2d040f186b913ce35046a88a67194321345d64337ac7202e460d8763022a00fc86d96391d02041c0d38c4517fa579c2ee8b552aca078c35c89e913ce26f46a0858f1aa215c419b8bc098ff2d24a5c926890072efc4278c0a834f3a04b1c8c45034e58842d681151d02041cb1c803f01722facab284c51c5e26f452590e710ad069eb1c80b918361d8c08a80b9007e58e47408107034e200c55190a895cb0954570cdfd06912a8e08a9639007e279c6a08d51184e29ee5e08a6b9e7e25d64268c38913f082405b480396a630645d38be903c61ae44f489bd139222dc8cb80bf08d20c9c19289f71545069e6228c1b16aa57545f54107ac7202e460d8115017200fc86d96391d0246ec54b85d3020e069c8028b731bf62d545eb837503c6010c35c89e911f2369c73d8136834f306c5d48c4517fa2d540b8cc0d0af25ad20b7cb9b168e36ec5d94107a1b646ec3b196390172045408381710fc21f8c0d3801b02de0052364d49918362ea46228bfd16aa2f0456c897482df2ab42e98aab017e166c427889f02de306a0d3ca970ba61804556960520c20954b708327017e32bc60d4171955a174c54b81710e7e1cf4401941d09260c8c0458327109e29ac2cd862282e3174c00d873d0e7e10ac24681a70d462ab4a8e859b109e05c431141a7955a174c0448259113e166ca8e4107a1b6174c54b8763020e58ec2a0929c820f04548dd8e812c7202e43eb810682df2ea453d8bfc820f2a5c0d3951d017e2b8201fc0b9022a1d8c312816f1b8e0dfcb1c8e81020e46ec54b85d3155a00fc04586c91096227c5708f5123652b8660d8b73184e37ec6228b5517ae30e41ba81e3008606f4797489fa8ca50446a946c982de0dfc74096390172131e7f78c44827b2fbc5fd862b17d900fe0b7837f022a041c55687631b8e174c8dd811d2bc60d343f082552c3600fa083c16f06fe3a04b1c8763017204542639531109e0dfc6e386c9027a0d346a9810704ae50b2364d6211b8e17841bf83272dc22aaa083d531109e0dfc312834d1aa6095c12a8f7f080a188c083884b09ae00fc217873d0f9a311436493db19423a42263c0b902de0dfc7409531109e58e43b18dc7022a227c26385bf0d3631fc1a6489f8ec602e4312816f06fe3a04a98884f2a7e0454311884b0a82227c1a68255153e0064b69806b27e9227e1bf81150ec602dcb0c82550396485a05bcaab016e2a7a263c37f15ca3dfc90b8d5304aa55a400c8ae0866f213c606416f8c4a02e43b1816f066e131c4239639110e3d049a08353070634e439a889f17362d1c5ff8bef0af247444e789631c1947464d3846919c13f7e6348e0d9b7621245d9489f908e20743158f4f17322d145b18bed0086078c07d92f68e6b2d4c5b88c19174e302c5ea8bfb03c63bac02180fb23a5131e312816f066e3114312816f113e1cd431584c721b60e0c2d280bf17fa2d545d4928f1f9d131e312816f113e1cd431590db07061d8c08a8e0d1eae468407080e918f63f7c0d38de52c323034427869b098d227e05c816f113e493c60d85e90bda16145d48b731be22d545eb922915b2078c021813511ea31a46dd91d10651493e0b785d30bd21d8c05c8625066e0454931801b24ee10ac92785a8a4c7418475e8209055e0adc7c59276913f05bc2f485d3022a1d8c44f882d24c60c7c15a8aab1d7a006c8305263817218940b78337113e20b4193924f817e311460d862b195f17b42c28c0d109e2ea46f88a7b96aa4a3c5e0489f82de17a405c81150ec620cc18d889f195e29ec921c01b085649da657ccaf00d6558cab3489f913e05ba657d5f10a2a559cb0782ee866f04543b18e81066e22342f48caf07aa0c6c433800b2be214542d44caf911a21bc3df8a930f7a03a42d48a590036118a0b7c0b902de) (ReplayFast.packedGroup 6 0x34c4515857919be0fbc31a863706ee0ecc2d7953707c64e94206840f261a0df41738e4f13a6075c46b45af802a004400989b3076600ec8a7915106ee259c6cb8d41108e2c544d289730062427490a91fd18f641e41098a27130624bc377904705890fbe00a8011002600ec8a79275146a3504a8742c78076453c93a8a351a82211c00a801300222b04a874041802a004400989b30076453c93a8a3d13d628cc6348a351a82211c58a872522a201044d289730062355c1b2824520060fc41f785af145634c466c82c7143a2b044f1867119fe0eec82245af86ca28cc634824520060fbc1f882fb1a3a337ca6385ae866b28cc634824506ca28ec50387510e56205c19e8339036a1bbc398841f1a3a353c19a80fb01fa2c64639912320cd32fea7b875519a531ee4d289731c4e47f41e18c670c6e18d418782a31c9d27664ec85091c9e191c1518f269447189c2b88d16936f0bd46a6451d9b02251c09a85b503a619c4974403b8026004400a801d002a004c008803b18f6288a01dc51d13c600ec9a0938480774a7c7f48a2b002600540088041007614744f1922d143a28a42b78cbf0bea274c9c28847162a189c4db4cbf8a3a278c3b78f412709288e28e89e30ede004c00a8011008200ec9168d5700fe32fc2ee81470b963d0435349abac5e2054203451da70a00540098011254a211c58a80110026005428e8c7b145615e494f8fe91356547c3b48f410bca17b450e8ac113a626de3398d7e93574c8c34180110026005437c86e5136e4c8c34180110026005428e8c7b145611cc4238b150af24a7c7f4803b2c5e47944e98a03250e260c8fe909c8a3b00540098011145214744e689ab0ec61a0c0a38b150ae24e1451186311c421e6c4f6c84513d9288e9c280150026004495249aba55a00540098011253e010451189ab24ee051a511c0150026004428e89cd22a21d645148443093a4a7c7f485711446287453d86270f9a163c4dc8cb7270a4c8c75886829447004c00a801121a2288c41e9384a1a3004c00a8011145215c428e89cd22a21d6494f8fe906ba110c318858f137e270c646895724aa427410f83c321a149564df8de7137232dc00a8013002214744e691510eb228a4221929f1fd202e4918868313a6091479590a10f9a153c9bd451d802600540088a29093a4a7c7f4804103e61da43418147162a15c492a909d22a24a6c6ff86310a3a557c4f686ed255a4cbc91889d32c5e349c515532f8dda45443a9849d002a004c00889a512e600c453d87cd1d5e280c6888d412532260c2c7871510ae0bf498ec435114e5a8a28ec0150ed2118428a851d00d657c4956c88727094a6e3b4888d0f6e1c6c230851500d657c292ac013002a004402081f3028e2c543b48a29060e49543128631144622343db884310de3e04230871aa4ab004c00a8011145201040f98147162a15c494f8fe90d061da492a8a230f6e4ab4179929b2ae949560098015002228a402081f3028e2c542b8929f1fd21a0c3b483c3263a1bb465389ed0422557c582843324a94c7694f8fe925ef0bcc49c8a451c4d4ad63b1901c9d4b09141ab82f301f658ac7529318a53f355c03f8cc9213a004c00a8011253e31ec51592b5112617944188d9f22a21da434189cd0dca4e1400a80130022211c42491fd162a26cc2bc9024a56b00440098015253e31ec5158d5700fe332484e8a1d270a2114423932323fa4d044f68b150d06278c37685790ce64cba63dc5d318f54a7e0098015002228a494f9384a45b17bc916529f9aae01fc664909d253e274c1b58015002600444239323109247f458a8683136615c458683ad144638944a68939255b1bb441f89eca53f0e049bf522d8ede48b294ec0e503da053293ac82306ee454281cc57b0de6260a43bc381207221dc1a552738b4e146c7ab526f90922efa934c5d70912172a0d0c1a10cd9498e28a851b0dbd497e2f39124a49f2a4c074829aa4532fac31d8c449ed33da45df82fb174d29eeae08a7b26f5474e24785c70217043c085961900793dbe701960f0fc63dba8e8c5c3039a15128d9d6110a8a07342e450e78196164285ec255016d41b6026803f06fe41b20aac5d307064c4c073815124e60552854c3831d9e41ec0e0961ea07f069c6054fdf871e3f3a797c9351e53497c3a14ef79ba243fc087937c85732ea415c8bfc9dcb1b643708e7b833607ba706cfd1236e42f2464c65d053623244374e0989be1f3c3c54a159626211c59948d99a8234442b888c710ae163c15281870a0e393c458805911d2263c50a8e091c1a034418588d91dee260a706c00501524ad2704cd110ae2163c2838981088610d43d488d901a202a405389830f0640fa46ccd110b1e141c88788d918e514b600280a7207e477c29684e49c0f19cc6f5cba9108e2e62657cf570b4e117c3354af9989a209a37ec5ed262602ec9dd92790a3619aa262c935091e45bc3af8af90412589a0d3c04d07060dfc01f80b9022a1d8c0d38c0f18362e6c5b28b470dfa221c7a08caf14962914527867113f227ac7ef8fa11c0e38244228d390eb2304c6318ee4834f214c026838306fe02e40d38671195e2d545d484c50b5a1b241c796b68d932ea45e082fb0d9132be026837f01721d8c4438f410fbe21fc6708849288e327c044937b097a570453dc56700d60bba262c4c5034e)) (q (ReplayFast.packedGroup 6 0x4124976554b9a82260442d86150756055c1d4553f96d61e6c5b3553788ae1c82a8fc6f1130607fc3974df9a42e37e46644ea18cba3a82794cf290e79403e8079513908e2e3aa87c5d913a5005600a85c49e93006c7a4550b848a353c50382731d5e0b943e695c10d3a2124a8a4973911a1da441887b70e3a210c4378f8112e65b9a16ac2d52dc95416234952a9213090c1738908a98f1edc44687691062574c33096bf05aa0bbaa5cc2ef101952b607194ac8cc3224433095f110de158c00554ad86fa0c9206ec0dd01051f0e3e196a4a8cb386caf84af98eb62be29eac4b527a93a06669854892e71d8c3db871d0e364854446802b1a4e02e474083850a920954b13823108560ad4157968d10de25cc40954238d26508aa1ad08110660e1485f8f2f2c4e1234a1c542d8ed23812a12d6e9064522be3d588aea8471a54008541dad2a24f2a08c5e51985438e2f492109bdb20dc41a876f11311f7609a8137014a03522a4c5490e864184a1c8dec8fb71f6c3ee8010a1231c346468a3b0b0a3d144128c43028e303431386311836504462246f78dee0c4c031831705f20f049294dbf983616140a38c0d0c4e0e046188bfd200a42446138e9b17ae17d441b8dbf289542463138381065a04945998aef154a571c23985331ab2271c61f87691066223446c8c449b7f306c5f58147181a189c6188dbf17fa40148488e9b21c536fe1c0907b074e36fc0095411911e37a29fac1c1037e0d429f5c631180d10ee733843b11994f9e64a8eaea4670bec9199002a7c315e42b88bfb1a722fa2793c3c31e4d4f4e2f6838301ce05429d2c4912c224d0a7f7c6252d723fba9c2c84f2009027e4f489e7137a350471a809f118d4dfe4228c32a4b3078c92c537d937a3e6e5e88f61184138c66c48d112b65324634f801090c7388470548298f622e2206fc0df01051f2e17994ac8f2b30c45d48b731eda2f022a1c9c9137a1b44b3a96c728ed10b6431842d108e051c44b442d90c6144c27891db09e6022c04685430032006c216825b246e0d2408e88750b8a225c41485dd0f2a4204a1247958a26470c15b806d0f961c643ca801909e651f471847958e361e641bf91a526e648dc11782111b8e381408e80830bb217742e985c1028e10c443187950a263e6c443885123ee0c9405f8c1b17ae2dcc0a3885106fe32447ef8753185e2f84388902a992354c494d8b5503c63244525537386fe48dc04481cb2ad942962b882670b1e0e5406580c52149473e31591cf1f494d9642591db0f2d420e37790828fd3120c22784ca85c70044129828d0fd20b8a9aac48f0b8a1a34997c5c923a21712991d22526c94b6e0df86daa55b1c7438d822f08be01b2952c0e90cbe16927d9c7611f654a7e15b82329f6758442a24f559f662a3262dc2670c62316a2ffc6e71865021e2e685c7091217fa042c1cf1ea9020e0418087010a004294dc857188949de3188beaa4eb21345e04eb3819a087c1ab82f31d663434596525586ae3ab290ac5f3198947f65f58631181947b65f3863118111f8e3f187e10021474e36f86dd0aca17ea8b2cd870b9945462438fe4a29f1b9c19b512d976e2e7c6dd8b4aa2472d0c5b08bc517b2003c5f850d1980e2fdc5c48b4f182a30f433981e30c563b5a84ec847180e20cc44081e3282e5b3461e5079981e309481b8c7ea08b0df483d4ffbadfe34c4347865f02324b6a7f4c5a10b4a11647a1c0e900d93bc62f1912c8273173c4458d310d1e1b740df81389d6337948e985c49cf71f7c87f4dff91161a3c43f4def9116173c34785c51bde21fa075c4951b9600640754d4d8aca35326b4d50703dd355e73d86d89a9b1a3c6a696ff0dc2022473d4d4d8aca21242eb868f2a2a345e2e386e1037e0042669c20904b131ee3b28c7a998303c4ac14c7b8fbe380c9bd4b3181e234c258ac0e71583179c8b24a2b8ae23a7a514d31b29f528964b58a448f071e0c3094a1d806a00dc98c8aba942715e4ab749ed843e19748b285a1017e10cc8f649e38ed22e8a4e9c889106127361fe8010934b0c1c1d6830f134a56dca5449b396c6298c60049a5ab8a2f7a4b9c88f0ff6581a3d4c95d12761b94b34468397e257345da409b9ad21642020c37f064900762bc8d7e802b3fecaf44013abce17848548111286a172a008c0130022005400e938500821a0c3ef809a8b5f02bc9ae43ef8eae31b2163c6430f42215a03fc043298101069c28031a2a200ec8a787511aae00540098011108e2c5403f89cd0082209451a8d41006215e42b88a2b145234c450e883d1bfe3bc44f64041a2a200ec1bb914e80630054009801100fe273441e8dff1b124544018958f13d900c600a8013002200ec8a7807f139a1b944238b15107a37fc4c18d8922a227446a08d110ea226944b98031042a0b1c5148cc11e860102163c63104ce514c2c7843d0e0e398c42f407f8026005400892a50076453c8a8875100260054008807f1452207c51a8d41108e2c54318950f00260054008807f1452211c58a803b229e45443a8881f146a35044638d1104ce061c3188857054a25cc4d285711dfa141c4698a131c9e240446789810df200c41c78f431f7e106c5988a270f5101fe41e8dff1092010601d914f24ea28fc45e8a331a3a28d44238b1522a200540098011134a25cc0188d5700fe26cc0208a25058e) (ReplayFast.packedGroup 6 0x469c59d836b16e9381e5cd8e07172d58de5c790e518cd36a68c98da8ac5f0ae461f52559702303c5e49255173558b6247873c87b3067415a831f07b158ae15c9625907a30fab0fc7691e81581e73796038e22389aaf6ce27019a1c42ae7cb552b9e36d471f55b3975a2cf45d58b5b001e2ed254fca9f17c155c65a98be92aba2f526abcc07169e2e245868bba8a7f5034ab8853f1aad561ea0681c125d1320e8818633190623daabdd57b2c6e2ce2abdc36b06ea2d5aaaecb8d16e2003c612540da5d23bec0f7537d892a14ec0458ee490cf2f844338bcca6670f1485248c99192304a874cb53174e2e3460c8be921d22efa8f4d37d14953c96a068491189d3ace3138f9a919323245f14d0f85722f92556c2b9182923265a68c050f622e1a446c6750c25130e5d88bad167a1ec45bb440589be4cca15ccf25080a223455685ad107a0ae46f88d9c8573210c4468f25155a437441e840523d20ae43b787630e8e130c75985d32de610cc8f98117023220fc4648c2727ca343ca4dc04f16b5343e687821f171d343e5c78bc11a1e298a848c8f902692ab64218405212220f45564df985ea24f2556c4c305721d8c8f4949b2af62234792904d23d2210415c87630e8e130c1bf8d9d155a179441e883f1bf240149f2823918622ff478dc4731e3638caa4dc2b90ede20f45eb4f25a9360ae4261876f15ba580c15c87631e4a20f45d482b9107a1dbc5eb883d10860ae43b184c3107e55749f28b7317fa2f04b168b54aabb0ae43b184c3293620f4421876f0e8e57b2a4dc405212320f45f54f25907a30c26dfd57f16f12a7e60e95b317990d3e0a0834e880b20f42024867970a30745b48bb706d255723d4c3e52465101615c876f17ae210460685852122581c221884323d20ae43b18747098622346df8f250f520dfc6ce805f292217641088a9f0412332490b8119080a20fc9f289bb1e8a1c34433862713fa20ac5a38b6519a2153c85047a9a122210c42085851b7e223415c876f09862b6441f87a89e4b36fc848960705721dbc3b187470b0a2ff45b98c3116aa526c93386e506fe265c02f8d892b0d36fe8489607108647a442082b90ec6223475f8dbf2c3e40145fe8ba918623c945e0561f911a586e2f98d669b7f0ae43b1888d21223afc4218de91b7d581e2618c26ab672e145b4800f16954246ad9858523d20ae43b787630e8e130c5c78c2716e630c4afa9565043e0da43729090a3d321048f4883d1f8d5816600857117bd578e5b1857116bd47a644695e3209a0ae43b787632c0a174c6ce96f323e6045c08c96071193197414d88c920be47a2b03c88d09860ae43b795e32c0a174c6ce904d0ec65bcc41a91f301e210cc1a9883d10821d1c5eb8c27181a2dcc5aa96251836078c02188f702695816420883d2b89578e15c876f15ba130caf19603ac064a1cad95603911a3afcad955e385721dbc3b184c30e8e210c42095d92bc620f4af6c5d32bd211a43ca94fd12bd57a62e285c92dea073493f85a6abc720f45fe55d9903220542bc8bc716c62d145cc849b180557365cb8579173157165fe8579181956de9f28982ab67130c41e8c2705721d8c41e8c312b660ae43b1883d10861e52ad9c83d171e256c6cb82b90ede20f45eb95b316b2298c4218b90ab6720f415c874716e6560e4af8a071a9e256c6c486e5048a479410f93cd09424572abec9471c6555ee5c78c2717822dcc4db8c30a04b2fc45d78b7d16c226dc5f94fc997962de45d58b5d136e2f32759cbdf175a2d7c5f089b716f5288e7598b988573210441e888d10620ae42e985e5200a17b4419884314460dfc6068bfd0af22c765e096e316a91a0e5f886830af23002511c88d10620ae42e984c3107e210c41e911f171e309c5fe8c391782044c5b985790dce409215cc88d106220cc421883d09860ae42f983830bc217d4abd883f107a447c60d86271f910ae6446883306a620fc4218841107a130c15c8a2306fe2fac3d4d06d181a2c745da87a917392c76836949917ae2f045aa956517522dcc61880431dc51ea62b882fb0f51288e446883114460ae44218b1c9d6730045e38b6316fe2d147598bdaaae72dfc2b88b7a94470ae4420883d09861b4451195f4a247448c5be4a238572223441885f7106620f41bf80b929350ae644688311066210c420883d0bba00b4368900514460dfc15c4a23911a00b44198353108620f4261911f171e309c60d811316aa2dcc5118beaa98f1ec45a147f3811602243f94a23843e288a58ec4c30bb220f458e53f396b60bd45ab53d796b61d645d540bd817a020a882d105170549ae5be8abd16c1044e5e082f5171d00f6089803c9f932dcc6138beb187237ecab94fc7a4d62faa3d4d3e51036258c3ca46cd9da225443d493f289871da4446883109861da43db888d05a9130e26187690f6e1c74157871b111a1794a6382312be2006c9eb44c38f6e1da444688131016130c04487e705c20b7c38d871d0422210ca63883310620d4cb5f8d270bca17cc36693d710de00641d5811d06a252647688b8f061e25344b9cc691f8d130e3db888d0ed23f244058813107e1c6c41e94c710621fcc26196bf0bca1b344b9556d85be0b4440542d5ad7e0b5438e51938bba1d9c24491930a964cba77dd2e900d2066c77d55358106004499a84512a69370e3b58dc2a093))) (q (q (ReplayFast.packedGroup 6 0x8ec0a38c0717ca30f43188571024a2c9c5718a990e25314e025823b028e301c5f28c3d0c6215c40098bd1185604945938ae315321d1c6608bf718a6040468887128203205c2398571138e280ca518cdf0b6e357c397867f015e0ccc165810098a708ec5f2801317a233045fb804b185630fc0a38c07187a18c45938ae315322db476f8689111232c45c48353078643840678f3912b6314c8258ba298a70cb46294f39878618c42b8957f1a22365c4c19083072a085c37883149dbf08ec0098bd119822fdc0258c2b028e301c0928c150a6657e44e34cc1987e4a1c5d18cc105f65a5a660ca9915c62c9c0258c2b00262f4411d8be5028e301c61e8ba31e722db49e98b8907060d741228add1982099c76f89b89983012c11d8147180e2f943188125164e2b8c54c80bf11b233040a853d386ba18c42b883c305e6389cb038dbd1496033c06389bd12760e5437788c09e7308ec5f2804b028e301c2b8801317a230ac344868f171217141798b6d08d23ce49bf5287987e0e04516804b0476004c077c11107022b74a4890a901dd1c4e46c8590847708ec36ac771180d08ee61f823b0daa2e24389801300964a1c60a937f16da2e8c1268c2b048a0d541798bd1078618ac9d7885b17ee292c8f9895d01e24c62943c23b16da1c4c5d186d517120bcc2f6801317a2012c615884518661bb49438dcb275e2fdc9e7c68f0b894ebe23985791e714a1e5b68ba317a230ac3498849177654ac234850b0b8a2fda79cc6ed144e3ce28f4c0e50cb2169211dc23b187a1c4c025928712b6365c8f45287908655228f4c23b187a1b545c4871317462db41ab82f30bda169c05f83112a725b7211dc5ed04761b545c4871317462db41ab804b05e630fc1e18311129a3b7e6348c539092552236ac0130e26048e073838315ba4c4c091832b250e117c92293cf064d0cae36a8ebe82474f4c1c185ed1db606fc19593bb02451c4e2f687131dbe314c5c44edf8e2617b476f8bf7159241348f4906f0026493456e8ece9dbf30fc826838100262f440258c2b108e22046588c0727fa30f2389c5ed070220dc826801317a2012c615939f17ee4ebc38b8713180e3b7c61e9389171230fc65893fda0e230547138fad0a654e260739388a75f004c02585ed07021dd441b539f822247ca8f4d39f20dd46f62f68836a2c70bcc37283570e9a0ed288ac24506ae1d348de5071908e22249d74013802621de4248c3e81fb0d7407e40b18c2a184c0bd841b18e1004e61f8847180e41c41c08945184244545c48cb1182a02c45fb811110ee004a88acb6d177630fc838894518420e044238c071f36012c6158369136e087c2bc8571001a2fdc5f286252df6342a838c04b187e17d48388c150d12274c3b69546a0e3012caa4895b1a8230fc4238c071f3637245dd4f9bac4a30f276fd6df209920e62bc8c0689f3210444c4263937a42da025cc3f0096093641e8c3c82ab1d7c81682628097211c6038853049a05545fb8579009617cc4228d6719d230cca0b8b8918421b9c6338a4b1bd2458a025cc15049a055427c804b04c733a43af90c10bda356ca1a90710a91012e60a84f91746211c603862b1842012c1a9838316da03f45c4404b982a13e4126884722a62f9441c8c07182a18ac42985851f36098c02544f9908e301c315824d02aa2fdc1c0904d17ca13e42fa931718423e6c05889bd216e2e2227cc24d209a2f941c08847180e18ac6b38ce910762e243b391e91c4d0936424824c81fb0f0c1798ede80972e8c0aa8c07187a30543158bf70ce615e40928b2715322f94afc89c713ce4bb49fe92a11c2a1ad407e84690a9e13e47178433009659da27cc9b9137a25ac52586130c2a231c27c815f078a4452afccbe5180e30f460a862b164e2b8c54c8d1111b25b1a126c847180e220461e8889182a18ac0aa8bf70ce62eec12685f50bda2f946a88a4b149e26f44e489eb2cee38ba126c881187a2eec1d98847180e222460a862b0e4a57e417a8e27149629444a8895d117a5a646108d3706a60e045b6800d174651c4109824cad33211c6038881187a222460a862b17760eccafc8e27149625445318b6cabf330f4315815517ee19cc5c4962107062b7469b8c2110b602c45258a4f250e26f44e489eb2cee38bc5f241559b5230fc4238c072bf21d7c6108b6d15ba589461e96991112305431588491776097452589bd12a23e6c5318be502aa2e22b4cd625187a57e45b6875f18421d1c61f939b174617846b38845171230cc1ab821f18da27fc4ab8cbb2d2f21245dd55f9987e1784afc8881106157e62f088312bce2e249cd8ba305e630f46d48c3f108e301c1aa8889182a18ac1e18dbd042257e405f85e116da087c61096950e3a329c65788452bad36a63b38da88dab0e0c2f0927902aa1b5476d4dbd9b7a0c3ab4ac01b091e3cba9cdc3810bc241bc62a9695158a4e6ab4ac5e118aa124483781cf27e15a4e39c9216a7374e6c2e18f8ead0b073c64f4e1f8c4e110c3ac8e1ead07213c40056698ed222626f8c0e724b902ee4238bd71862051c05d8b550b0a2ea45b98c3f135637c441a8893108e051c05d8b5517520d7c6188841188a59664278ea2aa3b211c0f18b7306ea21046228c39184e051c1bf81bd11ee594c5eb8043026e02fca8e941b8866506ab29c5e91bd958ee3f18740a34f) (ReplayFast.packedGroup 6 0x451e41a88330bea17743b78b3d175e09740f18673228d4b2e2f792ee930b4b844c28bb3111200b45dd4985ab064b840a38bb1175a2ed45db898525962d6a4c2cbbf028e2ec45d68631257e26145dd52cb976a1d345df86ad0c6215c43728a7516062afc1c1837f167a2e44122901b13d2292ca88962504b9406e1ba89bd124e4b2c80d8591220e032c46752e197762ed40a38bb1175a0ae45df8631175615c45db8e210f3621145dc4f3f8ce63a6a785d583177d3b7610c858b24313ae6b568bc0999f15c494b43dd8bba3cc48648eb90ece122400a86cb1dd101de2c282b9177e069c0a38bb10d5a15c415c8bbf093a2ecc3158a75160601dc4dc8d11137a25ac4f38a4b1e5a184c35a885b10ae13f429182a5223101de15c8bbf0ae22ecc315858f0ede127403b83dd148a293c4b589eb0c261ad4b31841b0a46262e224898b0aad0f765da8bbf0ae22ecc3158cce80ef0ae45df8571176618ac2c782670b0a29d4581901b087a261479f87152496393c48083dd00ee26044f395110a5b56d45e040778ae21854309852d02be01dc2724985975a18c42b88a4b148a293c4de89c912d627ac133858f0866110c2228bab2c4a185430980a702f63b745d995990d6a057c29189849dbb4b8476e8f0b175d58963b79625176617bcb20cf41178158963398bc1175e221c7af4c9b8eaa5bb464d8af0abf319140658e2c91b3344446c8266abcb0be406383128b17205440c858aab070ae45dd47b38f664ab29efc0e51a921c6c22f845727be01b2a2cc5d124214ff6228965e94cf0bec4538e6711b64f2453353dfaca2036a9e0c03d2703058c05e53378bce169489280daa61715a429d868d0b8945ee3728f1aa1c351642c84f998ae2010c5258a4f137a23e449389eb04ce163c0ec80bf018a10d41938b11262902c601180b09e4f0dd4b684e9185ea5a72430c85310c103be9cd80ee8e6b2b6439a4e6390a64382641c0cb190539362c296c69c53214c7484e098b5a4ff26f0c0231cc5366e00d917a990b1c949e04ac58eb2560a516c3551b35048619681208b8753a4af2442d85e632120bbc36b1e4d05ce3768e0881c31974b54408381c2020a0b4c1690105058e0b1808282db05b40414117822e020a06bc0d70105036e06d808281b3036404140a38146020a00cc01902e5005e00b81768237005c08d411d802e047208fc017023d03b68758b29108e08e4076868f0d3e1a749dc8081267a4f7c1a58ac51e6208442df85c3010620f44398849108a3674516845109a21334218876b1c9903b611c90eb108e4cdc985821127020d2c08c80111bc24cf4424887f107a2114076842d1116221c516d531145a3e64a818a4b299e38a27ccd5351f322da49ac8bccaa6b2dc49ac8bd49f333e645af95e316d63aa437688b514693e663a8837b26b2016c1d98baa945b30b45b78bbd16a22f4c6208c171aa2078c1ba87530086369c525442da1d620f421690eb169e20f461e8f99108e47b45168e6e9f33577c61d8b6d17a228b40218c1504ba292c0f189f386ea369a216d5df108e207c51a8d412c8259dcb128b5281db4cdc9c0834b0232378443f8ac5108a20f4008933d21d62ca404188471fa212047cc84510bae10c4a98842d09e21c6c0348dc30e8e03b419283ab1876207c51a8d4113e54e061fe8080a6174c2c02f834b07fa4daa99bd0eb1652022c0469337090a4e04a9a825aa66f0234045823921d62ca442395f901e2045c98580830422122c12d883d10924d34b0e89352d1a1d1c99b80bf064a0eac61d9641903e28d46a096412cef30f412e969926b22f42b20cb41168a231c5a95337a66e207c51a8d412c820974b4c9677169d5a665b1863116bd59de9ae8bd0ac832d4c5b8935d17a9589612e83b3176218c45d65337977a31041d99336abf343ac0458b2926d648da99bcc0917ce310438888c6a1d7411408883a707fa0fec1fc8ffd01024ee42e395f726d6178412d822d269e469499b883d0646038c3e3940f21d557de24285df0b9556663139598ab3715c4317843f1df9551e2b8862f09fe3bf26edc0e50cbe376a07fc67f01fe42d2a9ccc0b183219cc5fd4fad9f5a3e92a94c013169d529e05f8266a92321143d58c3ea90f004c868547980260e12a1acc1903c62d4a871c76d21c54ff6a4394790b6a38cc07d8b3ea7d70f9469f53d3987a30545dd8b4f28e234fc60353d197662e6c5a395cb17dd4d26116820ea6372fa45ed8bad168234fc5ee5301aa6226e44de8c69149654a442b945a905b1b6c41686dea50f18c45f25285a7d62f92924d3d117c1438698794949f6f48a460d4e3f8c7638fa7caca7d260235720b5c16b01053ce68d280dd064936862b78da110453bce2cf95f726353b7e2b78ef310453306228964098a7205442b85870e11268e33986d48e271d5c7ca4335a2f24a1211dc365147628cc19a8a0718d2347497991e501fe205440b92491e223edc46d404b8306062c35c40138476004c5e887130be6178402581471856529c5b68be5182a2fdc603862708e60c844e38d111c5e10fc21a8673139227a44e58a071ab22c9c5718a990d6a566c2a989810ae2477c309951f014e229c58889a311b61cc43e884e48e2758ac629804b0476051c603801317a230ac38989c719822fdc2398321187e274c60a4cb18f9a4d22389cd110096)) (q (ReplayFast.packedGroup 6 0x98c57688872da2051cb028c1d27ca590460f87a10f462c6c5468ad71ace20ecac2876f069a0bd4a7b962501e20444513894d2d4a271c9048e90adbb2bb444396d1028e581460e93e5106a17cc2f085f5206e5a9478d9624adb3214cb2296d1028e581460e93e52a7e2bb47f9824521ca221c41a85f30bc217d481b96a52c4a373c78d56d5ac02260ab68caed10a656cc8a956cd908e051c83696c7909e5afe0278262ad733cfc41156b7a06e517e42390e482db05b4a2f8850ad6b1f8cb168116ad67123c24881192c32045a436c2fd10d9042e247849102155ac63f1880cad535aa460756afad5a307c3d395dcad5b1e8c3cd958aad531e6c60956a597ea1e6c5f8569d8da255d449e8443128e560ab20cbe30f362f7ab12cbcf0f362f2aac1d0372a2d3cfeac18353282e3cfc6128b7106ee0d741b496451fe62e340268f9f185e2b745ea925d028e56ccae4cbe91d7e586c5fd95392a623a6a79fd58306a6505ca9f8f3f06ee0d741b496451fe656140268f9f27ca307456e8bcb24ba051c5ef8f972c0a18c4af78ebf2c362fc481b95c91c6557bead994169e7f54fcac18353282e1e6c1bb835d06d259147f99585009a3e7c56e8bcf1e7e2f8c92ec0e70bda4134989889324b93cfe3cd8c29282e16140a38f970c623cfcad9c88721c93cfe75f961b17ea3cfc6095583ab0654fc1ba9510ab0b57bc5c1558396e20dd45a95511969a1e6c5a4550ba84621faa45c2fb06ca1c4a9fbc7650aba2022669d04f2ada334a9ebc5cf09221712999c51b08c54bbe5bb8263177a2e44768948a9a87207c6a184e2a507176c62a52058786231a732c70125052a1e1c08a86911f0334b034263977601de03b87632c82098c2fa8b3d0bde3992131c077175648142f985e1175e098c5da92ef02a9098e5d982b9177e223c5d6844325ce26f452582b9177e098c03b81a7257d48164478077240a02e42ec8b7727ee56cc03b920501722ddc1318b3d111e2eb42ec8baf1c8226f452589c312ae0ae45df8f0102ee217c923c2112c25481659e8e6597660ae45df888f175a098c03b81a72b0a2dda447c26300ee29d45818abf111e2ddc9238b3d06d62d6c5dd82b9177e3c049808bb303c65abc5258a4f14a223e44f588bd1cca3f2c17392050bd21afc35c8bab0aaa5b644e2520580ee2eec902875f2c814c062f28cc4a40b223c74b924716ee2ed459e807714ea2c0c55f9583177e4c04525933320862eac9eb9204a6674bbc5dd5301911e2ddc13196af177d491e03b9247070246ec5dd52f39b7a0844211524780ee2d6c4478b77172217b41319583177e03f45da8bc10ebe3d045dd4edbac42048a447c07717760ae40d38bbe83e30dfc54b85ed209a039c9c4924715ba054415a93131db6043403681f1111e503a848c37f069233240e590f09e170dfc12a83491992072c08e4eb9999a0d42131c07704c62eb475c85e5198a2eea75ccbbb17660ae45df862b1d71342e10482308a5b03d4062807d8b2601f409942639e1618c475c407784c62eec2969091028e2ec45d682b9177e18c413196250ae22cf46858bb31c7a01dc5bb4d0b84c62616449802c865f4f1c965426384c62eea077c5e101dd098e9809091028e2ec45d6898505721da45df86311a162ecc4498d27065e38145d78b3d16ee098c7204d0b930a1da498092f3175642445d686ad028e2ec415c8bbf0c6226143b49301176e2ddc95f9607149603344e48b3d0a660e046858baea60342445d68147176215c44c28bb7172254445d9862726022ddc768835517760ae45df8f012b225a746de530197762f04a888bb3175642445d681471762189c5db8b910ae2261453a8b03157e0ae43b48887177e356c5ad8ad9167a5a943a98043260221145dc86ed2a16293449b88c705fa4cca980c8870ed23d0415c814726021e6416a5511ad5217cca888984ad532614b5285d92a215a965c88b3d17562edc5d789ab16b55a763768211115e2ee2b3bc76d1b7142464c290910bca54465dd8cc38ed2330a979ce0525df221c5e05091977642445d58bb3176e0ae45df92ef0bda174c59e8baf03c627b475c52ef930a1da4b205091a12226144a285e919ce11743b68f3109aa134429d92e1100a36e2970c5191b7142465dd8b9116b626145db87691782221c9a08f411a7242445d585ed175e2ddc7528b3ca12326143b48bb716b62e4469c8ce7175e2eac09189ab167927b63158a00930b2ed44c28bc121222ecc4f6883d177e2cf497a835311122edc5ad874d108a2ee43cd8bbb164a4d045bb8bab06fe2e444d58baf0d1e34c49a1951501e211a46e592f32342291431291f493db26145e0909117664bd41a988890bca2edc5da8b5b0e9a1b94344904d16ee3b4474b8b9125c227b45df52e19e0203f49d094f8a1232d6c5e08847176226145da8bbb0572221c5df862b212217b48268d67172203f45bb50919782211c5d88bbb05722efc315898526822eac5ad8bb7167a0dd40f1804314022ebc2e990910ce21ae44f488f9026a04dc07880bf23e6169a848c845195a47d40789091149528063398a010a6531c63a686e51b120e4c1f08c70a59711cc2bc8997138e16dc66f80f9298131c66c48d9713a244c49038c709d873b0c18b51478ce232b24c2cbc1028e2ec45d69583177e18c4970898525962ecc8a388871775) (q (ReplayFast.packedGroup 6 0x280c6a08d15008648f49e694c304e6149c60f82e72d5a3eec03f52ab95da214cad94c9194be12746e788531e7e54fc88b847327ca1cbc505892d237e0c1c8cf8a09128e280c6cb8d410786376468a8f1b237220642be830f062223040c48e26809719cc3158a35146628f46a08d1d13d6216c152804a83531a74648404b930215e42da804b0d72539c4c18615035202bc727839727513c3e338911710a6211c3478f971e1e5a9290ad225218d3ee631b8fb8a22f297cb6c50d98b9e03ac2e250538af231627f8c84904c5394e2f68d9e9b8b0e148294a5f90a6439457688531b8a59143b18847110e3e5c7f896a9109201dc52f95852c72356ca88835310a6394c9f58ff29fe32bb44298dc52c8a1d8c44388471f2e394c98080b92a1e2124b2095851da25a9403b863107724854829951106a627026e2c8531ca63fcc87288491d220f9457690d910a643943ef88491d22394c7f982fb06c23fc44bc895d1aea3f743a38dc49fe31e6457696a91116214c4238f971fe2212474883611bb23454a6b9309119a243488b8747104228d45198d4118d247d442a86311106103cb2080f12a1203ec69896a4a22f2bb4445879910160b947fc88491d213fc61b08e37078e18dc7ee885b0e8e294440588bd1fe14366b2788531ca63fcc6288a351a8247d43158106a12743944238f970c562a8a760c57108863b02748cbb90f362ed2729c85309d6439268ac7a50f42307a275ce9110a61e64576959107f60ff400890932c8a13acb52852107f20f8c4238f970af2394c51a8a332a7e3cfc6a08d1d1a2a47d433f88550b6a06a496c50938ec6221c88b8ce09d235644748849d15da1e6484990d90ec6221c67088091016151cb06960f14f5436674884eb2d4a214cb2290930ce2211c7cb85792b222124a9f8f3f0eb6209451a8a331a8234742d8846922ee508cb54862b23e9424e42988471f2e5644576887f1092222c44396a92c8a18acb668e5289d756447488aed10a613ac87288471bfe3e5cb54862b2126591442491f5149654fc79f8d751cf9424e44393b110fd345651f88bd146a35048fa8e3710aa1424b5c44eb89d612444298d152bde004268ac85307f64392275d59109d64eb42e688530e8a45dc9dc90e489d7564468a96a909d617348bb8d878d1a1a4400844eb95da5644a9f8e9110a63454b548f3f198e591473e8a3d1b0228ec6a78a351a82313c94195110eb6010c0788119022e04d43a291770472361c008827328824364204964109d6231c7cb4d1595da56444298d152556591268ac8532b223cfca9f8e91065a1d6c41090e5147a360484985cd22ee3452849c0f10222424ca8856cd946a35048fa51818fc24542748d6251d224602b5cc40d05ce5abaaf7c3fd21c93a4623496251d225a944298f3f2bde5aa4b5c9645104628cc68e8321020d5ae6b548aed2d3a59f6b3e9584ad6b4d0487254bb8af218aca5d85b0acfb297c131964f90a6591e42490e4abdf2bb42b288530eca1e64ac8880911164392ac8c85315da1f7c87251918af2041a8c0caed0eca1cf43ef8fda9d232bb43b2848913ee3a4408c96b49d23214c2448c792a2233b42e685c92c8219c42eb85dd2d52591431d8da29ca7214cb5c469bac9e59f234bc69b0d2e004252fc8531e7e54fc1dc82f50d5a2bb47298f970c5633fc6de8a4b148a0094151821f042625444b58c1f15ae2c6c3d0918123225644b2095ef1d221384309903714be309aac8d19123022bb42f68f412da9464635688531ca63e5ca9f82f507723cfc3158dbd043e33fc52589512302464418395112d9a5b528c8c8531e7e0bd41838aed1076309c4d288872b2234e4b525181aa7e0bd41dc838f10a63cfc7298f970c5636f410f8c1f0f422c6c56b8cff14962544183964713ce25dc0128aed0ec620eca8881e323023c8431c9191138a3f4a729c3070d5a394ab6ccc1d0f3630a2b6ac3070d5a013ab68cf3f2656016aac8d6a90c56561417a838f0af24f94ac856cd95da221cb548853108e3e5c315958507720bd479f87990ec61f7c404880b0e7a1cfc168853b2d9a5a944e09641268229eab66c7df1cf629eab5bc887009d5a761bf804cabdf2bb4b669604ab0724e44dc8266a5ab34448524fa9937a24ec17e90a4907720747d48fdb070220ea7d4d53f10a6591460e8aed1fe609147d495b521c93ea642996451f5230740928b1b151a2b5c60f8aed2b06365c96a835307022ac41c193ef2a7e5614b008b350622289c10980bf21ca211c4438f972c0a15e481d8bf12d4620c42d385a502f2146c8e493cf0cd54b5642996452da2051cb0292d517e25b64b688fa910a6044456e92371d9e05440cb89a92bde3afaac1c8532c8a560c42996452db220ec872558392b63074576838129ba309c4248076a5ab589460e93e508e64b545018dcf0e5d4b569f292d52c825b441c083832da94b560928b1b151a2b5c4298585028e3e5c46cc63111b13ea660e93e5183e1e843d18b1b15ae214c2f985e10bda17d4b5493db2d4a59040a396252d6e15bc2398f972b065a746ac89c7139602a46888981140e4b9c30980b10efe07fc399483b95da221c41d87471f52373a41dd6d12c82214c0a38f970c62581460e93e52a7e3cfc60f96dd047208fc41d85f30bc217d481b95832d4a58944e392d513021dfc309483b8bf2) (ReplayFast.packedGroup 6 0x214c52f86031466347455190e5108e3e5c0839625222e34545768dc12d52159444585e30272189436c96ff28465a9415e8cdf0b6a5aba09cc85321ca297c09c86028b6b15e433f80f90b6909be5518f0f14be4f9488b932b10a6180c51d8a07299628d487288471f2e041cb128dd92a222364b2085eb04dd3c3e68a806f00e201ccb57426f90a6297c3018a3f117a28d46a08f3f21ca041cb128aed0f323c3cb548565111609bcac283c31c4e189436c86e32846074c3f38f35082909be137862524f109be073885321ca2bb478796a91116041cb12856514be180c51d8a071a9e4cac79f953f222e4f943cc805b07560ca47d482111fe63abc12287cd04de3cd6172880e9e1f214c52f8603146a35048494e918352407c94680109b83214c87288471f2e18ac6d1867710a643944238f970c562a8c0838dd91a2a0de40f18da3104619d451e8a3f2d5e27ac45e80710d7e0a7c88c4c91aa1a3cd2551c85314be439442383c71f2e18dcb6846098c82016a301cf3f2cdd14de346901e88cf1a446e041079fb6041c24e8a5f10a606ccb22869b222e4f9468a8aed108e3e5c23396a9111614dcb52881f08e628ec51992971bce281c68e94e51abe33941658f071c663c3c3e6951b015e19fc43f96af2d020f8c1e381dd06f24b6229bc4672d52214c083849d14be06ccb22869b27ca14dc0928379104e4a5c51a8d410d1e2bb44458853108e3e5c4248e9123ea0bec31286311fe659042e78d310b4a1b7408c905e8a6f119cb548107093a297c42981b32c8a1a6ca8895a31fe63f744248a351d220becadb446790a6211c7cb849d14be06ccb22869b0c56207c09cca351a822a8a083c49d14be214c0d996450d36445c9f28d150272041c40f8a35147628f46a08a071b0227ac87288471f2e15c4b2085cf0baa5aa4a88862b1e4228dc33a837903c6216c3388677078e128cb5782cb8e5e0b2c394413990a64644b52410790a62bb42338625020e43944238f970ae218acb2096a902721692083c8530a6e59042b881068a6f119c42a86251032127452f88530366591434d8d1515da32444108a351466259cb278e9121ca211c7cb86370c0618ac304860b2d520e84347888b07c60f9c1f485c50db237fcb5784690a9e1f3429b4fcd83ba06246f94467893a297c42981b32c8a1a6c2338ff3247a3e5c2b896411922016c1d9964f1d213ea61be92449923214c0d99645093a297c1bc836d2a22561483791f12775119e52f88530366591424e869b1fba28d46a0964723e906ce64896a508ce174c0d9483ba59e216a233c83b2a2254fc52f885308ce3fcc1af923d1f2e3244b52911727ca2bb4872884900ee0f94a958d3f08d24f3cb544f99825209c20d9c83b2a2254fc021885308ce3fcc1af9117247a3e5c52f93e51bb23454b2085710c62320c7cc8c1f15ae2c6c3d196a31c9e32e421a81b31f9a280a0d9c853247a3e5cb208631222e119c7f98dd90ae220eca888d152a7e010c1af8c831f322c6c52f93e515ae307c3d18fa913aa12746e791e51d5e4f1c238877f2d5e184c0d98618997332e4aba4f998f361e9c221957f15be2c8c7278cb98b1e0bf417f89bf18e6379c7a5483b90a63244b528aed0bc220ecac295b31acd20ee88b8a5f10761d2c64896a50bc2214c2338ff327ca3e6421984430e0e590459a85a712a654fc05f8d4f1972128488a4f998786445c52f883b0e96214c2338ff327ca53e410f953e88cf3244b52849d14be3e649d4846720de47c68f88c5488cf3e6464896a5093a4ea452f8aed10a64b54b54889327da119c9dc868f21c94fb603485630a36487a9dcd34308564df296acf9925aa59f27ccc853247a3e5c64896a5093a445c52f8dd90ba617842ec96412a225aa4737857103c6223cac2837f013e1ae4a73867521ca54fc79f8dcf10923e6471453a999225a9424e93a920de0e040888c5515ba054c2a381c327e14ea696a958510a648f47cb8c912d4a127452f95112de6590406686312c054b564298aed2b663672955c5d307020dfcb794c9d8ba620dc6e383812de53246429810710a632447f9911708e6297c9f28aed0af23274b5488932a7e47944d58a032a22260c179961b2b0932764298c911fe6445c2398a5f27ca0c844e58a0723ca54fa648d11708e6127452f93e515da214c648958506fe3274b54923d1f2e15e4190862b13da271c0f188b52a22590456e925ca47b214ca2f51bf8ce6041a64ecc912b0a0dfc88b84730b5a127452f93e51a2a2bb442988932c363674a88953f1e7e373c2f280432c82051c368805f1f2e084464191bf0cfa19fcb578243193946fe3188a5f27ca445ca4e8dd91d36528c78d8c1f1636271c11f87a325a9324688b849d14be4f94429953f1e7e373c6488037048608fc8df9511008648f458d92ab21ca211c7cb85792596260c17a8ff0a557445c42981e313da041a91ec0430786445c2398a5f27ca3764576879910a61e6c10f8b2318e224944cb8a0304ea12c46af82e50a9e1f34ad9880ea37f297c42985ad15da20ec8df95b3209946fe52f849d1b9e54fc9f288532c82051c3688f5d0c623e5a648ca5f093a373c183911708e64f943978a031b12324495591bf2a22413441d964108864fb28dfca5f093a373c4298f3f2a7e445c23993e50e5e282c49691bf060e467c5048cd11b02))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x17bc2f9884505f6260c3768a5f169a273c07d896306760d8c5b54fdb908a56da7b3c84527c906ce42481b29e6b2e146018be1161a2d2a787cb5716c62d7c5868b369dc310ac8404e2d8c6234545c18b0d1691382e5e38b7917862c3459f4deb9dce542a52fcbcf169a3c245d046c78c624292126cf491e5106ce13181b3108a17642f28f930bde17cc44488470d8e297c615824d1a332d3c5f282631ac64c5c3af8d1906a6205c6ab8e051e922e8ca388f292546322a6b1cc070c622f446198c211bae345268ccb4f17ca098c98b875f06a6355c7028f4917463ca417d80fb08d2507268ac4430f36143468c8af094bf211461986ed036617bc5e88b2715322b8c2f98b4f108e301c2f28be50bb23e4c4448a5f113e093252fcbd10e4a271c5018e330ce221fc3e695df1abd227e3188d111a82289c18090a507761e8c42f46c784c606cc42285ef0be61794444884705721b1c44f8c37185230145e78be3169a18c452f876910660d4c5868b871c0a2dac4d58ba094bf307c0838ee0913f1b1c13185f30bca2224423889f1806297c5c28d1505f62e7c702837f1ac5345636388890bb217942f985ef0366098c4238c0314be2e1415c924917c22f3461788451f260ecc68a87691c0a44b4996895b1a82259c4c196a110bd345660e911708863d9c42f4a5f96962f8415c8c2f161a0dbc5b446c791121f7ca85887f0ec61b1c701489f8572098c0d985d90bca3e4c2f785f31112211c35687250dda297c1968d15113e0d4c1bf8d7d05ea53dc1d6894d132a0c447618deb0ea6382c5ea4deb8e4a548c6f58e2d17a93b0e5a280cd17b538b66f58e0b97865aac59f4deb8dda24dc50393c7127a251c6729137130611cc719832f283a19fc05296809afb2adc5368afb16fe2e345bd8b3916f218c47808753065e34446a08a2710be0c043d190a4913f1c940d986ed0d5a22242ec85e50be617bc4228a5f1a2a0ae41318f93108e35f43a387691b82376490b8d53113e017a6ecd57116fe2dec5bc8b83020e18c47704dc18dda5274392830705ea53dcab8898313ea2654636952318022d246bfc32f179535f644488329a2b0ae413181b30be617642f28f931112211c68a82b916e22d7c59b96991afa53dca7a4d7d96ae20cc6b1c05f242e354c3b4889e9a2b0dfc5ab8b7127e62d8c5af96ab166d297e3768f9314be345449e894716b22cdc7848b5c9a2b098c17d8b5894bf1bb439282b904c63e4c4238a5f1a2a091417d893d126e251c5038e090ce221fc3e688330e8e500268ac2b9174e2e4c59d8aff15762e645ca87530c620cbc688850d088620cc3b48b9c94bf098c7c9884706a61c9491d86ed07662a8c5c98b3b15fe29c455d8b99172a1d4c021832f0c62320c6888d41144e143442f830306024c720d9c8450bb217947c985ef0be6222442386ad178a2fb45ec8b4317ea06cc5f986ed14be18c44318bf70ed220cc1a9884904c62c345be8e0516c22e5c551c2450f51297e2ec8a1797f60ae45fb41b3908a1764808884904c617642f28bd9108e2fb42f78bc50d5a18c450b81b31c16110c28689bd1496217c5fb83b901722df250bc84904c617cc2ec8b430bca2f644238bed11124c5c1a98b0d16fa02e45fb48638366218a301c77513a502ee5ce8ba10a5e2cec083860301760d4c1c28b59142e2e6c0f181a7173e297c5c993411751297e5cd804314be23dc4f3813501e22ea44238b990c5627b435c9147172d297e5cd8d411f4a37aa50bca1716b10cbe021832e880717947a093412602224c4248d310d1e54549a184952aa6100c0df8dff0ff61b8250bd301173e179444983530dce2cec55d8a7115fe214c50b876f1726010c5518a5f15da23dc5d48847109234c43478b9900ee545457e80f126864ee4987849528e6169c5269553088202fc50882a7034a04bc0b994be95db36246a0870910ae10ccb7c4a5f84860b9c1398a5f12492a8e0218b9f0d5a1b9c55d8aff172e2ea44238b9914be0cbe501832e94bf36246a087092742215a50bc5e5131f3d045d440bb8c062e74297810716762d6459280bb009a2dd205dc98f164a2dd405d8b970ba620d44438ba8817702ec5cd92f5175102ee5c98b9f03c627b405d8b98931f1dbc6b14603973a180c5ac87590e9a2e4c54b8b9e8c072e74297838516b21d340d38b9e8a5f041c09285ed04de2e745d086e70a5e180c4c7835307062d6455c83c318ce087c387ca4b13f22544761870e931f46ec5cf874d16b1180e7cf812507062d645928ab88a5f09bc5ce8125020e2e4c297838316b22ae43ac8b248a5f09bc5c98b9d020e46ec5cf874b02462d645928b7484df0e048268f9f110e2b7492e8b8f020e309c2f68381106e1d1c5928b72820f214c872885302725914083962504de5444ada8aec84df041cb128aed10a604e4b22826f2d6a59021dfc8530272591457681072c4a17a46be426f90a6439442981392c8a297c2c281471f2e18c4af6885302725914576888714be16140a38f970ae218c408396250ede56147028f5f005a3fccb5296a9237e35fa09cc107222e297c9f28dd91a2a214c87288471f2e2a8ca9f8f3f2656180c51a8a3b1a8226046a78a0729963c3c09c96410c6215c44638d511dfa38b44c182a51c9e01644808a17131e3efc20d8de1089207ec20f879b077e14bc3e9413984de) (ReplayFast.packedGroup 6 0x409449d8937130624e47e48969191a353c503895b129a11ccab78d4b0726467ca6589b319762b44165821904420f94963916b02b2411c4668437205210a2126c83d108a007c4e9876f111220d41a98747034200ac05a93e5282e2db45c48849043e1c2c4ff89572be60c3a0d9c1a1005622244248263016a007c42386ad108a20f44e988351bd206cc1fd887f0ce21a3c201824d0ede0a765c4883916da26dc615424d84c6100c3a393e5065a093414e83be88072fcc5fa8bfb0f3649aa14ec57905390efe5e38f9713422d8a14ed3e504c60a7454f8c2f16d22f341df89a0853b24f4abe8fc8849b2e145c38ab715f62dfc55c8b5716fa2de42bc8983065d06cea11950b07fa0044772855f0ab61dd20d0c8491da220f440c802b016a007c44488470d5a0cb4422884904c60bd45c28b87156e2bec5bf8b8d13a620d46f4879b1e021d1c55c8b57171200b47e481a107f637fc9358dd9065e36246a08ca92742217a0d0cb87171a1e6c42394232a160ff41a18fd70b8e157c93586d90dc2376432f81ee8057211400f8cc5107a30cc444801f0056331405a81a1108a505c373884904c62e244d08bd08343007c6628b6c816b007c44481a1016a0fec1fe9423002237a4610855f1dc902d644480b5011a542c3f28c20816b02d45c181a11092098c17a8889108a307c196884718022b5c58d801f0d5a06cca85887f0d1e2fc44e988350af21d1c5588b67049a095c60e93e5184200b44c18d7e849b22240d9887f0d1e2fc405a8b830342212413182f5108e300441e8c25065a007c41a8ab12d562f7c6f489d32a1602241a890f1023a51a42d285a70cb6431461041b38f9a02d45c181a11092098c17a8889108a211c600801f13a61d1c61087e70fbe00b40088c1d27ca2f2c2338a1317e1068642494ab04c602d461082b9184a4fbc5c18b9d06aa58044238c01151a2b5c58d801f11121ab49688cc5024a30745b394dd12b625746a08d9712ce420c4bc8b35042e53248b581f9208e05640ad815d0c6a399c453885f121a24c43d081e5050a0b9c20540b5984202d41f18889003e20d45b383531b3a2e743448b49108e33140168c1d179609144d58bf11092100c1319605108a0beca788c1e816b222400f8b6713a61d1c6ce8b9d108a02d443f88490f9a098c6108cc5183a4f949f394dc816b222400f8d9d0d12211c338868f10921a0a00fc83d0342007c05c85ef016a21142ec85e5108e2f946b18c3c816b068400f80b9108a21240d985ef0bca176444493170ebe20f41bf824d288e327cb42829d287207043e4882c803f0684422884904c606cc2f785f30bca176444480b507f60ff400887eb107a55ec00f931706823c5200fcf93108e55c400f84eb1e1e382c23e860d17be30045868b828c1b1b9c3ac89a116f638b45bf447d968a2d045a487591c5902d623e81a11092098c0d983e30bb217947c985f30c1a1f7c3b196390e7e0d4c11c80b516762d248a79232816b11f42ec85e51f2617bc05a8b9517262dd45ac800f173902d60d9847d10923b44422826307c617642f28f930bde17cc423881d016a288a306c47d0bb217942f785f32c1502d605a836306b22d5a05ad12301f6007c64592b112b6258488286e70de634446cb89fb17be2c6c56b8b671c82396c3e580b50c5e230223ec1a10be622241c29316853b386c2b441a18bb20684424860d0be62d0c2f28bd9108e2fb42f78bc503660f8c7c98a17172e098c5f98acb15022c3c5b080430ea60d8c122847d2466256c4af86f11a22353c3638271053a09ca306c5d903422fcc2f98b430bca2f644238bed0bde2f14424826303660f8c7c988890d5a21145fa860d1c0a20f45fd863120ca218a306cacb15022c3c5be94eb019a0eb4712894d12aa25944b58d1f22d60e7c2c885930c0e183413d82812729068641e81a094bf2cfc5bc89c185ea0eb41b589c0913f0ae4615450d97c22f0c5ed93fb16f60bd450941a18366297c1fd83fd0022508c44488451092098c2ec85e51f2617bc2f988470d5a3c242af87e526f61d1c3b4882f27ca0684538850d17c22f8c5e18b0b158e2f6c5ef8b5f065e37046be8d89293d1436538850d113d29c65388b4a913f041c9f28bc7179a2f2c5ae8bcf0c622af46be83b300be217c1088f368a1b041c9f2889f08861c244fe8d1f19a2143492492672d31227e60e8c0116362b5c5468c1f16ce227c19741a197d22f545a98c252aba26ec6b4940f03421b7a784c2631f26211c5f28c3d1e1234446ae8c2b17a2301c5a78ae3164e227c6194f09abbe265ca918b1fabbe30ac6038b4f15c62f44619832f16d929c65a28b3f16822d245a98b4d0c621d2c68a4a5f909206cc1f185d90bca3e4c2f785f314be256c4cb89c7140629c47c98b1f16ba2cdc7848b68963f098c17d8ad90aed29c67048847172a2e4c5cc8b3b15fe29c45cf84730cfe19f42db80f516b21d4c02184af086a2c4439786ed1fb9297e2ec884904c617947c985ef0be6297c5ca8b9316762e7c58f8fdd908a2e8258fc84717322aec5388aff113e4eda52fc9670bb2212413181b307c617947c985ef0be60bec52f8bcd17c22d2c4c18845185240e437a8b6901f6211c6018b1f15222b6c17d804306c6322c4b08d81128e04cc93688c5018a299c41e83b3185d297e424826303660f8c2ec85e51f26)) (q (ReplayFast.packedGroup 6 0xf54553822f06522a9c11786671a92167c39041538cea18a42a886b4829712240a5916f0ec2464c3a18f29047208340a982f118ca3ccc2e680f11146046c0e58253108e212441e90e92a624afc6a0831a84a7013c18d8f7704a50c6ea17895b146a4c64b248ba485e3054c3b087431e52083470c916f232606a4b088fb30d2e5a14997869103921744027944504a7344412984c31765094e6a083a910860eac622953110b5054e6e885df22de1d8408785c50a964e320a5c14b171d05467b78a7a829709340a8814b0bb61a3c4b885c70b8a1fb4247950d04a6413c5c441518bbe12243b096cb265d052e5ab82f116f22be451f88bd146631a451a8d1115ba20741c38b752bc209345c0875b108e2dfc5368ab702a217545bd95730c4e164477e8435029621245bb414b817e04941f288831ed603c4052823d029631cc0e988e5081e0ec4068415190922ddc44180f102a6171c0a8819724990bc61268b8b0ebe5a545c782f1021e54349a68f15126a094c248803a85e3178467488730b8d09de15c9528849b2e3c5ba95e1167209345c5827705e20c6c5c69649077e2df451f88bd146a35044248b771d063c0444188c701e234c45bd43bf9b762ddc4248b8e863720f45c742f1849a2e2c15dc963147e592213bd51316fd09361c2824d171e58e45c4424d849a0e145c4876904ee20ca126c24d028e55cc5bf8b7b16ae2dd45c28245070a2ce4af08b8305e22de44d5844316fa0aec2ec8b810c4e163c5c789b913862e244248c69117a0ae47418f6885e30e1418d8b7d0bba0bc218dcb8516ae2e0c3a6953b049a051cab98b7f16f62dd41228f31167203ec91f846917120ae49168b8d170219ccaea424d870a09342f482f1a07a20da126cb7516ae0e141268b8516722de44d58b7d0ba60aee41b88350eea09de4438b8e849b2e1459c8a5716f226ac5be90691a79068660388292a5104fe1c28d3681734b8c048944c816b176477485c90d2200b693f955308c6169a015cc3f003f00ac016801f1986004a016c8450056007c4e9876d111233a4661802d0d1e212405a83bf0fde14fa05ac68f0056007c4e9876d1112330c2338ee9281a14ec772402d9112007c0158ce9198630ac015801f19862db4015801f19862fdc015801f13a61db46618bd11fe211cc01680b50056007c4e9876d111233a466188470d5a54ac05c8b891b3a2e8a05cc2f5180e15e45138b27163d02d6015801f198630ca016c889003e00ac6748cc321da30aa015c01f1112211c05a81a10f9a04fc016802b0d1236744e988350e8e0934422884901721fb43f5826305e2508c41e94170f8a0aec18d85ff04ed0c6e7c98d1917ed09de77d829d00d609dc2b4890e857722240d0824d00561a24016801f0fd602e441e884904c620d41a98d9d027e2f542bb8b7117f62e9c5a9804301f636ec28e896084ef09dc5d1429d80da489436c85150b4109de17d8f7906a6292c52689f912ba28443858709042210cc2d3831b057609dc3c696892a8509360158889003e20d41a989d30e8e3674344802d027e068405a88470eea0ae43f387d90ff6508c9f286d90c4a2124131952d020e093405d847d09d509361d9885f149627e44ae8709284e110cac4402b805a04fc0d087cd016a007c44488471092211441e887913a6098c3a3802b27ca09343f387e50fea1fec3fe80110db21b840f5862525a20f6c20193f504b6083410482bb244a564c433850d020e35c452f424d8056007c4e9802d0ee906ce5d38c2f16e21b9414e402d827e02d400f8889108e2114424883d106a00b4820826306a609346ce81b2853b4f9c7b6424d853a100a09fc68f003e171c2f7950f0ece222400f81a1049a20d4347855b1dd212fc370813f1dc917be444801f0342543c126868f0bde1fb43f58d2f0c3a00422f7c889003e0684a87824d0c05156e42287ee849b1a3c3f387e50ff6345a0d0c01f111221240d086891b3a09342ad868f10fe3ba41df95150b8e02e4aab455b849a0684444801f13a61d1c6ce80b50ab620f45d385ef172a183642280bb174517be5c98847173218c468a8fdc8aef211c41e8bfb0af2302a2adc889003e21240d08d9d049a1a2405a89d3106a211c1a9847d09d602e41df867104c62fdc41c95cb2a5113ae13182fb108e300c5f98b4b0af236ec7ed895a88fb098c17d87470e4a1b943ba82b907ca54b423e8b63166e102c5b0447d87660f94372872505f609142bb8aa312b6257caec8d8912ce353c5f68bc5161e2b2c5a18393074215fc2c0804302b23e62126c8891092007c0d08d9d13a620d401687670d12093405a83530365102e2bc92b0849b222400f868f10fe3ba42e384bf03963b920d9c84704c62fdc6038ba316da30ac2bc86e515450686015884904c602d412681a1170a2f3441e8c2f108a445c9f289a116d1068605a86e5049a007c0d9884904c606845ba8b7916ae54ac2348473279e2df21dfc87f288e561a0d0c0b5049a222400f883506a6274c0d981a10056212413188470eea0e1415c840b077e37fc697884507c603c4adb895b28b6041c55e90948817211c444884904c611f400f883506a615c42bc840b0d1e37fc69785c52a2a0f8c09d8dcb0b4e524caf18b95158a2f0a23ecbc717322d8c5628f6c88172f14a3d8b97158a2d821dfc6e50eea0ae4a96874704c6) (ReplayFast.packedGroup 6 0x48c5aa849b19864a9461386e50a5a02d42348ae92a56280c03b884d020e2bb2296c5630d7513163608bd716e630fc0bb930118621d4c15c8c4511262e3ca088769184e087c2628bfd08e614b45aa8de917522ba45018d97166914b661f930118622ff423994110ed2309c372821f057231143a986ad16662a94577804306de0f0c29684332ad6303436a830f05ee31c450186828dab11cc4a98d97140e1a0e16592ca8a5b1d4c6c5915c898b2dcc5c78c3f02ee50443b48c27043e0ae462293011862179444986c1106a0d4c26296f3086645744ff8c8d12ae293455a80770786213418b8107017e1e1c42f44c582ee30fc9808c3128221da461386e516e6087c3608bd70ea6179415c8c45112637a45d484a18786458ca7c8925140644542508ae882ef30fc44981771b3e13145c781471f8e30fc618817711261b045b98cc3184e5594afa821f0dca45744fa8de90d062ea2262cbeb187e0ae46228147181a18c47e38c3102ee224c3608bd716e62ccc5528aef1b3a2ea42628ebf198636ac5aa8c272aca010c3728e21190632e43d29198898b30fc44981771b3a2fac15c8c45028e30343188fc70d822f5c5b98c310ea62ff424d847316aa48c43b495651d762ba20bbcbeb187e0ae462288930d822f5c3568b730bb217cc5fe8f9316aa05dc61881470ea6126c6068631098a2e3c702837f0ed2017c613956504221b947a244c5987e0ae4622863108e61d4c0218b3315de39044dc8d112d5632dc9658817059505de5b986c117ae17cc5aa80430bb23e4c5fe8beb187e0ae46228b33154a2bbc3b1906d171e585c066836f0a92131483f89c3137a10cc47f8957149614b403e80fb17520954b1383c3220605dc20b82111182427c32186c78f32217a262cbfd171e15246aa843320fd126e5d48bfd098a205440c849a898b2ff45d480fb08e609144d3923f139e205c4b184c48d835aec8288a728d77196c90f46b1ac5e311228fc06b0a3e57c234bc5f5198617d43b68f410d2e294c5c746978eda3d0460d82b910620d541e186972abe22bc22e8211245236f234bc3c306aa306c15c876d18721a24914885b1b7a292c10889bd12761bb438e871f18621fdc219916f27c51a26344862523191a261e1835525e51a0e17989388843465c21086128c3b3b4c5d446039f5647ca2ffc0f901ea31822f7c5e9276915de1c091bc898b2ff4aa78ba8894f131439f44a5937a4532015c02b2a5230fc423801f180e305441e8c3d0c5612945c484a70aee389c52589bd1e462f9469e88490845156ea9480131092156a253c83d108e007ca4344a5987e211c603801f182a30cc41e8c3d0c5654a40f184a517ee19cc2bc86b913ce35044c086130efe3de4b4b44a5805615dc6e3837f2a5230fc00f8c1503c620f461e8847180e18ac69e85dd17ca2f442b8884904ba292c52789bd13d6163c2c886bf094a129c05f8327042227cc5b64577987e30cc41e8c3d108e301c00f8c150c5654a42bb9696803b19cc00e457797460beca3883b31cf225dc6a089671cb221722adcba306be4f4a20ccd891a225b5c38641bbaa52301c60a8bf71746570c775402b987e20f4015413f81f206ea015c771005630cc09f875f282e1064a948c3d17a22db46108c07182a0dd40f180430dce387c7d2862b17ca292c52788f913d604d435c80f10ce2268c6568bf6897f0e0c2f693131be104fe20c87752a5210645e88b6d008630f461f855b1092098c00f8c15108e301c3158c2b00261d1c0f1837514022fdc211813f097e48dc07881350e0623da25fcb29045a4d3c2e988cb017e367448c813710e61c8447d85c50866379c6c6413f987e007c60a8847180e18aca948bd11856078c5008bf706ea010c1318c330fa2004c5938a9915c62e246ab9429027e2f9425f8fd3149607d42e996f3018619dc4cc968f2b61108e211837f171104fe61f801f182a211c603862b2a522f4461581e314022fdc1ba80131aae04fc5f2455b987e54a45d1835f003e211c009847c88331d1c3b3876d27ca30f4a0b8c21002630cc61f8b6d18563cc43e887cf108e007c603855b1746091460a862b2a522c9c571849d10ae078c5258a4f13f2272450289eb0e123bac6d8843317ee11a420c847b0bba13344c9854f11c219dc35d455b987e007c60a8c3d108e301c3158b6d0eda30cca948c21282e1d1c42b8b2503c60dd45258a51171227e447c88bd06fe4bfc1088327064602fc1d58a49081e09a41f19109025d15463af96948a7f1d7c38d451d817e1472272ccab09c914761d580408a1b0f24358922089d71d445138e22898730fc4238423aa52098c17a8c3f003e30545548be503c60f0c1838853164e2a640098353180e434467f862b1a7e292c5278a51001a457c1f38b6d2856174c4cc89eb117a084410d80bf0192292421185a704d209ac5e884331e4212bc7e98555241d12fe17a83c322be1b54315802b182904fe2e98853097e174c2e385c90a8e130c22e91f30ebe33a4b428873113235ac0089431027d130e2e985c70b422b2426186c10cd601ac28f8a8a8987174c3af876d2de512fe25f85a715924b8ca3444bf88ae045c96891a710a600ac44c847d90924f4a1dfc327045e346c192400381a6000caca431b8cfa19fc46d42f188ba1db42f484d509a214ec970425385b63bbc406420d954e))) (q (q (ReplayFast.packedGroup 6 0xc1c5b98bd7042e2d54021817717fa18746688c3f093e1da43d588af2abe2904219845f095e1d4c61887d726ca407230ec955187e12845b9821716aa0dbc457821119761a0a250cb73042e2d541b78bd700862ccc5528aef184e37ec10f962f188a30fc25089fd125625541f08271226208e430e8e9518621d8c8fc461d8f4a1e9c46783c3240e4b2445346039096401228ec2ef00d64d92250c94717ae05dc5fe80b5187e127c42590052b8a16c224fc46908e64ad4618426f87861b047e580f901f621a210bc0b504de2ea424f8123171e30fc15c8c452896085c37c922714960f0c2504217816a09bc5d4849f02462e3c5b9835702ee30fc15c944b188a0bcc2f68bd7184e1da41e1851d1872085c38e884f0422131c6de421797520bcc1ab8c1b17fa2ccc5528aef0f321f1c633817923d2292c5278c0d200a57144a8895d139218744f591b9042e4b1c37a90872bb5147624f80b504de048c195449f824a30fc0bb8bd7016a306c15c849f0ec641b46228fb70a3909be1378125187e05dc5eb80b518360ae46228fb7093e1d8cb4e851d971e0f0c4b68b8f02ee2f5c05a89bd2a024f8c219907f0a91127e15c8c4517d62ff45998aa515de30c40a38c0d0a6623644e3426f95ba02d42bb84bf187e0ae43b48c4504de0cae426944a8593039c1df417795ba02d40bb85e105922fac195939b273e3b3c8378ac924990cae3588add02ee0b245f5832b016a512c24f885317522b740bb82c917d60cac5c785e1016a14743af8ce911324e94427932f098e3ac408596350d4e02fc0e1814c8a3b0f0c4298ba9184e489c52584a19d2625d224fcadd02ee0b245f5832b171e2dcc5d485e117ae30c43a9849f184e087c37284a0893f02d456e817705922fac1958b73186209145c783570b5a127c3128fef23423d5c09dc13b23e5127e17996351c4e02fc5258f1712ba180a164c17717ae02d45b98b33154a2bbc2c2962f188a3edc16486f901de2ea424f884f1f8e14746188551171e3afcb3495e68aa30d74b1a8e2707860bcc6de80cf1496084c10d89bd12a224ec1ca86ef06291476b17858516e605dc05a80ef17520d741648fb7188a1d7c2a895e7194e2e3c10883c305e636f224fcb7302ee02d42c280ef17520d74b1782c91f6e31141318d51149625743ca875f0aa2579c65393a3171d0b265b98dfb184e161405a962f1f6e31145eb8177059230c40a386e5181a3f1c7ae8f61171e26f41c18a4b10b60eac4dd42c996e637ec2c280b52c5e3edcab2922b184e31145eb817716662a94577939b1752212c6068fc71ec230fc4df89bd1d4e32345258b8f2586486c1ab8a7682ef05dc5f580b518362f5c5aa85ad16e62ccc5528aef187e0ae46228fb705920cb424f8c271bf655942628104893f02d415c8fb716e60dd460d81e317d62f5c0218769098a23dc360813701e203345c7969d06fe3d2491b42c982ee02d45b98c3f05723edc6228b5506ea306c0f18beb17ae010c5998aa515de2ea4889906d1862051c6068fc71d464384062884d18721bb41648435087e127c6a08a27118e0bf41e28de0893f279c5018f21093e4792164c6ed0ea6010c2c795751372270c68882fd196e23fc4f391e52b2e0764b47410586ea078c02188f7124a25dc4cb89e722061b0409b81d9095e428435c80a5020a14c42aa88ef11e62334468910705924c32262c2b9188a2fac6888d411e4635445c78077109e3034463851d04cd05de5b98bd716aa010c05a8c1b16662a9457785d302ee13142e4934301e2046433881e306ea1b0447b88fb11f235046cb8de713d230fc15c8c450d76421435c8c310c4a131c320875323423d5c21980bf1e96506c3b48dc7171e0f0c18b931111811aee15c8c4503e65a743b1901d2c6d13165b98bd716aa010c05a8c1b08d2131421986bb186247cc3a980f1095e267c47f86c183c60dd409a46bb82ee174c5aa80b51836124461f82b92d3a1d8c5c796b303c6171c3388c4518365a141a882572886131c76b44c5898a30fc2e985a7017e4684312817716e62f5c5aa8043016a306c15c969d188a55ec5c781e3026e4d6c71344c58ba6169c05f91a10c4a05dc5b98bd716aa010c05a8c1b1862327495596f30ea613146138775057231140f18375026e23dc6a081bd1aa230e4341c84d00ed13168358c9c82ef174c0bb84c5159230fc3b495ea898b1aec26286832dfa3d5a35dc1770ba630fc69b811507091a0e0bb845f08ae2dcc5aa8ba906c6174c05a920d187e0ae48628c45106e0e1408a89f11862596465744c582ee30fc2e985c92686073493f85a708be3d5caa98b7316aa2ea41b180b5057243140f98c45106e30c41c28ea313e247dc7798cae82ef174c0bb84c5268617240e6927f24e513160bb8b731bf6309c5aa8ba906c6174c5eb8043016a306c2348683098a46842d38665017e311461f81e301fa04dc5c788fb034e53f2262c46918362f5c5aa84330a3612bc7ab899f017e1312341c46918362f5c5aa862523423d5c21980bf095e267c262c8ff117105de01681770c4a471c8d0402d8ba64d0c2e481cd005905de61f846916e637ec0bb83850ba6436c69e91c92de505de15c8c45184e2dcc5aa8ba906c602d40d38c3115d23a8c5018d4114d502d65b986c117ae30fc15c8893188a05dc98085e518621d4c2628d9d1752) (ReplayFast.packedGroup 6 0x23142da920914ce002216ccd411a22214c60682d90bca17642f98beb0c6256f236ac4c31a820ee442986d5181a0b6446385e517d51b5600f84c30d12365c6a083b905ea1b543b48887106640b41a98cf11976084445786ef15a62ffc5b28c13168e4c4472d82d50f32217c31a91e08ddf365c65d8211115e0ee417a831119e2130c3448d4110a646747138b63159e2d146028ec301e63eec28493110ba644ac81c813c8dab30548ce8c068987365c6a084c3106e0d4c07988bf1975130e6a083b90ed201dc42d90710ed20e3c26188348d930c1cadd46bb8ec6004a358cf0d0e351a266a0868916562ccc50a801f233a2c5a344cd9700aa0144038807300a601bc344958b2a4a2bda344c6b11a8203cc3cc86891616365c65d8c8f042210cc22e871d0e8e208451d8de723c51ac61b88af68d13350434486988d2f1bfc8eb46898c622852283c75b095d1416283850510bd1a0e14088dc8c3b0e9c96b907a8b2b189497d453f908e01da298c3b300b5140e6e98bfc89a31d445b9448180ee2dcc1b88c4281f317449dd91b10b4e2b24798808300da120407c44c7931a1122262c20d115912ae43790d701d23522250c6772b31127e23d852b0a62184a24dc6eb08430c0449c432b9162233c48288a708363efa16cc4c705b10c1699d8e390695060e0c18187026d085e15a819d00d907ce0ee83c71075068642696be82ef2d3c5d18dbb17ed05c64de81a082971db469a40b59f0a4e0203bcc3f00ee05dc3b6814b171e02d42f4845d14ae27c48db87c709aa3d6c2b096e8816b02d403b817702962e3c08a82b918363edc0a38171128a0dfc5aa8fd103c640142628e9c82e305dc0a58b8f00ee294c05a807702ee052c5c78115028e3f1c60682b91f6e2fac3b6849d18362d540b88f5f03e6163c2198e0d100a1c6a0f9cbeb03c631145998aa51a2226f44f38a4b0d721afc38a885b253619d41e285032231052e15c8c45060e05dc03b849d016a0f0c0f98fb71c4e292c2ca8b55128a571c17986971f263f1c0a5814683e70ae462281f317520bcc34441f394ae117467385e90eda4d1426a88052ced05de05a8b73184e05dc5c781f318621d3461f82b90656311461390e5164907ce5b98c2702ee2e3c10f8077093a02d460d8aa50e4a0da461f82b9188a0f0c0f98beb1f6e03f46de8e2728962ea440c82f905ee292c522884f2b9e27244b58c0d27362ff4802842083e705dc5c78c3f057231141e18b7306d201dc613821f0bd207cc61c90e52c6e1b9c38741f3816a0cac0bbc07702ee07ccb1083dd0572069c62241f382ee07ccb4e8c3e83e701dc0bb9621016a05c461f81a7211d05de6138c310dca01dc05a8b7302ee2ea4122835d03e6085c1828ea30d610c1618280b500ee309c61886e502ee2ea45b9824506ba07cc10b8f310e9a210c426849b109e131a24dcc450bba309c3728c3f020e48ac3b78aed0866280c62b84d0860b02d403b8c2718621b940bb8ba916e609141ae81f3042e2d543a68c1b16662a945778beb028e3f1c8e587a904c6210c622901b14964a9c4ba42178bba0e0c75f82171bda0c144218fc70f52098a0f9c077016a07ccb1783830bea37b210bc383028e28a40738d65248907ce0bb80b502e258bc42786c882e32d545fe8ba918364014ae281712de22c720bbcc2718621b9403b80b518360dfc0bb962f188a594c6f68beb1f26051c8e585f5116a40145aa89e71d6905de1bf8077016a1774b178dec81f3145c266407780ee2e3c10b8b55016a306c5eb817717fa078cb178c4501f207cc61889ed181a051c4f88c3f0ed209be3e392ac83e7045461f40f9ac5e311403b8b8f01f2069c61f40f9816a05dc03b8b8f2c5e2dcc6fd8c45042e2d5460d81e317ae2ff461889ed09363034425951c80ef2dcc5eb821716aa010c05a8c1b02ee0dbc03b8beb1f2603340f190e1239621047db4077842e2d545eb80b502ee2ff424f8c3f0572311403b810703e501de61f82b9042e2d545eb80b502ee2ff407c80770f3207ce6228b7306de0c1c0218c1b16662bbc0f183c318ce292c5278a5111f227ac45e913b27262924160804f04dd03e624f8c3f0572311461c8b73042e2d541b78bd7008602d460d817717fa2ccc5528aef124a24ac6a78d411b0227ac4bd81e30786319c3608fbb22764e4c52487a10f4603e41608c7680ef127c61f87690572311461c8b73042e2d541b7830717ae010c05a8c1b02ee2ff45998aa515de01dc5288a0b133e1284618853f0a92427c21984570472082410884ab046209b414a82af1f1607cc7dd81a518ce0b9c6b044a1987e1da461c804317fa1d4c2398ecd096212bc3e6854f086620347ad82e52d3d01de61f82b9188a2dcc10b8b5506de0c1c5eb8043016a306c0bb8bfd16662bbc47f8957117a078c1e180772726292416084a118621d4c027915b04dd12861b781e327260f0c52482c1060e010c29f84a1086609ac2558cbb04dd01de4ca8cb7132e255c24f8c3f0ed20ae46228b73042e2d541b7830702ee02d430e853f0a92427c22b8209042229041188cbb055e01dc7c581f31e5e213c7e783f7200a5714263954a8c3b22f447f8c3f0572311461c830716e62f5c10b8b55008602d460d817717fa2ccc5778c310ea63b349e3804f0f9e09ba24fc49f0d6112863af85490e3a08e498a449f8942)) (q (ReplayFast.packedGroup 6 0xdc482b8a3b1a9e09b411c8daf16650cc6029807300aa01c4028806f046a57741988afb0f522cac3fb8b2f0d1212cc58d468986e2087c3ab83ef1b5a4352259c7a916560cc457d83710fee2cbc593875d213e1c7c3cc84b30eb62c1c22e8b0b104628d46a0868916061f2c42b44b38f522cac1988afb06e2335421987990f522cac1988afb06e21fdc5978de709662c1c22e8b0b104228d43448b0325f61f2e31887ca8967024c04c84b28fef0cc457d87a916562c9c1b8805300e60154038805100de3424ac5821f0eae43546a78a3b24051ea63d4879b8f362cba3fac88100ed1ea611a833115f6014c039805500e2014403795dd0f521f223e5c84f16251f261e18369259a56723d4c07300e201bc02a80510f325ab43af871c8f370ae4593433186622cac59382b9034e2cba198c05300aa01bc038807300a21e6cac58757046a0cc459787c92bba22843d48a35147a0eac6888d81064602fc049809506a604dc57980e71616099c50a479b8f9202fc04980950f3647141a98823147a2c9c6c08a8f026e038c579433186ee1f2405f805300e60154038805100de08d4aee8097012602543e5958b0eae1b9c4508a3b147a28fc6a78d81117a09cc09b8af301ce2c2c3fa832306fa2bfca6b8331199e28523fac3ab2b391f2e05f8093012a208c51d8a3d1bce360409b8af301c63524390871d08661d1c3b091e28f930ddc4118a3f117a4904ace47a99fee207a11bc43323c508d63d4883f165e08d45958377046e2c6c59387ab2312427c21982110f8a1d6c58392811ca22c3c58587c91dbd1f163e58820846f2c9c04b823516560ddc04987570f521f144504235907e2cbc11a81a7164d08d65938235046e428c58d47ef90922cca3a0c371240508de57d883f165e08dc11c8741124a1a244268b028e83087c04b809306d209b211bc7a923f108d63d48a410fde08d411b820900d60adc59387d726ca1d02287c7ab0a1e46223f7ca410f521fbc8c48b268fdf1ea438c8b270a1f1f5c42587970a1e476c80e47cb99ee43523e2ca3b1a9e47ec13947a98f521f141bb8b2a8f9318c44258b128f531ea459587c58ec62c9a3d4c747012e024c7768a3b1a9e379c1398239164e1d1c04980990fae1d943a2916d160d1e6e3ae8b268c8f03cc1b88e228b1343e435c4481890218dc31a88d28903216c42b83c70f4a234a212c06d244a35da1dbc7c70f76523a18ad4331d0d03ce00483070156310c02786ad1b2e0ee417a8481062210945b982132136549457780250d123504079885b0a1206244588f7b13b60edc2c486470de60c523c3c65f151d1dc621985aa8b1310940128d4101e60ee442d850905461a2472780ab05ea0c1c1db8983009e425c2c444259b2e0ee47a38307084a02ac0048c428dab045c05e45898d5a455a283cc07118e2f92055c0ab001230ec055937f0156141c1b88b6c8a0f365c65d80ab108e301c54c8ae3076f1a246a083b901e6216c31b96a30a121a244b383b905ea1b542838982815700241db85891a820ee442d884700120edc8f680f3108a041c61a86250f32000c6cb82f519760c4410880bf213e3c14055458986d22dba1dbc5891a820ee442d80f30a12000c445868912ce365c17a836d1caa260c6788311076e14347b181fd119e3dec3be8a270de61e14083839f074a0f8c1f280a7114e2b6c55d87df0eba37aa36ac6f50f461b522c4cd410772216c079850900061ab442380090d12259c6cb82f50ee247b41b68e5519e20c441db82a30b12455c4678ac70a0d1dc66a083b910b61894001888b0b0a1dc434785cf1a621b740df90cd1e091dc600186ad108e00243b88d410772216c07985090d12259c6cb82f506da395467883b70546455c46785791596141a3b8cc090af22fe2387c6e517e11bfe2e784668d2f176c72545f3820e217a055c0ab1811160e5738a9d18c10b663478dff04470fec1fe8f2526da0d1c9ce40d3908a304a055cbf90d2e30b2001c2d9108e00243448d971a820ee442982f501e6216c3cc85090c4a54c456a8fff00062a145ff8fbb0be65a8c3d18c0711ce246c72786f119760c44108909f1806289c05f858522aa02ac219845d0b4a034c5e381251c8e17f451d85ad1bce160c0038f4b04451bc618384248be7211c2f28003908e00246a083b910b63ffc16c8ad510a654c41838003084b0dc480340038772350467f8a8915a6216c31b858501e614243cc868912ce365c17a8cbb0622084415188d3119e24cc4738507130617cc0fe8c8f0e3a10cc22e87471792208451d8de70daa000c1628043084a411a36ac96721161e1436a45078c1640ec0fc944e884b109428346d5a08e0e9216cc6f905b11a661dc83588d2f15e4513400980ee002416ccd4105b203ca2f9c2a326f21a5a261c53f1a820ee42618c0d118e2faa261c53f001235041dc8853003e54c41acc85f05b3211408340098a7e350434c8009150a1b545cc8acf0772130c16c801f17fe1a246cb885305ea54c4320863f0ba617b409e8b4506b2481c5b1912b207217964228c048bb35844b4240098772130c16c801f0daa214c7d795310c56174c2f485ed15a62a245cd8bef168e2f240048c111d4a2d92004c57905ea260c6cb8359197607f410883b9240e03ec26185e90ba61be434489670e4a1d7c38f845720c208e498c8961128e) (ReplayFast.packedGroup 6 0x13a44e58de7095e1d64559403f807e2abc0be814b15b610440aa403f807e01342598ab6809b00fc1a9814b009a2b6a01fc17d15962b1c0a58adb007e2b5c1fc856f006600d4066813311ea347489b403f82fa2b2c563856f006600d4221807d019a2adc5598ac7088605f4565814b15b600cc01c8759095e265c6888e2f007e2b8a0bec14b15b600cc01a803902fa2b5c20890c91586129c5578ab30eb217bc5638443095e267c47f86c115a6331c57145ef82962b6c20885d31b3e2b8a026c04d15c513f60668b2c894f052c56d841121922b0c0be8ad7006e00cc01a939b1d7e2aec55b82f315660d5c3ac821f1b0905f6577817d02962b6c3af8ae3110e1f7c69c84a689670dbc559417d829605f456d43f9956e05f608a8ae2829712cc1fc817d159620a427e84b302962b0c3a98ab2896705f4565882909fa12cc37686e515be2b5ca488ae30ed2349c16a8830896700dc01994cb141624b42f78ad7096620a455b94cb0bde2b5c5018d89141613f40be8acb0e4a2acc3fb8abb06fe367441c8d3b0bba08445638cb515851fde27e817d159620a475f8aaf12c600dc01a83630fed17be5058963125a05f4565882909fa1c9401b8033006a17bc55b8ab3105a09c4108883915761fde19e82fb0fee098a41ccebf06fe34ec02f482d89fa05f456588291d7e2abc1ba8ab28bdf282c4b18a091b0217bc563882d157628741ab8ab2905b20a427e817d159600cc01a90dd155e52f455945ef905213f40be8acb0bde34e2414cae70d122b9c57788231476281c559875129961bb44228ade80a700cc01a81e300a5201634e94ae8ffb1a349d544fd88221f2c27e47fb91062afc3fbc84915dd1fbe2e88d6c89fb104457384fd1476281c559875129961bb456f884515dd1f2e573868986ee2aca27ed14b08232bbc4438ae282fb1a245678579006a00e420887a90b76273c47f8aef003e2b4c0be803315661d4c5718ac32b6a12b63608aae882305f4573875115650fe656b874d156505f63448acf0af2104401b8033006a295401c83f915ce1f2c57587a90b76271c4e58d411302379c5038db10e5e1cc456b86ed0f9a2b7ca48871b08662b8c0be8ad3112620242a78565095a2b0a0bec0190c563e9442d86130c2a0a9427e817d1ef51ea633987a88f970fe457382b915c51f2641e8aea87f31a24567857907f1104620887c5959e1a264238aee882310445738ae30ede2b0c01c80370e8e1a2456b8db11412251c29987a995a61e6e00f80768d13104457385ef8ed22b8a274c5ad25b912ce9e68ab288231c9440e84e9159e15e43a383f99cfe44da198c7651c0508de8078b808373301c15c8c0883231c7c2158ca6825f06a44b841278c86406204bc0fb067a0cfc40c81b91ce9008600c8021006631da00cc01915ed02562af8010812708342d4845f00160ca2039c6251aa101c60798d2080df03c41ad4055946a5692029cd99026901463aa882480332ccc00c883d165d006600c8b2b00de01c4029807300a201540938af50ea2207c00c8b2b06ee04bc57d8a3f117a28f46c08a3b1a9e01bc038805300e6014402a812715ea00645958751012e024c04a82730472091457f841307c60d241a8837d01e259c2097cb3300de01c4029807300a201540938af500322cac3a8864710922c0a00cc0190f35027e2f690751d9e070cb19401980322c9a04cc571013d0066037807100a601cc0288055024e2bd404b8095046e2bec04c835306ea0d745798aff1f3e2c1c56e875324ba2c2c0a38b130032231c5258a51133222f420883e3208a539200cc35d15fe049c1d583b3160600641fc8b3281330264ace83b30fde2c0a00cc8cb0082485c6a9820904b64dcca3482d70752213c0c88018813308dc037807100a601cc0288055024e2bd44bc897d13d604bc3a38753160e261404c8f411665026658b8853012a026459985e90d7e211ca98412f9332249c47c8afb00de01c4029807300a201540938af5012e024c04a90d504e6084411c824515fe0dfc664832701e202fc0978af31f3e0e9ca90423780de01c4029807300a201540938af5060e0da41e1959d12f2249c11b958b0e9a467a11bc23716460f0c1b4959d12ee35044bc892710a601bc038805300e6014402a812715ea22bc10890d50ea62c1c1988e26846f0f0c1b4959d12ee35044bc8999124e214c037807100a601cc0288055024e2bd43e487992d5a389c1988b070ea6435410882371eb50cc63128985231a051ca98426d88ae131211ac44f0b41049e093823516560cc4108805300aa01bc038807300a2562c3ab83770f8908d611a805300aa01bc038807300a2049caee8b2705722cbcb5682b9165e069c3e48afa824f2c9c0938b2b0662084459982b9165e025c04980950132007c3ef9639142a2c5c78a83530c5608e413686be824f0ddc0938b070eb60cc410887c4824f049c59384b31fc909b6764826c824f2c9c24187610662049c59581150bde12cc39f907f04121c649ea966d046112ce3ef8b32824f12cc09387c708ba1224587848308d21d841988b33142a36bc2bc8209210203742d48377032a4af407880bc89672c2c2448b0f0ade0cc46e1848308d2084404b809309662bec117822d00da03741bb8823147628cc6a78d1d04da16dc11c80f10906413c9c087e289670cc410880970126)))) (q (q (q (ReplayFast.packedGroup 6 0x474257ad24f1d412bce0f183750d824da409b4aef84fe09ec2024aed8fbe221c00f8ce11dce41649bd4aeb910e50b2574c9a318292b9e5a28673168d2b8e82f81c1037e0d2a52fc6710c464012272c41b09f6139452f4adf9cae47ca56dc54725210a2e00883f522e62b6c06f819d05160ea256dc0b923ba3ae424a4ad781064dcc87841f983f2089252cc5d3005a21242e4806b281e046c93f8a5895ab3db41318ad3909201da568cadd097d2b3e04687e529712b2e420906295634e0c55887dc958f020c2d24ac3811a0224b1449a393462fda55fc3851a790c7e18f85a895770a0446b41bb971251c40dd49979ce2265a2b3d5f12ace4dc42b3472388be1c8a55ccb4b18062e7c315801c956f2f243a98c109567019cb4882af151d2ac647387f6955f039c1be85d5077d2a7e60c860117f654e4a1d83210fbe3e9a4e6c3fb13992a2e2e78ffa950f03a4aa6806c87b30f643904a779bca1f8c773801094e71dac89942b781ca068a119c2b7003608ca538c5eb0b5529ae0f183791ae6209a533cbfb0b9e306252fc4fb08951c8e3dc872294ab0a84529c18b1161290e7158a2294534cac97d4a23820e215a50ed4631a51285e0849236942b01f449c49fda78233324f9c7a30f421f224f8cc1717f2310c33988471811277630d8617119e18b43fb49dbaa1a171a4ecc1e103b605843e449d39466347451d8a07138b546c2db49c39cea54a24ddc88910c526ce6018e33178d05be0b78bee934f44b45f94905915624121e0c3c12c7d1c3e3878bf2933721a43e4499798420ae4612448190821f2219fc0fb06c60cfa00cc0190901160e00c8582865700647bd403380660064195431b8066006418d48d98066006446c45ff806600642ff4105803200cc082432f806600641974551806600642a84993806600645334405803200cc20241018066006408040b180660064058423b8066006411d4985803200cc965497d8032266a4bdc033003238c221dc019006610ea460c0190066230237bc01900661bda4bac033003237824b8c0330032494a4b7c019006625ba4b6c01913b124d601980191e4d24c600c80332d8101fe019801900fd24ae01980192bb5246e00c96a292330064b40490f80664152479c033206522a601988a88c93006432448e5803200cc4ee48e1806639aa46ec0190066530246dc01900664f2246bc0330032411a469c03324e123460198019205d233e019903a825300cc00c81288d4b006401986a4919b00cc4e2408f803200cc04748bf8066006463a48b980322c6245ac033212d22c600c9156915f00cc00c90fa915700cc45548ad8066399a453c01900663872451c033003241ca444c033114d21a60198c7290cf00cc00c8c5e90c700cc00c88da9083006401988d6905b00cc00c88e080f700cc00c807a9053006445847fb8032234a02cc01900b11fde00c88ce8f97006446647c98032393a3e2c01916211ea600c8c928d130ae45d145ef88e635622efc7531abd13a67318856859f590c1678b6689671e5c2889364895b313429844a7811a1f942af94a088231f9c6ff43f9901e20ac17741b3836630921b8d2251e8648e20a5c14b0b410d9691285e31fd1093e6058c2517d215c47098f4482fb4894782414ba7da118a08eccc9242e0ff408e413997460ae45d340ab97322e745cd8b591c3e2e4a03ed46b1779014e9a5806c809b177c2e2403f8eb6207a01cc68d27ad00d609c8fa4806700e4573803315760d84127803915ce00cc55d8361006a1fea019c03915ce1a240198acb15de211c567857900722b9c897913680672bbc01c8ae7007e2b4c0198aaf06f2014a019c14b15b600cc2ea90751fce04ba01fcaef02962b6c0198d3127320b6457140378fc64d5a019caef158e00e45738037006600d44238acf0ae22acc0558ab7009a05f455d8365007e2b0c3ad8e7d19ae28d451982111a223504634858f0b220cf42198443017e0bec56b8abf0e42290c19487991e7a2baa01fc03f1596052c03e8ada82fb2acc01f8acb00722b9c0a58adb06e20fe4561841115ae480c559803f15960fe45618a3d1b02052c56d817d15a600cc01a8c7909591046244916f0ec21fac3a193750a890fe65598371158e01344238acf0ae200e4573814b15b600dc019875b1cfa335c51a82111a222b8c2c78f6108664aa456b437180720ddc57340ab956600fc5658ac700722b9c0a58adb06e20fe450e883d276221245758abf230a02ac5698a3518ca39f456143f9956600e45738371007e2b2c0a58adb12c628fc73e807d158505f63478c6480fb39ec571404d908e2b3c31887c8807f16b4563803915ce4b744a38a3d10461f2c01cc04d15a600e468e817d07f22b2a01cc8f500722b0c0be8acb02962b6c01b8035007e2aec0268ad300fa2abcb108ab705e60d5419e8961128e0fe601a92ed0f8901f6019803503c60d7c09a403f80722b0c01f88f502962b6c01c8ac3006600d4569807d156e588455786c1156501f603e8ac711ea00e4561814b15b600d47008a87155d01f647a814b15b600e45618767006600d42bb8ab3155e01343608ad2809b00e4561803f930a2b8a01cc03f02fa2b2c0a58adb006600d401c8ae326022b4c5778847110e58e45678e5306a615e43d48aaf0b66273c47f9022807f05f4565803300722b1c01f8ad70886) (ReplayFast.packedGroup 6 0x93c7028b8d05ea181c61794b724ad181e443801f0fbe33847738a7b0c0712344c3424f987a221c419835310622dc44248263108a30dc00f8bd5010a2fec42381050af254e45508ba705f6093c6ad85ed171a54c45f483ad07ca4ebc4538c2f0fbe3772127c085003e211c39a41b380861b02042cc3d010a1f9c0d487e500221f342e18887003e212443d8263049e1d1c3b481b321ba04646568d5322d1093e1318c3d0b8630bc04287d9186e1bb44438bd5108e041400f824e810b30f42e18c2f110e2f544238105003e21144248c3704c61bb4042824f9a724f8441888332a622fa42f08b53286a2dc41a9804321c203345c6837f15462e9a042cc3d0b8630bc4228c370dda2124443801f108e1d1c3b4860310fa0214a8a90dd0c0e54c48b4824f042220e2303cd3b068632b2301cc3d16e21da43a385c3185e211461b86ed1092098c4438bd5003e21fc0d48607174e54143014607984a2dc486e80b7171a45a49698a631a764aac4a98433274d02de86e837f1aa634ec8ba80b68c071a7c3388c3d0ed230945b885c3185e211461b86ed1092098c4438bd5003e30644238ba728b60f941ae952b12c22b144f58b8d1d7e2d4c52c80432a623d947714085987a1da46128b710b8630bc4228c370dda2124131888717aa21f44e68ba728b654ac5628469171a17142e680851d7e20bc08d95532ad1170e443801f0ec61f7c6f281508b7b221c3ef8d9f10fe16f467045ab908a505a269c7b92219132626485aa84d70ecc7f842378a7e40140828009110e2c0c5fb4207818e033c4cd40098012200442286028013268c103867116160024703853f200a08dc42482632a2a20cc135887f09a62c3c0d3873f070a0b7485f8a7a89a7098c1d9810506ba214c51c8f6d05ca256cae08d41268256d4463931a84d7381c17d83b3020a4014585835d0fbe2c3c3768f6d12b6259c1d0860f154508de1f28ff08013081c7028237162e081c702900510923c0413181050b8620c4826957b065a2c2c4d1881d00120bd44fd88f709a62fbc33f867d04d63d1c6de894d12a2181c31b896514960e8498783e70e4721044f9426b906217a45e48b0b209a2d1c0218bef140625dc08290051c0a55ec4198211043e40dc3918ab707c627341a0840d0fca0b9c135904f130a2c3a55bcbc917de2c2c338887f15da1f345878ab71d99134e2f484030cee19d45899139178a0f9c02184d28b87081c7028b17200a04147378849257e292c4de8951205a170c201900f298e2f6258bc8472d8d2c4e2018d3f16852c4698791cd1496183c49d4b0f9822100c5f94b0b96ca100c5b049a3982a100c5fb480198262fd4201c67300ee211c0824207840e268c20190050ce21d8cb414403840e214c42381050ce618ac33b86751092098c40087630ede1da44228bf3178a2d8456e8bf114465a942018465149629445ec88f912ba22f425f8f6d16862b9e021863909a7134c57948019346081e10388492709081e3388207200a4234400420784c6081c6088ae718221bb40694ae7982a211c08283b317de1d1c422876f0ed2304c5e48b65206e3a4c239952b190a3504631832f0a5e2b9a581c67318292ad6acb88b89287310c5eb8c3116aa2dcc5d4824526b115763fd894289a723c44314487890e157426945a387860c5c91080bf0e1a10cc2d146ef858e1bba0dcc3c5053e3f0a0bfc83d181904166038b63020a2dfc1b4810516fe0ae460581b900ee2d8c0bf8c01108a3f3c6028ab51a1a31b2082cb03180605fc60082b9181601dc44381b9003e2ffc5b18a8516161dbc5e38ad304c62c3c5cc8d9d06fe2c445a28b1317da174c5ed9531088635446a081049627078c1ba83b3162618fc3208b1712f227a420784150c7244ec1f48b1985d2120258bc4730086078c1ba86e511f226645028da70d82456c1c882cb042a17fa589c3b31aa23b5441d8a4b0ce20f8c5028cb110fd2c46569826316161dbc56e8bc700ee007c15c8c0b02fe300444384bf1d7e2f6ca988bed088652ca587cad304c62c2c3b78bc702fe30045818c030dca0ae46058077110e007c5ff8b63160e54ac5a284731d7e2fb2585cb0318060ae46058077110e007c5ff8b631ab638145a28b991f9e2c1ea798e7896070ae481f41b996c605fc600881d0e9a301c0dc8c0318162c0c0d38b7e960705fc603807716c630043ac8bc72b6a2d149a0801f103a06e4a988bdb1606302a27ec36f09f92b7e8d08adf1ead2c0e066836b078642dc4de89510b222064188417f82fe01dc4438c0695ff251456e809f01dd23363e588cc82ff05fc03b46ef909a30120bfc01f17fe301c15c8769181620cc1a98aff168a078c7e783b302fe2fb469c8bdb2a62216c41d8a4b07ca26f45cc8f2315d62dfa0bfcc070572302c7e783b3003e2ffc57f8b4503c61da441983531e822114602881d150a05fc5cc8aeb16c62dfc17a8aa90dde2f6c47b897713ce3d3c6fa8a49216618e489d80c905d221043e489f30c7e15544eb4aff803e301c15c8c0b0ed23d0437c8a852182356c81685ed0bc22d8c5e38b7f17322f6c368953102aa15446014afb90d227ca510c82d14411a8e04680890d45248643189210495271640c8cb71a3a271257cd6db0e3922563ae850e812302442d441af835e1012101d21f03de080c44a4af7a1fe3ccc67687650fc2)) (q (ReplayFast.packedGroup 6 0x57a04cc0d30c76161411b8a4f13d61ad42a7805f00ee02dc44387631e8231ec2fb405f80ee034c31d805f046e02644438427013201dc44380d30c76029e424825c813301dc02f83590b0a02642fb849d046e211c08280d30c760e5c1bf84a50df22114053815f90924afa053c5710c7616145258a45137a27244b58d470b22163c73b88c90c26185405384fb08361124376817b11e6262449d890105ee0c0459c8b7d24da057a252c37f06a601dc02f83590b0a08dc42381050ae2034c31d885302e2212413190251e6a35448b390792b4225121cbc07700be0d642c280990bee034c31d88330e8e1db43b784a502e10d6603b826b013217d41cb8a7900be2f145e68125046e01dc42381050ae2034c31d858510a6254c4248bcb04c61b944ac89c7232e11dc1ac8a4b148a150c49d896b093644fc17a917f1152536a1cbc0990bea017c11b807701a618ec2c2839710c2254ca8b89c712b335041ac439780be08dc03b8847020a15c4069863b0df23d844dc89bd12d6292c30a884904c60d641cb8f671271254e1c08013110e42ea04cc09910c309ac03b483993ce02da04cc09900ee017c11b8847020a034c31d88c7084f293c4f580b68437465c6ae8d131d9502de75a952881631c3c8cb8d5d1d96449c2138d12813301dc424805f00ee221c6ce8f0104c608dc423810501a63d04825957b0ede02c202fc32d00ee211c08280d30b5a256404c805f110e3d04424876f1b3a084c131405f80ee02644ac821b01a618ec2c2817106fe371c02f8747016d05c603b884701a618ec0b88952894b017c05bc21104d621144304099813201dc44385dd0436211c08280d30c76214c42281070949026603b884904c617744ac85ad065a211c08280d3013216fc43e8d530425026603b884904c617744ac821b0b5a0cb4423810501a602641fd80b70425026610d85dd00ee373c422810727ca212413189590b5a0cb4423810501a618ec42989610a42084c1bf88390422288c04c8a4b14a227e447c88bd0e1612845a48bcb15ce2d9a109d57b042525864e680112576046412d85cd00361252252c4a51d65256603b90dd0bf3221c009421b95fe086c2fc8b4f111f0dd45b645f9911e034c10d8077108e04142c2837f01da17e490b826307c634fc5a749539c4e2e22447c21b00ee211c08285851712223c5a7421b8b5a0cb403b8847020a034c4438aeb0ed23d7c41990dd06a6212413182138b0a3c3c7058f010ae218ec95f8a4b149e29444de88f913d622f40588d470b1e0e542508675086a2b9c59c800d221e569c46040b18c7602c48808ed481630bd42b8863b0b0a48141e18e3d2c0e292c5228dbd166e2cfc06389bd12d6086c10983950162163a4a2ca4b149e26f44f58f611d6a2de48908b3882e305c45254905814e05ec0af48ff819a2362363ce2716e9198e6a0833f909a288a069cc1501a61dbc19f85dd1e8201da19fcc1b110e161436381471cde041411b8bef01a61dbcada8833168e0d4c19f837f10922e04a7496aa867f2d1c5f78585028e04143318a89173603ec7f095cb138e273c5b292f11a2226044b1833f2ce638bc3098615067a0fb406280cb08360bf4482815e8d8f034c60d88871b3e338425e8c7a8987271c8cb40d38d8e2e040698b47098601da469c5852c0e0412261c36b108e04140aacb0d1fe1034e3638c151702161403b88870986034c3b48155205a30444698b651736273c4b18ad481a716143638b81182a01dc26188471cde221c1e18bc9181e25146088763205a303c5c08b6517360bcc92a86e701a5130e2e180ef1092098c3bc84c312b5055660a88ff00ee221c2e1815491ff30542c280770b8617dcb0f46c791fe1b1c08a8c148d8f23fc2c281471cde30543b4807715d6221cb0f884904c61de41d9895b1a821b1c16a48ff8b0a23fc0a38c11020a39bc03b8bc9181e251460a85710e9616146318a89110e2d9475f8b471c92010c1ba8e21137e320c3d287a71bce01648cd494597de08dc74d48ff8b0a23fc60a88872c72170c6cf83830bed23fe2c2906d1829234e11b9674905f58ac00e4801867625640994735941a24e43c5878d0602138426d827b13351ade5f495311ec11a7e84895688c1f20b44da454791a61c32127c7cb05ce219a0d8c547069a073c040401d803a3112042c7c71ca100763078c2f003a2e9c5b88e5d0361007661e824f010a00744a28b53003e30644238105110e4d047af8aeb27c254c45f495391c7a2e3200ec845049e021400f8c19108e1a7c5a986b70bba17a4a9c8bfb2a622fa47c9801d174e38f45c68e0506fe221c84e46b7849e3d0461e469f810a56d461e460f9cba093c042801f1832211c82190c92a622fa4a9c8bfb0c1e2d4c00e8ba71c0a496c5c6460fa17e021200ec01f1832211c00e81048363211c082824f27c2021400f8c191542091441888330bba17a42fa83532a722feca988be916a63bac07d89c7139e2724688898112c627a4a1a8e4d0b1e477c309833f067a1adc05481b108360fac17e85231375093e87b8085803e3064423810517aa30f444380852a722fec2bc88451092098c5b8824f0e8e1da43b18c252cc230bca1d917b139e251c11c824511fe37e45d38b8d1b3a332407881b316a617b4ae4424f9092098c4228c37003e02145fd8847020a15e4a9c8c3d110e) (ReplayFast.packedGroup 6 0x2f6c0828c09019a0dcc40c85730aea3ed418984a5087e11f2252cd111b2e0414604837317b6033454285930b2e20642b985750c861914189847d91822d8a13ec27d10820af451f88bd0b5a14243d18631150a19144148911002a47b44ef928510aa364442995310c4a47f4340888b28464754224840f05821052224c1d32a1204948e9427d84fa18c43228a8513e509f653e827d17b50d6e2eb835a888b143c3eb8252884f1f2ca99439786f6429a1adc4890eca27dc9aa81170b9106061b082f3146a365c1888a3f117a28cc634818106b63f2c3fb80a5230d03f660e801517c2454c297838316d203f45c243598ed611742f185651e62135219dc44319350cde0f08ed484fb18dc4f94279970e03345a64171814a0cea0a8c06b0ff1034e008868d1dc902c6221805f8eb22bc200ac79b10a601dc423805f002a156a055c0d1115623a204cc8e710c5005603b8849013201dc44380ab1ebe08dcada8307002a017c0698263108a18ec0588a4b1aa102c656c895d2a8a269ca3d86ed2b5d02ae03b88870132161405880ab2c3e1da459040ab8162017c00a823700ee211c08280d31b9e054410993e5020e02ac7f881070ae218ec2cc82fb1e9a56b449c893d08e627d44dc894712922f2c5ae9453116e44fc8bf808e82a3005403b8dcf0162211c069863b183a2f3468a8845185102c603b884500ee2124131801500be211c082857101a618ec05893e5020e3b6405540b180ee2124131888701323afc00a805f108e04140698ad901622d2c9968d3e81631da404c80772c3e221c75f884904c616b400a805f108e04142b880d30c760b543cc817105f602c4108871f0866163caba89b90dda05420b8c05f15b2098c03b8847020a034c31d885316b22cec5c98afd261e078c69f8ed5149629441f4867511f222f457340b195b215c40b8822301622c1c59f4223a7d62cda0b8c2fb124a248c513815198d25512058c753048a09c46bc804311b2556a04cc01500be01dc42381050ae2034c31d8099016205445ba8b8502e2221cb0f876910923d7c41985e11da221145bc835316722e1c3768a272aea24942198b57048a010c3a993150e3d054613e80b10132017c03b80d30c760cdcb0f82790bc20544111433784fa017c03b8847020a15c4069863b0b0a004c19b8151a16e0bcc03b8847020a15c406989bd12761ec40a843378d8e36d4a9e427d8162026400a805f00ee034c5cf82f315522d2c2f0961f0025088e02f80b1013201dc0698da50bc2587c5d140b18162005402f80771ece088c13cc8491eb1088e03b8847020a15c4069863b1276292c424869904c502c604c801500be01dc42381050ae2034c31d8b8517062e2444388491ebe3b446df40998132004c111812500be005403b8847020a15c4069863b04f202c45c28a6d2b6a05545bc40b181a6005411b8077108e04142b8863b1c4e0f0c46994bb149629145278ed5137a27244b589eb03b64b9c30986151d963d94b31852b0162155cad089ad1202241213ccb9716fa1c3c97b42238132017c00a8077108e04142b880d30c761be41118b9717e62a045be80132b6a2f142a88b608447026411b822304f2017c00a8b9f05e62a44069812500ee211c082863b0b0a004c44395b50ed22f344198b6906a6581ca5d83c31d1e2364063846b1b7a279c84288c084f3088c0698099024a08dc03b8847020a18ec13c85ef0046055213cc0d30df2049402f8077108e04142b8863b002656d45c98a7905e6389c46c8a4b138e279c4de835884470264092801500ee211c08280d3170a29b40aa8b792b6a004a0aac53311b2271a04cc05f002a08dc03b8847020a15c4069863b013205545ba8b8514da2df47f080fb138e273c688898112c616442c78613018a106c27d82230df22d5c2038363048a23cc17e833c844701dc423810501a618ec11b85710132017c0aa8b7516fa3f844e389810c2634442c784fb0b22032c0628d8914da00545c2953b1706260c73982fd006627445ab41558132017c03b8847020a1b240aa4099968600545a5805f046e01dc069863b0132054637683368133211c082857116762d2c5328b39166e1b2404c824505e656b44c1881b127624e47a69575138e27544dc84732542184c88795a7108a13ec47988c1169a237c13e82790809026617995ad0dca39b410f8983126e206c49c957508f224944e38a03191a255c4dc844525425794ad386a4802b0e5c0d38099002a08dc03b80d30c762114111409980ee211403b875f072e045404c8015046e017c42381050ae2034c31d81510866163c688883882a3214c31d871f2c4608b442b8f29149e11a44f581511f410e5e04c8585002a08dc02f807710a60e14b1c8c8086b3086c49d4223884e288a109c84500ed0056429807700be026479880150b862b64423847c802b1d9c86485dd0912221c00a409980ee084c04c80770026221c3ef87630b7a21fcb0886a314f5084e3b385f51e82004a04cc0770bf202620a8cde30985026602f8077217e004c42487df0ec6511c0a8405f81320e0402f80772c72004a04cc58500ee017c04c815f0b5a0cb4423810501a6088c4248263232a084a111c7eb0fda00449ba939682bf59ec0d4815f139a1fac111415f86fe354c90b80ed2179029e24893ad0b99026602f807701a618ec04c80a7034e))) (q (q (ReplayFast.packedGroup 6 0x303441e8c0b0e2a3f7c28c8bb107660f9417d888322c20e8423e87c9015a0582039c565181a222c2eb8fdf2dfe01cc5d8441f981a107c5bf83091ee5107e6038539020a30244118c0d1ee628f46c08a351a822f6c29c8c0d107a107c6008c0b1116132c5e386ef0d5a2a141d98d51261e17e428483e307ca21fc5cc87d9059230145b18b450f463f34458441f820a30246058539181a222c2658bc70dde1ab454286f90eaa208451a8d41083e2ec41d98d51261e17e47cb83e329090c7e8fb845f063e1c82164c5e706fa0b2234cd489064917e651a8a3f0bf2350445e930910b117e651a8e371a8252c445844cb8996301a11ac2350bf1132e3b48c0317b61a6460084cb0d762d8a265c76b08ba462460286ed0aca178c26584690dde14e40828c09104228ec50387290f9a3034445870f0d920acc90a46998dde2f6c0708c0b0a720414604876918061d2434c805b0c4a1a8c86346998d5a04143778bdb01c2302c604876918061d24372878307661a623c1c105181214e44108a351a82362437c8a85180a288c97f8e93299a29523b4cc07181a1d9e2b2888b18f51bbe3778c0c8e3f08d456346ef980e222c38f8bed0dde19c40828c09107a21244228c0b176214e41d98b630ece2f6c36888231b423f0c51984690f32041c68e968d0d9226ca3b3c30916fe0ecc29c81051812301460386ef0d5a2a142c286bb1042016c51a8a3d0c4a35046c09497261e2d143cc85090f46041c36488b11f9a2f1a38fc68f18191b2e40586cb10191c3e2b2876b10211bbe60694230fce301a364c5650ed62022363c9d310491aee0828c090eb61d443ab8bc71806012460046098f4a1f2a0c1c823147a36040c1860888a7114c5634699909a2ec22c3c1050d32302223dd5d32be10ce699082fd06710c26606810518120db44118a3501e6402a113c10518122d147548a351a8234442c28211044e0c241e18c67178e35bc3cc876b1165089e28c85ad020a30245a28ea9146a350438a8a3b140e379c1bc822707663dd220fc8491819089e37c8d410d5a08440828c09150a216c7e187990546427c3e487cb0ff60cac6018991135e24743768227044a1d4400381fb03ee107c39789830f9e161c017847a8d47222c60646a1820a208c6044539820a14e46044519820a302428c8a4b1aea1a66411853986ee2d8a28cc6431aa21bbc5d843899862211c60142e18dea22b208fcbe91c8a2f9a048c291075101263b092110bd617a49e1945908ba1c7c6dc80910f8e1464024822d0416082408f83891b5e4c94a25884f05c258643508165075206640e840498a3202443b092110bd217ac22e90811b721f1c07485a900924fe228cc7611b7202443e3845d0d3214e428c87df2cd64204b469151002203a424193c08a731d846dc80910f561f1c3db845d2cca1a6428c908101d251f42d48851032a0a449df834107ee1f8c827429185b60a4228cc761242217ac2f4845d0e3e08b41c640918ec248442f585e908ba59946dc80911a922a9c2d480e9107a14641c686988a331d8490885e91b7202446a4845d2cca2a9c2d480e9189617ac38f8211049a210c76886a281231d8490885eb1e6214642f4845d0e3e36e4048822d0d761ecc3c980e90b5201240ca8325017a1cfc1a2838a8a334f0c22e87611b72133cb2f85390a311aee3b0845d0e3e08b4b328db925fa575c2d495fd2cbe020a048c761242217ac22e96650e3e36e468590810d764bf4aeb80908d771d846dc87930e7d1a8e05f8c430626326484442e19f1a1d8481382e10e86120c52b845d1b721e64908879310f617ac3f887b70d4651146a08c4518ce0932351d1a50106417234cc76115c21174b3287610e3e36e412a8d0b242217ac798905d01d2020c226806c8d130d1c6fe46118fae2032306c1cd25b517e62d085a508b2037c03643f380f60fca2fbcd1d1e2232dc03d8a1f0faa1d3c239872f127207fc4908e8719f201fa2dec98306061cd2272c6e720a506860ec8722827328d44c08d410c563e943c1804a81772ea43448ba7017618342fb40bb975217dc05d90e3172502ee3448ba7003e2e6c4238b990c561be42fb858501762e7c5ac81391676010c3a98ba30ed2221c69c8b972b9a381c2398533138e272c4c08de70c26456c8be84e50ea611cc29989c71a821bb478e877f1f4902ee5d182b9174e00545ca85bd0176069c9808845034116f608a8139070a58e45d4452f886e1c2209cc52f02722dd2297c5bd0bee450c09141398b7a278c5ac83070b7a1d1c09c8b9d0d122e9c5928ff31746221c44981a0827317dc2f68831228a04e42fb85ed1062278c2fc849d0bee17b441887750a5e21145d445f98bee17b435d88308bef2e5400a81388b7b16f45d145efa7be16922dec2b9174e00545ca85ed131d166622f84c48ab718443c74551953a2e2c1dc885f1496291449d89650afe16041d094c902b60a044c945439276229a287cd332a4d13ee3db8d090eba08bc33044c38eba427c3ef8cd287d74cf4b0e8010849309241f58338894b129431a863114fa1f2a252ca8517b6190c3e5447d947e22f45198c6907da5a9c20741ab881a06ac20a430997b603340828c091a2211f42c88593086a0c2440b8b0886132f6c3228d111c7e365c6a0810518120dcc542898303f60c2417c886912da216223ecd97150a) (ReplayFast.packedGroup 6 0x88ca948b39057252ec00e4223908e00c429989cb140e078c4f6801d0572577c41f8c3300563b320ecc67315a6098c5e88b79167e0ae41d681e326ce00720bac5d32de647cc07880b30f362b4c1318c1516da54a45e88b89036623dc079882e81df01dc059952903c62f4409d8b6d06fe03bcaef8175107a103c2f283e31a76485c6a9823901e206cc422887311f600ac619850b140e1bb4396417595a6098c1d9878281df30ac059c2b9003a005405980ef02ea2f82077c2b9003a03bc05981758ba6587c03b40ef802a16b43cd8ad304c62f745af8147178636443a98d511496293c52888f912ba26644f588bd1eda02ec0778b4106ea010c93e81d915cd02ce15c801d002a2b743cd8ad304c602cc5ee8b5f028e2f845e18bdf1b22354452588f912a225745318f6d16f602ec854837f02ea2d0407881b281670ae400e8add0f362b4c131881d0ba602cc37e822318222da45a5837509b60e2444393eb1b3a02ea111c2231a76221c03b4223816616b41bf80bb01fb007c03b40b3857200742d6879b15a63c040598b81170a3bd44238031003e221c67f80bb1a76292c1c092ab11f247cc07886a281671e6c569826301665adc69d40b3857200742d6881d044602ec1c280b30c4a136c00f8887108a03f2111cad304c60ae400e80f311ee373c3cd8381255610cc8f980f10446150c1ab8b69169606cc5e6454396ce2d240d98bca86af0ae400e8ad31e021e6c131947323d6526c4228b6a844730445b291eb181d04ee4479528803f21141ab801f0be502ce2e985a5234204ec56f401f96da174c5698263108e00c400f82fb065a161415c88872c3e3d0400e8d3b27ca041c3a3835316d62d945348b5d16ce0f941d993eb044618ac6a8883b162251cc8e681230a86292c0f0843701662d5c4a8890e8be72d841abc8450f06007c1968ad304c60d5c5f785f3168e048c3ecc779170203cc4ad45f38ba6007c5698263065a049456f86251eda0ecc60a895b2c3e35042f9435795a6098c1ab8b070ba62b4c131884700623db44ad935f2a52587c083435795a6098c196835716fa048c5838b4286af0914569826301e60d5c4ad8f6a8557082c15547b3907a136a3c9c0150f0720f400e476995722fca2a4caf90a921c3e56182588ddf394c6e24463a8f234ea016c5d30dde169c231842b00591c060d38be48ddf174c93946bb803a0ae44cb46a396ae2ce40d98b788d433e9442c83c31701179600e8587802a2f9229cc84909b5142e234850b26862fda28cc2631779136e03b8c42883f138426d899a86131b9c51e89eb146a283c50d87f702a61e7426d87d50f1505fe356804f060e28f46c08a3318d228d45b9860105f6220c845898301e215c42bc85812b8a3f1c45688ab19da23bc4748bd715ba05fc02181e314d60ec43ee417f81e22d5408180e70baa05340d2963282eb0d340ba923682e31f2c972412d8ba21692082c0a902e102b61be800b295a5092018c105181200c45ff8a85181a0c245bf86a3180205fc6058539015a04b46018587146a28ec51e8a3f1a82281c6c088bd1f9e35447a9930f2a6218fc3cc851901ce03a420f8b45255a03c40f1911b108a1d1c0dc83e307ce0fa460287c906a2210437682390f9e1caa28cc03102fe2ffc605810518120c245bf86a318023034056812d1806161c51a8d411f9e3544a9886250c7e3d4c51f88bd1476379c29c8a850b522d8c22e84570d762f1c28c8b4506fa4d3c50b451983c6446c31c804303720fa493e8480815b3f3c28c8b9902fe302c29c8105181200c45ff8a8507662d8c4118fc30d7602b428484ac8a3305fc6058539020a30240189531104628d46a08d511f9d12960f18da30d7e19c425140ad85f60f9451a8a33147e259c63488bd11060e7c1d0840f081a0a5c05689d8889341144e681110d3a57da014c8150e0200a2204c0f11105011e8698589008e102413a441f80622ffc05f80e7258a2d12184c3091f9d0eee17c888885af4a54a8642358bd608d213ec63f0f424bea113c7a307763f0a0b0c22d255103de1b080f71d16209a096c539107a04146048d210062302c096825710922ec46a0800316fe00c46058d51261e54c43cc88451f2e012460387df14c2427c3ae968d045e4164a5c412d90922ec460387df107a413c6058c010a720ecc3508a351a823a4c2f2407383ae03dc0984031820a302420f85850dde301c28c8539181a222c4248845176230141d9803117da5b242c38a35147628cc51f8fc31a82281c68e88bd0f461c546a884a5128201cc095840f07c60fa443f827d0fbe300c376875119c901ce6038519020a107c0188587146a350438a8585181a21245d88c091aa2222c4228c050a720ecc5f68fc30f461294486862514663474b6486ef0d5a112446290b5035a09f2018c519180e05845cc8c0d10922ec41d9888b0a72041460486ef2b462d147548a35147e350445e8d510c4a00c41f189cd081e157c0964031980e04140b08b990a32107c6048c0d1116568c5a28ea9146a35040398bc70d4630041138dff100a1f7c3f38b63180600c49ac8239272d0a3e3d587d7209e225416b884d051e427a351cc0d020a302428c8539104628d46a086f9109221145d885f9820e4c3a28cc17f1815132e2b285d71dc905860828c0906c2107c4118a3318d228d44b38d41150a)) (q (ReplayFast.packedGroup 6 0x3400f8009002605d45f2409f816e007cb15872501de2b4c00e800900821e6ca028847006218ac08e942b001a1e6c2bb809f09823b1a08ec00917a103be004800d003e1e6c57f8f3105e205d205bc00917c902ce004801f1711005646b815e801b01dc41e8009108e007c3cd94868013002403b963906a60ae400e8041108e00c43158015003e2b4c13180b316f603cc006895b12ee02dc05d8f6b1ff2097c5af40b7801201dcb1c82b9003a010442380310c560e0413b8da90b8502ce0048077110e1d8c9a08d3903b2002403b8887003e1bba004c79b0012007c56996be801302dc9a080b30ba617b400f800881670ae400e8041108e00c43158887016e4d0400f8ad31e02587c41a8353016603bc422810710be292c4ae86cd0af251ea077c01f0082413409e40b78572007400a801f0f362b4c131881d16f6051ca988d5105ea292c4a884db016e2d041b580ef2c3e2692077c2b9003a00543cd801f16f6051ca988ad304c635445258951103a136c05b82770bba02ca05bcad304c60ae400e80f3138e051c00a80b70bc217d4368900d28ed02de15c801d002a2b4c131961f2a322f7a00fc0410f362b4c13180b7003e0e0c08e82b91f3e00740778015028e54c45f08bc31aa200c452589c90a6602cc5ec411d8026007a077c01f0f362b42015c8470061007e01580b7008258ac00e80ef016601dc423811d0ed21e6c02080b7005658ac00e80ef016604745698263017601dc42380310c5609dc11b801f2bb2382438189c6823b084cb15801d01de01dc5758107016e00ac6e78041108e00c4315879b016609dc1bf8223023a082446583ab10be292c4fc8f55148a25ac4ac89e715a60c9c07483df052a07d411b82631f421ae463f86b50af25504a3984ff0c26185420d88d681df01dc05b8c2b2c5600740208847006218ac05b801500562f94091837f2a522f445b6813b03c6010c5008bf701de174c69e89790eea23e495b83be82471e6c56980bb003e16b4b18402b816e00ac3b6812306fe381452b81470fea0d5a091cad904d601dc15c88472682048a135d62b04e100ae05b804115a6098c0158b4b04d602ec1af8c2b057200749f5838884d700ac1bf80b70f3609ac00e801517c2594c9a08c2a84d702dc44f402b8a7e00c40158015105d00ae05b821327ca01043cd8ad30c0200ac1c285e91b3a371c3a3876f00ee220400e94170c5609ac42e8a4b13f230843858709042210cc465940f15990e161bf8d0f06ad00ae0158b5f16da4d0403b402b95a6098c015949928de4d04a38402b95b22b4c13180bb05f6084c05b8041190e256c4af8d41140e00ac6e4801c80574f9442982b900561aec75743578f360074a98801504ee450475b42778f36005456982631aa2293c4f580411682078c11b86b8834f212c018415f93ba18a430b40b7ac5602da08ac78d15de1e2a05bc0b7022a09dc5fb4115822a1e6c1ab8add070a0dfc85481a702be4ec42e98d3b0b8a21d4b4941a7834e1e6c1c2837f003a005444c8d3b17c90e1603b81a70026211c0d381f086af0d5caf381a70f360dfc7028d3d02be22621abd5e7034e09c603b884703e32b643cd8ad327a5048e00e80150f362b4c131946f26350456b10811504ee0f7208ad621003a005405b80410f362b4c1318bd916862a5c821827706a60dfc44c80bb108e4fac01840b7816e58ac00e80150e0102de29f8ad3016e07c476d40b7806216b405b811506fe5a747858a97155602fc0418417212208e4a948c211bae01040f1813b16da2a645e88043026e23ec47a8d4f1bce3474138827322b64bb410a82e70bfd045613b80bb006215e40208403024502de01885790082100c08a80b70176048e4e185ad15a6098c4e7896302ed02de08a875f0082100c40e8e050246354c07892ed1392136c4f4883d003a18ac05b412390ea01da020c79b182a1e6c15c801d002a2f74020812300ed09de15c81a7834e0072091d3410b8602ca020c79b057200740918041024a2b4c5f7823700ee211c01882770af20dfc9e842778f360ae400e801517ba01dc9a08123008204941c2800903b31d8c303412380ee1e6c09181d906ae34ea0ecc79b03b258e460a41d98f362fbc0918b650082049460881d914ae2f244d580bb00122bac60a41d98f362fbc608812315a6098c0ec804116ca0dd40928c0f0e9a1b944db8b81107a007411b8aa30176047411c8277106a0d5e4438c1484ef17a478d8bc884472aac56b923682471e6c091411d9992047434f41d98f3630543cd82b9003a00545ee8077108e00c444385791a762fba091cbdd002a2ab400e404184ee1e6c5a3801d002a2f740ec8c11008200545ee85ed15a6098c60a87631e82013a020d6210082048a0ecc79b168e007400a8bdd0e4a2b4c13181d90446256c3bc8041170256fc4439528808315dc2f6879b15a612fc073938915ba010496084c884471e6c5a3801517ba17b4569826301e62e041c184bf106e2b743b7952883b31e6c00a8bdd0bda2b4c131904d1ace1f62004c79b027a2fbc6088bc9170211cc60a8847006215e43cd8ad304c60ae4443801d001203ccb0a413d908e00c43cd8ad304c604f45878b851696078c61582b9003a18ac7e9413d83b22df45a181e317ee211c3cd8ad304c60ae4443801d027a00247e941d9908e00c433981d908e6) (q (ReplayFast.packedGroup 6 0x211403a8b83109220f40d541ad87d2056c1d183a1081a103c14b828110320c0c0ea81ad083e186a0d5cb8707ba2e143a48b8d20123c0478c8e9280eb2e141ee8a6d00561be45c48845170e21245bb88390d5a20f45c690091e02211c5bd808516f21d3c410805b146a28ec5198a3f0c6a18dc6a08de7140e31a468e88bd261e1e8c48d87cb131a25044d78075167204ac2ac8fbd06b2010c0d5802086b31bb495993c482571bb43e78cfc80eb250448686ad024a0d6409581e500ea06ae17581aa86b30f743a786ed00563db49e38b752b462df42bc84731abe1f3c2d8867f10cd02161ac87630109211e5c683dd16ee00ac31885310ea22d5a41cc83d07ba402415c8b8c8b7b28d42de8a32906f0f143e54835903e18c462e425b8036096a419c2452aa251fa09cc579146a04e43d0935e906315c492888c686bb3134260835d0a7d20be20e84c10a3217d42bc92328363044462a81b120dd207617a8fa2900b0e9c16e90448ff307b432986da827b205409e421b8ce6086a3fac67329751f4e2eb87d2866b190419a44458eba11123f8c81713891e6e12a879a8fc3205c732423b88e608ea3ecd5a315151aae2b88e348d131b44b7b413f83ae04fa1a1c3430d11079e1be81e68c031804355466b8c0219aa353c60110a119b630086a689eb180433640178c02005a279c60109e513c630084f089db1804276416b8c0213d2018c16b0061195632a80308cb31964018416782ce00c232bc65700611a2e34580308d0f1a1c01846858d0a00c2329c6530061194632880308c9f193c018464d8c9a00c2273c4e7006104f640b813c8437189c10d4033804600ca197c753065d1f4e4458d4c837706ec25544458f5611123cdc48f13f91e4e00d8af88f0715c464146f7804e1bda35bc987092d14b630086b686bf0d7c9f5413f8cfe04fa253c88b094d01a6034852c8adb4c2c2b6477baa6a12aa3bbc5d51d611dd63b28d9a8b3b10ac2ce4773a94a12aa354d3b1276510962f1842489ff13fc4c543978eb60e5a1bdc37b1be501ce1af80728c3b1d2435442078046081a18ac75b062917fe1be861c800300042ff451f8a2e147a21dc02708751dbe01288c08edb009c4b8469d903e12aa334d41509b5013634e804c890f1d94243435586aa19a23b4c7e127ed1d8e2f58dda8ebf1d8466044cf8ec2133a396c5e725391cae3ef904e8e07349428347018cca48020fcc29903f11a5e34886968d37127434d46fd9fd6136a377cf950a0d1b46a4684da8d9b44a425546c79fda136a35dc42b27a907060e0936e8d47401c29f46238c4600c2287c5cd0a76373424a40d7aa1a035a004c0090a1d154600485508d33002434c411f8012047a34fc0091895199e00496668c2f00244f84607801228522fec00928cd080e00482028bf700244a1407d801201f2043c009010d160e00485828beb00248c145f3801229fa2f6c0092d0d17a600496448bcb0024a6c45e18012549a2eec009216106160048184828b00240a245d3801250fa2e1c00918d5161e00494488aef00247624543801222721c5c00907150e36004838c8a7f00245b7450b8012305a283c009153913e6004889a8993002461a438780120e1a260c009174912fe004889689570024620446380122f4a211c0090bf910760048bf8883700242fd440380122f9a1eec00917150efe0048b508713002461643858012308a1c1c0090ef50e06004877286ff00243bb436b801231221abc84509b506eea5b81ba866b0f1c19b414788ee051c7c8432781062b1c99985a685e32dd46bd8b9a8573000c6904295982230bc31594de809b12140264277a656368ca678b530a622cf2138d32b27d109ae0048c41177e30948108b7084c700245de8b6f2356549a0f8c00916de2d441ba81f084bf365ca1080039a82211c0188f0119fe2ecc0018b80846f00244238c41177a3ffc0918a251aa1088e6ea8128842715e474f41f18012305c6208bbd1a7e2d420ecd30f1f4a2eca0ddcc1917f62f541908947147a5bb461241758eaa110c77e414785961f4a09ec6e90dd624aa09dc4730d8d048e004884700622fe42bc89f118823ffc309411d820e1a8201ad3e52cde4cac51a8a3b1a82281c3958c2f006a304207ec84701de208c51a8d410a0d03be0048c3a81af035c05e40bb91161b7a05bcc19286a0cd2059cdff100a1f9c008409f8b6a17da03bc58f0b22032c4b8404180122a745de8c3502ba056420f403b8012305c5a88b8b18820dac69f402d96ee2efc7228518803f0bec91a401d883a1e5a009c20d095500364e38e328013002400f801315a6098c006879b103a136c42381ba80270024009801f001a007456980bb00121e6c13183e527fd007600680bb003a00ec2d6872501f900760048c2b016600b42e9803b001a007c3cd8ce90ebe4e94997848f00ee00c4020801d157e364c2f78add0b3e2a9c333886b2ca23242020cad304c6003405d8355001201049f5952880ef00243cd884709f100b6059803b001a02ec004804115a6098c0099529005a078c05f8a2c8077007c00680090076118c0068077108e0024440801303e100ee03b85dd001a002400f803b003a2204a3c8834807700242c3400d80ee1e4c04f800918562f9403b800d00122b4c42393b1268632b441e84910232007401d84232679027e04f849d0e4a) (ReplayFast.packedGroup 6 0x4e5c61b8c250f3a1e7c550802b183250d47548a3d1b0227ac01f801101da189c3168be91052407c4748bd50fba010c5b840ed80424e5c41e8845020e17a46128c370f3a30641d3943516a63aa451e8d8113d600fc0088a3f117a212401a8379185e1d245df802b146e1afc2a780ed268e04c45f480f1203e0d4443a837f26f503b633b85210f3a1e7c2d6832d01da2f545738b7081db1484550849d203e05c40658be8807f0e9c5a9837900560af41fd835116e203c40d9813117aa02fc01f8ceb01bb1afc2c485270cee183a01fc6250c4e04b45f44035874e2d4c1bc8c2f184a1d2401586710d1e21f460c943506a21a7413b80f10b7e28f431286271b022fa489e8130804308e4422883d020e30dc612879d0f3e17a46178749154221243cc802b004219c434781a910e6306415e956d100a1a7413b8f3f006a0dfc5a98a3d0c5a1f3c24e89eb11c1008641e8239185e211461b8c25005600fc06e90451bfe2d4c60c94351d520de451e93cb1efa36044f587cf0fa211a42e285cd0ba203c45f4813502621284065802081bb27341a384850b9900fe11c883d185e309401f83fb10ea0ff41a38ffd0a1e0dfc404403f907a2f544228c37005641146ff8b53183250d475483791efa28f49e5846908e236044f587d10b9a128c25280f10d7a18b409a86770041005603a8845107a212400a93b1014e1aa48228871007e17a4a0b8107184a1b3479f88211bfe39ec5b88bd516a650d451d8a3d0086379c6c0813501e20d442e6823908d2075438384ae807f029c3cc916f007e37fc395875d01fa095cae9907d297100fe8b780a7208a4ec401f80dd22b20d449cb87450a864d2411685c100220a1c9b1832926c24c8ca7740dd814e41149d887990472095c00881190b9a1ce438e82110ec603ba01fc0a7276212443a285cd068a03b401c8542802b212441e88450f3201d401f83a301ba022c04685210fd6005499a80fd03ca1d1461e8bf7047207e4424802b103e28d451d8a331a82353c68e8c3315322db45e887a30f4207f45a785b5072e097431b824e83fb2a64092837d11b20d2c5f280f105924bb460a41e5811602343f593350f3203f45fb802b0af211a40fc8799103e28cc68e85b701e20d441a582390e720df40fe40fd8fd60794b4640158fd602340159417020e3094b3086cd1e7e46041128c3715422efc5fd879f0f3a20945ea8c190af228d451990530ce6005206ec075108a20f401f83a3109200ac06e9417020e3094b3086cd1e7e1f7c61b8bbf17f62dc43cf879d01fa2f54829882506060c0451a8a3b1302379c1ff801104ae4cec8bb835106fa43d21ffc02b0af22a84044965516a6010c1c888690f92089460c867322fd0896445950a81fb2fec3ef802b1fca11a44128a331a3a1d9c1908c1881bb1e6403a80fd0fda004411287612d7a114422d871d045a0372112c075007e03f43f680112caa21c443c87990c06211441e83a3109200ac0fc822506920d449fa80f1103e28d46a08c3d04ba189431583ff0dbe4ba42b4841b24c616a418e872087ff28cc68e8b6517920ffc2d84225acaa1e6411c873703fb1da438e41f996da1d6c5e840fd80ea1e6401f8603108a20f41d188490dc2313c8bb87450e7a004411c87470ec2595440f8a35147a36043bd834b06a644d461e89671a821be43cc80750056097431a863710aa1d8c10882a30e421fec7a8891d01fa08940fc905b010607f40fd80bd1306055c2bc83a5175d1dee008965504721e641a2803d270e1c843b4c2110ec72db45e89359169d1b8637080111dce095c99d876106a20df488e46e18f32180c1d1802b0dc250e4b1187210e8e1ce440f8349146a0c746a08c3d04ba189431885a917c91b863b096bd204e120c22d871d04aa037611780dc8c071f7cb46875d1dce1c6cae99439096a52e21d1c7990bd203bc3ef872b2d1a1d7477382550e36574c21581e5092600446e180dd80da03749e041e58a760e8a01fc83d108a27341fd887510f60ff401f85e901de4cd4301403f939a21f41fe887b10ea0fec1f18849107a211403a86e1266a180c424883d005607943568c3d18662a645fb8ae916da2f4409c803e8c075a343ae860283cb1be43cc802b0ed21dec41c81e517a21d8c5e441e587660ddc290875b103e38dc2988a3f25b2189445e81d3108e18d498681e50655211e54c8a5d151120e65dd876317651dee5b6876316c907961d98377104638dc96c8a35147e20a44b38981117a24440d6893503c91da661e8c190ec7157c1d146e18f3200aca0b8107184a1da461b8aa1177e2fec3cf879d17aa2dc479f9203146a34443378c19094e157c407956305620abc05f94030d561b7c370859b17d119be33986e70af25bb43aa8a3514664a5c00ac9811a3a126c181917f2372107c00a40a7939a1fac9d880a68b632d1c9768b4287ff28f46c081b318290e8e3ae95d3159d0b763378a3483ab1dec5a941ab904628d46a0928704b901d65c4801b83562e0403a87df05ba006c1ee8b570ece2de43ad81d50eba3b84b4642dd80ea06ac5c08b890ece06ac5c08b89111601d442487df07ba2de45ab875b03aa1d74395968d0d6e37fc24889cd05ba0ffc34b824c83ab21245bb884507ba4fa451a8d410bf2405a0d5c3dd0d5a40240d58a35107a2e34001c849000506ae41183dc80eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2626d884900110cde2b295f0866b1ac420142ad82ce188a14fc42f2315028e37693dc801306a4077853f0a32002420184c9014613041c486ed27ba15c4131c02b09b5028e01a80a308c609663b384da8147002401a80a30f323be43ae849d08c2054406ac88b09b5028e3cc829e8013130401a84c90a0e1e642c2800908c606a407787b309560964183826314c21d7484f8237255a574c116853f06ba020c0bc80a302fa1a649a8891b083a47dc1df88e701f6146403e804301aa0f94400426384b203bc0d4800908c6130401a838904c601f429f82ad045e08b49129497077e26ac20e85cf224a2b1a156c577079e0f4463e426389921ecc255800908c614e428c83b309820f941c4853f06ba17843a9824512b6325c4b38e5884b313243cc84c1035203bc3d984ab07ba051417984db0056212428c83e501e6256c12c8b350422427c2f0853e84b31464283894d12ca0e841cf81590f0a0a0448d88cf0c0d083e203853e83873d4431141a98f6617a2020c0690015002601a87990bc601042f4838501de0384448865d1d42210c2b285a10dc616940ce851908b2113c0e184250016085c0f782ad05620f7406d853f041e204c40787370011010601a808501dd00d601a80ee8077056c3914035899209641c486ed09b600ac020850b107a12ac3158035083a15e449c8a451aa20ffa01ac4db035200d402082590f3200ea124c61313ca1ae206bd3bb08ae17549dd92790a3619ac30f8195045a035a01dc02b0a1620f4255862b0076098a0f8c35f07fd03e61c58324807700ac1c2883d1092142c255862b0a32354452588f907660e2429f80f907ba0da46de821114e654dc2318155077e00ec1c692eb03650556763943d20e903e629f850b095618ac28c8d5114a222f4525899911f20cb42d68aaf01f20efc0f8846300860fa43a9927d15cd00d626d83f50a16136c01584030c4e15c4264825907121bb402081a90a0e214c3d08035083a185caba95ad066e0cd40aa84c7123500d63cc81a90082136c12c834507ba0e1422d83dd09921e843d1850b09b600ac20186270ae2096402081a9070a141c3cc8249109214646a88a4b149e26f44f583a309220efc0f18eb50b221afc33a803489230df48d285fe84931e8c28584030ae20e243768507127a260c418894912b60f1c12489f288e310ccaba42498982100c31385710a0e14fc1ae824529e209241f68841080a223222dc50b0056100c313876b08c60e8c131c84904c50e8e201853f0b5a00ac3138571065a212428c8d511496293c52889bd11f227ac45e858f094210cc65185ff077e2b9c79085271d690d16015840309920e2437683c3106109660d4838509b61e6412c80ef0eba427c39587df0e365a341d1853b06890e8e5598d0a84b306a41c284db0f320c1c00a80ef01fb1d7484f872b0fbe1c6c11682592d1a03f4b07880d068b12d483e429f8eba490c38d420ba13e1d74b28820b2c3201b40b283a884db0914aa7423788ae1c6a056c04901ce166413684c5041a024c8d680ad045a1c5c3879060835f0dd429f40418082136a0bdd2590b1d0106020884900f9010601582370a16010433b867507ea00ac40c850b0992214c315884903e2146418183011aa20f9c1cd8583148a13844b586188083116c1a28041046e06a41c284c9060e00541c4802b0f3214fc0bd80f98ba211748d88ca31592083407c806b0cd505ee01583bf1032142c283846302f618ac1fa417b8ea6010c1ba81e30d7227a44f389ef11f228144c088bd026e06cc9e386150c260a7c0bd81ae808300ac2858237077e078c40c84030c4e3ad44f389ef130222f48ef86130a7e0dd414f884900810d1611b850b077e185c41e83378056078c255862b1daa0ecc1ff423783520e1428584c90a0e0d1420183a309b600ac2388617107a12ac42487a30c56146411b830306020ecc19b841e88e32abc22dc3dd08a30bd41ff43a38a7201f216bd06f0b8e4a3416b434589b60d142c281a9070a142c1fa845107ba21241d144519032205cad083ff909214621fac83d09550e8e03e837d21d50d161a283798f6612aa1a2c617083a142c1a283478a7214621a2c81705ea56ba143c3f504ae0e341a442778502160a04dc5710c4e026c75a424f8c7a439a0fecabb073d079675a850a83b707840ed848083ab0f741b4853e835306a426d41bb9302259c8bf81592cb506a637c883d0bd1010628c8301008104b64c081d509c2184a076c1072022041c809810727ca00ac076812d035220f461b8849183206ec5f486270056041c60c867310922efc61b879f0f3a2a842bc881f121628d421e81d4837700ac7d4938901ce0ad410892b903764f642f5877083ab26044c191df0602235a076c10701da04b63a481a881db041c40f8a351b1233ec076883d16a503b680a881f147a27ac5198d1d1476281c51a802b25da0c8407a80ed0f3a1e7c09681a9907a30ba096c67303be1f242bc853308f211dc51388e10fa221a40ff8f2a81db20f461b4021804220f42d5403f8c6214c201ac0cb02e10086422883d0bd200540838c2f184a1d2401087cd0fce1f9443d8011272e046411c834b1e560d4c6824021802a1e6403a8021272e0e9c01a888b1bfe27341fd855f01a620242eb837e806b01d400a883d108a041c42485e9004200d41d38b5306f2) (ReplayFast.packedGroup 6 0x20f41b4c37716e50d2622c8a70868f19dc433418186da28fc45e83c10301022e0458ada85cf100c710846285bf113cb2f42d18a2213ca15ed1b30b890a2e31889290d55096e3188a2a84a3541c3e342138bb6084a0b3c5db1b0e059c4ed42139b0e55820f4c2130839074699180e502f9059e2ed9354828717448d893bb09123ccc79884cd0a2e14f42b541418c9a3bc2096c00901dd00d644489b0801b189494986508013002401a8799025a059c00681d12756136c44581410bae07044e680b30232050c2e641c1911607a20a1c9cd092a104412d83508283222c23396ff0166157c4e640d5a75602142e78f0508ce44942e2905f092a157c36d403b8d0a1a346c386910d1e02142e78f050b4244946e58155289a09443539419045a0a2a006c0350012059c0d487b3095613241c486ed0a0e107406a8671001a100c042846308e6136c01588490d26508c2bc8519139a0af429f875302821dfc3e781430e5e08e41a880f10b76271c4c086130c3618dc01d4143883a0704504414188c61d4c78f841c801b136c2c280d502ce107401a87b309560e24015888b0c62003206ac03501aa00d40048799025a059c0d487b3095613240a185390a32136c20e802b0af20ecc1c486ed0a7e05041ee82f506d253dc40d894d12960c3c108871d0e8e1dac2318a130f9a1e041d183e32991050629f802b083a0e2435684c90282071c20184631f520efc0f783f503d3022c2af84a703d21b7a0f7c37500861d4c23985790dda177c78f8a091416281433f867d19a224b403f827f20ce0b9c121890683d3019c0f7414382860d1a0e0c9471f61050e20e87b309920e2437686ad071e0f6c0a18403010a525c231853f077e11cc3a981af0086136c0158579038221fc3e685df1e3a2824505867f0cfa334449688dd04fe419c48441c1939a07042af80ba82871ecc1c783db028310742b7858509920e24376853f038e118c23987530282153c2af83f50bbe33d4504804319a2251c1df84a90b6e0df421980f1194648da0a0c6df0db2106c1be8143028248da0e3c5650ed611ea0e2c68d032506662b281e882930224448886f107a15944158199101e0b7c0a4419991221594415808910de20f416881498292447c30085d706a21b8c088936e8327224443785cf053616840ce80411b9610942b284b92bfd010614d819d0b9e22442e49283008247720b3c7b30bd207140e3875d055e01ac3cc803500120cd404482ab032604b40cc808b0eba3be42ce842b08ce124c2b2876702ce20320ccc7b30bd20664b4641c78f3200d400487b30bd207141a481998fbe136a0b3c08b1ea21cec0b383f703320ea20b3c6a70d16188c0b38e89038e0d421a7c6bb1df10d263ae83350112022c177880b101a159436b8467079d0cd63f18ee70022157cb72880c838b1eccb0985e8833307141a841938f6617a43cc909f0f6617a4004812d006a1e643ae8ef90326379422d81190d22119c2e683350b39064e77c82b50eba02740458f5103324ff422a842b079e01b43a187df0326342c8fb86a70d16188a0ccc2b51df2027404582ed0eba0d242b28dc3042e01b40cc93c1045a27dc572859d09760e34306814c8693022cb708461007a0cd6a078ce30bca0c641a5409d8eba1f8cb468ee7013a50e4246935285db1d740428a61046e427c15a821700da05f4b708ac327820bbc00887e30abe2032149c0110fc645da12bc5cf15ee168423380110fc6116c53b825722ee4e2c0a591c9100a3e020a4c6df0db24dbc0a4834e83d35354407412d825a136a0cac37d2ba104b601a812d0abe023400487990056222c41e94230fca17a4a85880f10121b243ae83f900d6131415787d92a6e125c279854c825b00d43cc81950d8a1b0c096922509b60bb4a11412d806a065409681d18d1e136a096c195001200d409684db107a508c3ef85e904ae413a096c035032a1b1431282630712107426d800d89921bb4201856f0ce200d42838799107a2124a1185e9095614643f387a30f421b24096800d08c5065600480350f32101c0e881a90f66136c0158849139a0e8c3ef87e70022131414981950a3614446e18721093256ac2188351069200f408681e8832b101c0e881a90f6600d426d8009109200ac26292b9099227341d187df07121bb43f380110a3212ac201841d0ade1894283879900da13c40bc8195033e27cc99c83bf13820f7477f93c1082e10844dc8e2f066a10cc3b594b48843108445444c580d6019c27a41d183a206a2252c48f086107463d98009006a0744008841109b50d16369880a83d34d241c641d1806a1e640048407094a0d7c0448119098a074427a851b09b627341a2872083a307a40ca81d107fa136a262c0090232101c01a84c503d206540e880a709b513163ae84a506be134c27a44a580d6019c27a8262880f002401a87990c9a197432f92250bd2021420390750b9e42ac233842f08b71d7453b442f892a372ca9b85a7045e4b8a208c9cd0821101e04284630956132420e83f5080e0b241ee84db1092273428c83a301e61f7c501853f07121d4c7664407883a118c25583bf09b61ab442489cd0a320e8c3ef83890a7e1bb42398043065e177c3a980f314120f74668822f219e12ba1fac7cd09b627341d143cf9df250e4b4643a3911621fa1afc64f0ca601b21a2d5ab2575)) (q (ReplayFast.packedGroup 6 0x159490f86e3032e169201acc3f1086011401a84da808b224432e80130536173c03480450f6e21bc0ce8217243e02e4684855f01d501162e7865d0b4222440a5842b2bd100d6a4c80130d3e208c4b98a32802720f441f836d0f66004c005866506e200d41a493bd008a03744118a331a3a4e24108837d09ee0f4c88f813107c6306c8248bfc826328d451f8d89117a2a946138bc117ae2ff461c8c1b0cde1d5437394d281bb20fc06e4121946a28cc51f896718d2347445e840d154a309c5d48bc117fa306c37e82fb08fa0e7c2bc82bf03764a5c14b813c81bb004c1e9800b0cca00d41a487b3277a0dc488f8c2717522f045eb8bfd18720bec3aa85790dce4a5a022cb15006b20f488f80450026002c01a8701093a13dc1e983ab0f660db44118a33147a024c68e89eb16aa2f045fe8c1b07ce567c2bc82bf03c63e0c56586bc806b004c01a80dd223e20fc1b680450f66208c51e8d81226a28fc45e89eb146a26044b385ad065a0f4c1d58b5517822f5c61c8c1b03c606b407b8ae716e503de2a986750d7903760228013001619941e983ab0f660db42118453223e208c5198d1d03ea024c5aa8bc117ae2ff460d83e70ce60c8497691b908de0002049ca3f117a2d549c7840e808b004c1eb83d5084a1ab401a8013001619941b883d307561ecc1b68c3f107e224488f87bd0ac601a42e78823146a28cc51e8a3f141e360445e9135008a0cb45aa8c2717822f5c5fe8c3907d20f9c2bc86e70bee126c0498755252d024e18183990f22138426f89ba808b103420782e503a6204c40786df0a9618043f981cf039a3a6201ac83d00260f4ca4c800b07561ecc1b68035008a1c044118a3318d205bc5378b54808b00d400983d32932002c332837107561ecc60d804514d62d52022cbd70eaa309a01ac01307a6002c3d98c3f112201a42e78264802f2ea45aa8bc11b762ff2009c83f107a024c3d9801701ce17ac8b883cd002608442d384330089005e049801722e2004c06e8657154e00d42e885a7089e0ca407b8229022e33642e380bd090a0724336403581ba195c3128093002e45c400980350f650376049801722e2004c3d985a9065210cc10880459872309c36393d8802f024c24e87b306da005c38080450026048431286570b3e3cc40988af72cde28f451f89eb117a210c60d8c2716aa2f046188b7303c6368ca68863901b904c62e881430702463a090c093008a004c00b80bf0f660db48d88433187e2bdc995966f147628f45038d81183630e46138b5516e630c49ec81e3026204dc078826119b211a4a3f404585d6005e04987b30466004c00b86250cae00d660d8c2716aa2dcc15f8cea8027004c87984f8802f08cc421804501261ecc1b68c3f223e208c24e8a33147a34746c089eb226a005c60d8c2716aa2ff45e08c31057e078c2bc92ed0642126c66f86bd22f203d423b80350aad005e68e80e90eca4604798812105be020c00b89f714be11a47d88bfc824305ac22684f0808b1eccb248233147a36045198c69017e210c0b78b5517fa01145d440ad857e1ad2049c83f107a024c10686570cba1ecc1b680ad1f520b3c1d793bb0866210c60d882129320b3c5198c69154a30e46138ba917821e54373812102fe07dc9ec43af908630e46138ba917fa2f045b98579291502b6049820d0cae197431287b306da02b419682cf104e28f44f583c10866167c1948211075e0f6c6ef83d887b70ebcaa093d92c790f061b680930cba1ecc10680ad059e209c19686570c4a0f042d384230b5a0f664218a3f117a28f46c082cf18362dcc5eb8b55178228dc1e7c6770cea2b9a1e0c0bf06da024c32e87b3041a0b3c60d8bd707822d52056c093041a2a9c05680f7865208a42fe40ad86da1ecc0498657041a02b4553859b108603dcaf4848f010608a42bb40ad86da1ecc049865d015a195a15fc67317f902b64118a331a3a02b205ac75517ad02b65aa8c1b17523bac5fe4093907e20f43d9836d015a3ea4421911f057e08cc61f8c1b16aa2f5c61c81e3079e1edc5b9875b1cfa28ec51e8de71b0206cc1bd80f1017e024c77f85a904221c5c219845726b24ab4850917d016a08e42518351281619b21e7cbd71f522d5460d82cf184e1b9c1e080bf0b520ca4219941e8783209c51e8d8103c60dec5b943af98264f6460743398a2a15b215fc0ad1f521ecc1b682330846169405f8c1b16aa2f5c0f18b731cfa360c1bd4233846630fa15dc51309e502b63d982bf015a210ca4b826597522d545fe8bc1057636ea056c2bf0f660db405688430ba610cc13283cd04220b3c4138a351b12309ca038c3884cb108c2d28ba918362d545fe8bc1017e4a3a056c2bf0f660f040568ba917ae30e46188bfd16e61d3c13242bf857e0bae57a8c3e857f1ecc9de836d0782210c88f949901ee1c945d48c1b184e2d545528bd7178230e437381e30eaa5bb417d8a6b146628fc94b83b1075e31a445e812108260afc5198c69146a362418488cf067208f43ce855d05d503de4118a35147628cc51e8a0718d2360489a8ba9184e2d545eb8bc1187230c47b5875505f603dcacb812b048e289c46788628783004c27c87b701f215dc0748211255a1d742fd434981ce0d221b8c00b07a61f0422f83d90b5108ce4488ea100261efc54987bd01d20dc4119832887473ad41df436d8f66) (ReplayFast.packedGroup 6 0x306c5d48bc10ae2189c62882fb146a289c6888c3123ce163a013c02709b5026e28584030c4e15c40f1809b03ca05ec12480bf13ce10cc2f684d7130212943b2848923be27dc0ab86d4804f309c334800917d6002c60d8c2718721b9c5528c3f146a28ec51e8a3f1b1234446cb89811a9e281c4f588bd223e15c43138c890286260c2c78591087a076c8048b8f004e1b1c0c041db8152306c25086270ae20c1c10b8e151d6a184c0ed86b4842f02a46138c1b057e19d410b8c3106d22a9411986a516e5085e61386c706d2085c119c1e1030e162420a840f135a0b04420421797ae2a9410b81e31dee2d5210bc6e70d7e05c43cf8e610e1506066c481810f6a34443738edd116a260c17c876d0b260c349ec420d86b221020fbca35130628ec5038a330fe24a644368ab483771b9c3cf81ba83b7137c2ab80d111d626d20e9c9810b2224148ef41bb843a1c2a0cccc0f0eae2d920c0ce850301064e1bb8b64804f42b4ad34023804e008c012926514d905463818a6c82933574540413d86ee2db2055cd750cce207a005c4db107e002a00fc0cd262225bc4bf400b80122fac88f8571108630e400f86d10226002c61884eb16e5002e61f800b10862f0400f8b8f0da200245f588910f6e447c2b88d090eba3be410884331caa25546cb8d1f146a163c412862516e621bc3ad82b5066e2f5a00fc00917d630fc00587b7223e15c44218bc118722a9400f84fb015630c41b48b730e8e1dac376882509d62f5c51a8a3b146628f41818d111a9e379c5038d1d00ee2ff40cc8b55008604143c182e9188e0e5c10882a30e4216f42198727095d04162b880430f0604f418a858f1e961404082413d887e10d4082c4210f9101de09586ed0ae211cc09e94a328fe19fc3e2400b984e002c618807706d2569203bc00917d630fc61c8c27001630c44218151223e15c45e087490dce2a9400f8891146a28ec5198a3d1b1234444c08983140e126c18181050aca06ec5b98a31278e073c5fe85d70326119c7728b5501a61a3403b86250291073e51887491d0a15c437381c50e1a164c2c781890dce04a420f84771229071621e876d1112235c319831b23bd06ee37381bb054e2dca082cd111b1200245f58c3f223e15c4613889117ae559471d858f0f321894082886e82a32f043a486e7154a1b440898b8f2b4a28d46c48d9713063b74030ce850f6a42bc45a87c8801b0be43b694e10e19002e61c8c270dce00245f58aa5003e30fc35686c706d22dcc4128a35147628cc6c48d111b2e379c742884317820a9c5318b8f223e15c4389849b060606ec0058bd72aca10642c7837d0c662d543e58060801722442b2876510260544330800b2ac621bc05f800c83771e64549870902f21db20d8c21f0ae21b9c4128713146a0bdc17c8d891a221ed4386817f0ed906662ed819281571edc055419786ee47ba082c1050015064e822837d036106063da87c882ff15c43199576820b0dfc0a8401f89b620fc0048843003e447c5f58ba918722f04618857101462dca055c7c30cc1007e4219499015630fc004911f17d62ea461c8bc10ae20d8417d801f184e1edc6848ef909f608442198104803f0bec1b086e71306007c9198a3501e208e40288bd70eca122493486912c7502ae41f835d0156210c0048beb17fa2ea461c8c310dda05fa055cc3f0302210c3db80091a123be41088433223e0d740554105971e0eb472a922f129a25544b289391a3e0e7c37a86f30b1e09ec3178206815752644118aa517d63e4c5fe8ba918722f0451a8a3310da3b7c17d8d111b2e422c63486332d9e39546458105015506060048beb184e2ff45d48c390dce0d84421817fa8262f020b7cbe30dce2f7a0b5c6852755054e34285c482973624688898329c232d20a1c571206904f621a84e108d6245206ec3e5075a208c06e8a35147a11f40c085810afe259c4f581532d36264a09bc53317f904c617b83ba801320f400440e588ea137448a40e19342118a06ec3ad104628d45198a3d08fa06046cb896710da422c63489eb02a60c4472f80a5132502e60ed86bf0d7a18b43e58346802707843168dde8013210c0098009289501a651e89eb03c601040ef81710d79010631494d0806b1a6c2974009907a00d432e8c3f112201a414d85cf08ce010406e800920be1edc22d81c50db9010614d865d06b602e429b819301ca2a4a004c069006a30fc421883f00260374020846300120f741c285190bea268429f40dd8b9e19742d0829b1086224462a87fd01ca10ac24a8a9304ae3a82020c0130cba01a42e785a1086630fc01a84670536224441f814b20be10ac37180410abe3a841498799059e09c451a8d890d66309a034cc3f1086197400980690bce038406e87b71d420eac56085ef0f6602fc3a39009171e044c8ec40e1a23e179c448865d01c2159437181ed03d62a4c3008ea1011a152c0cc40dd89b630fc0348ac101ca2a4c75083ab017e210c0098b8f0da22f5c61381130eaa4762034cc3f108620fc01a8013017201a43db8ea105da447c3d99009171e2ff45e08c391862208c2bc86ed2cf102e6448865d008b178c022406989b6004c421883f2012447c5fe8bd7184e044c61c875509c900d641e84db1086004c76880350d3e2e3c5e083ad104628d46cb8311017e2b0201ac65d006a178c61f8891008b))) (q (q (ReplayFast.packedGroup 6 0x5be378807480c700240078b8f02de309460e8a8d040e04943788823146a03cc0314207801230945a488bb146a03cc5da8d11019a099c7ef416f971e1bc400781db265605ba037ca351dba01ba0b7c821146a362476e8cfb040e2da4372806f903e28d46a0921b1b12350ca2987c9116a4a5c17c876d29da4c1a00fc1e1103d003e004800f003e12ac1ee840300de00ac4228849042e18c42b8812d0a3217b41dc8f3b10bd01be26d801f8012003c00f802b00ea211442487df0de2085c1248bc317be2fa40b78bad0eaa0bd4079905312b62f64ad1868f0bb637fc5ca85c707c601ba124c00f003e085c03a86f1109221140158571049200246129661177e32fc5ea424980ea0794015421791161f7c42287650be2159419888111012508c1598a9b0db1007e004801f17d22dec3788181104628d40798ca0840f1d5c10f8741146a36246a08d971dba486c27192c32bca1f243b6854680c300246cb8d111b1230945ea8e131dba00245b892d3165a426465a90d307c2488428482a5040d007e0ed801f00c2069c0f2c6311c89076e0048c44803f00245c68a6d00c2003c09281db003d018e5da88d91fbd01865c786f100c601820a8c82302a2078646c8a3480c3002461b8009184a2a843668b7100c206c4401414b820e0b3c4128a351b12432cb0486b280c7041c95740518eaa052c028401f970622845ab400f8012003c0158075108a212400f84ab08060efc09685190c6203341dc871110bd007e007884500ea06040158849108a01d42b8801f020e07940318b49169a31bc59b40638c6215c45868eab176a1d5c5ad401f80123094b308b53177e0dcc06682f50e09003e00f806308060efc0f080092502118c1ee83850956213429f851906de003c17a83b9102a3ab20f0c00900c60efc201812d042e13041ee801f095617d41798249019a1a7c0f042498eca12242eb856502a63f142b8863108e1085e03183bf08060f7400f821706de14fa10bc35b07ba033400484ab03c30a2c7ef85f280c7002400f82c70d3e07840318a7d17be2d045f48b9505e606049408bc310461d5451a8d891a82365c90d8fb516be52a496196c526b20f84124418180122fa40838bdf02de2c045af4063801207841638063030230945a4960119de0ee44268bb48303007c031928103c20b1c34f81810536299459f805103b728d446c81a6830300249408b5317aa03340288a351a221aac0d34063984e0784163801f0d3e076c083815110463f0c51a83c9079636246888d41144640ac32186850f9231940318217167e1d540c041db80121ab45508ba7186e59845a982f3019a0a5c2b8868518ca2f543aa8051146a36246888d971d0a1ed486181db1149078600482c70d3e007c3568b8d17062dec4118a35147636246888d411bce0b943eb928116f21d54a718b7908861d5459c8a6d0b5a1c945ab81e1062a00bc2348525135a26bc3a28991047211fc9ac8573043a51b43e542e580122e3408382e520562de4175c68518c90b1e004801f0d5a0d6c17582c714fa2f7c5a08be91786391c3aa82df946a24c40798ca117c50b1e1ad82c703ca0b3c4128a35109a002416f8bb501e6309216fcd8905be03cc74b8b5b167a2eac2c5800e85bf00245a98bd509fa2dc2163c00906b60b1c6128b49020e0dcc066928b05160b7a163c2ed020e0b1c5a6833b167d0b1e08383731c8e3f0c51a8a3d07920f2c6c48d111a82360410b82c7144644d403187c885db00245508c3716a62f541b980cd0eaa01440308a35177e34443558fde85d7002400f835b0b5a1c943568b8d17062dec59c8b790eaa110c40f8a35147636246888de729c60b943eb8b5703c20c5401784690a4a26b43a29177189e26448b2847f082e045a172c00917062e3408391051c750a6e066869f104628d46888267034d018e4118a351b2e34440668063116a164c3f0829a803f136c5f58b8f2012208c51a8d971a82344417284e3184e3e4c5aa83c3003d0b960048c2500122d4c9699461019a1bda16fcfdf17690a6e14b95f905ee0be43b642998eba1522030c6e7104a28d46c48d971dba01848184297819a1c1213cc74d0eb20e2457b846284e32ee45ad84eb176d099699593e518b1057e2bf8581115a228c20f811302bd09862b884ea84af178c26a4249847a266a10dc8052b560e9a10bcc1f179e09e483b41f7976a2eb471d8baa83cb531435141e196722d5c8858b7883b7062c324414b829628d20e9c5710f5d055e1f282f30ae2365c4b38981211621b44c18b05073e222414c878904fe0c6c45f41438cee5a9c35c410385e612843138d110f62336c2b8908b10da260c4568889043623bc4818103194a482c08981568053081c18986fb0051044e33a83468143304c5cd8c1101422eca068c6ed03ed002641e800881331f5c82740278a6a2882005c1e10762103a004c83f09b6050c88f8c3f004e1edc005800910862fac61c8c1b01320da441140998c4e15c45e08a35147628cc51e8a3f1a2226045038d8113d622f42c8858f094210cc77c8c310dda289ca7b811306060c046518b730ea24f1c0e98da30c2645fc06884df0131074e5b984a10c4e2a9419682bf0ce619d42ff8863105a2d5444489b503c62b9c21c858882f70ddc5af41578ae234440e94143a23e30fc01387b7001600244218beb1872) (ReplayFast.packedGroup 6 0x1e6400740d3844e09f43e540639f4a18ac0a187228047175456495ea801b008c1c283dd001a086442285f50352018c42485190a7e1d9c07040638046086442281a907ba0e140318388812b222c2e7868f0fb242ac83a853b01d5018e29f845106f228bc1dc83fe80ab1ffc36d403b812a034a014c3a922e63c12006c02301de008c2858379043200ac31583dd070a0034422812d0bea11445118e9f149615e420e813113f22114096870908660de41ee8029005618ac2288e9f0af2107428388490a3217cc1dc80bf00c63c5c2e883bf08c6015401d42198046136a098c2790a7d00ee4fc83930e161c243fb8219086e233c098893a8013002401d43c9801213120b6c00902d9035e00480d68783002435343bb801219aa1dac00909e90a560048294875f0024a1b41238012048a05bc009016d00b6004802c87030024296437f80122a7a101c00904050dce00494b686e3002479f436f80124b021b6c0091f6d0d860049434868f002494d433b80121a2219bc00915f90cc60049660862f00243b943138012592a186c0092a590c2e004945a85ff002495c42fd8012540a17cc0090d390bde004943a85db0024a4a42e58012170a16fc0090d990b1e0048f688567002455042a1801230da14dc009097d0a5e0048ba6851700245a9428380122fa2135c009185d097e0048c1884af00245ea425380122fea124c00907bd06060048c24823b00245b840cf80122efa03ac7a70c1101561dc82f50c8203248af40238012008c08e8055170630944248bb501e628d4b3740558012008c02a80cf005601d46178c110c56211452140638b42169c31280bf00c501d6006858500aa033c01580750e9221144108a350046362467d81811a82041c7d289311825087e4c18ce5028e04c2103c7a50c7e4bea037c00905ea49ba02ac02300de01d41038845043e041c02a4221939a157c3ec405590923c045238054843f01bc006802300ea081c0048845186e2a84372874900ea00ac3568b71043e20642bc857f17f6299c34788490b8a2efc23483b514c60eb455e8a03129a1e743cf8db312ca1a0c46b87810749087e3728075030e5692103c009108a30a46178b6907de27fc4ab952510922eda0bfc7a710b20a84385406f971e076c011932b0d5a00342c2966f146a28cc6c48d411b2e347467d921b18622dcc372821f25860f0c71385a3061e01bc2e785e3103222c45fe8bd719be05fa0d8c2ff05fa22e20c4c7c9083e24bc1414023823a21140048023184a047403a810700123094424928b1769061e004820682df1a3c799402382de04740118e2b005621140838fa510925172011c11d0046199c3b382ce80471ab40b7811d00ea00342c28821146a36246cb80f3004624c44228849177105be08e816f00e90606424800916e2480c12f8a3482df0024424826a8297193436d818f0c46069c2a08f510b41047e3158e44823b309c067cb8f0d8e00246228b73240628d46c48c6d1872191c93a40b58eca159412b406f8312062c18b4061834e041a028c5650eca094a007cfa51fbd0036006800f01dd00a61e482212445003e0068be5001e00343788c21001e0034028866700510146004800d1879003e5c4800d8012003425583dd08060d5c09685f5001e00ac228825a801f136c006c009019e4024004800f001a30949ed8c0f023a2e0a006c00f001a047c030802b108a15c40a5800917aa384cb30805080c3003c006811f00c202d4014c823146a34446cb8d41243600a46c4802300dd00a640b802880c30024007800d104628d408f8bd50eaa018208fc009171a2e045bc863b10462a0c3aa844302ea28d43d2805b102a15d42b98d1113c2165c0c3812916ad00368048009001a033e5f4800f17ba2dec0c0811f0c56069a006c009001e033c0068c2527b6303c08ed18510462ed43318a34801b002400780cf104628d46a0800d005621142b8811d2cc205bc4c1400d801e208c51a8d971a82344406781b103b6486c0069483005201bc3a48df7182106c6004800f104628d46cb8d411a22033c0ed8c672436041c94081b100524ca47088e268363208c51a8d112502052440b86fd00dd05be424816e80df01bc411400d8012208c51a8d4109c6486c688881710320bdc17c800d0eda1d24367858e82df002417a94e9177e4d1c083830b1f8500a640a86eb0dd2049c01440cf80362e3a031c3111b6e217a007c00900c60e1400783890dca100c1ee84ab036200ac4228631025a1144067869f109214641dc8c5b10be033452583bf2b461772067c009108a114409684ab005615c41c486e5019e0a2c0b7824885170024228802b0ae2560c2554249805615c41c486e5018e470447241b180c6136a0b7c74d0a7d033e1e58645019e484a006cd891a22350476e89832436138c0064063801e018c5ef80090d5a29f45bd8be917c21d240b7417f8e92207c51d8de7146a4a5c90c82f900b21f244da88690ab210dc23684a882df0b7c40f40638012003c031802b00ea21142b893e502de30943188107036224ec525885f077205fa0d8c07505ea05fe4248bb482df003c9958063108a05bc083800f00ea00ac31881b10de2209451a8d1102fe25ea0d8c84500ea00ac61486f103622da20b7c009001e30bc3a4800900c605bc422800f27ca00ac2b88075104a081e51994f724dd)) (q (ReplayFast.packedGroup 6 0xa84347800d010a34c42e780950b8a095c078829708d21d3c419811c805b00a40018849003600ac006807b0fbe1d743958de51bfe02040e58d31005901ee014800311162124347801b005601ec06e9515005a0386014868f001a021486c40dd8052212400d802b018e00b6038802c818f00a40068085012901ee014800311162124780868f003600ac00695a31da201ec0a1876b1b1e340c31283c903da36f4108821280f700a4347888b1092568ca8a85db1e02003404283b70b8a12546e595fb24be3c5c3a38625017e12b49774003805200ac006807b0fbe5a342348003104628cc68e81e504a60c8412f4003801a00a403d872b04721d743ef801b005639ec6f2962d018e208c51a8a331a2231a4001825f05161ec41418a6120fa212455982c700da116c12a80e08007000c01440c7801a01ec0148e7b0fbe5a343ae801b108a00ac37c82090542097c4118a35146628f46cb8c691a3a27ac06e829701b60a0c9a380c70205037642493b1019e41d472a82110321036e00680290fbe5a343ae810b2c5a39ec2ea812f0112385cb1980db030901ee014801b108a0374411807b022300ac12982a104d615e4376818681bb00a400d884500560034088820905660a841b0825f04d60a2c3768823030e20642b8813101ba0a5a098c02b10460a8437681870ae20a0c51f88bd147a360451d8a07146a365c40c825f0b5a0cb442480cf06260eb48598e5507ce0c4420a8e61017e1fbc12b874f02562104573893e823f1dac2e887ef08ba46d40cf84d50ac20eea088c029003621140158111023e0a5c150826b023a0bcc3768751048a065c0c38a3b146615c45038c69050604c4a3f411f82220494014801b108a00ac08f8151037e0bcc1e1821f02d22f8210fc6ed10622f745af862b0ea2016a08fc111024a00a400d8845005600342c28023023e087cb2b93e9146a35046cb86a11f720bc41798cf11236289c47394ff06a9047e08f8c1280471dac01140dd81ba2124067421f823e30420b4c57102d1084e3e38fc100d906fe6958e4482a305445f141118052006c422802b001a21240888209054209ac067811d075a1bb417a8751032e061c8ec8571017e0a0c2ea87ef037d082601481e590920ae2011c45d004506fe80081548343498418b419d8e9e414a0bccc29152a2fd45d08bcf2b522dac11d882482d318c4ac6815082cf0de442f8a4512ca293450885190982141c1c486ed02e6181c2a885810afe236c45681398502156c1d240eb808603aa098c33d08d203c466540df9272291442c407b909200ac4118a351b2e03cc6798bb317722ebc3398138809f1bfc0594029805209e40ed84db03ca2e3a01ec13116f500a6014800d00f609e40278049007a06841c380d502ce05e406f4167849a076c26d8bfd17ae2ea45b98b551872208c72283c301f60bcc9ae8a350c6a422c50e80c30edd037e024875d0f8e08dc14c40d580922b7406f81eb01a9037e530875d0fc6179c94481ed0f8e2a3c0369651055e2acc1a29336807b0034014807b0eba013c0a6816701be0fdc1c68ae50696420422b803c81bf003403d804f005205340b382870eba213453087e300221cfcb46855f04aa12345599081052201b404e816901be1e6405e834307520eac0ed8fc309b5059e006807b04f206841e0414d8eba01242f383b7046e427c3c98109066a036c0f5939081ab0224024875d15ba3a042f3875d151e087c0e6872c8053136c006804f00f609e401480d500aa05341c683db049a208c51a8a3d1b0244d40ed83d517d50536006804f00f609e401480d500aa0ee2087c3dd07a6146202ac69101121d7477b85db03d6043c0b385cb03222b74104814d209e26a40cf80550db90356006875d1bca1f8c00885452c3245bcb16960f001a1d7406a87b908c2420206ac00d0eba0d3c40640298eba379453085cf26aa035404486910426171c0e581bf1f0a068410f82ab045648940be806d07820674014421f8eba427c3c390ee81ab1d742e793551bca1f8c0088c9f2c3206841e080d5043e1f1c3dd80df02f9087e3ae82db2c1e1cfcab6909f101a08c415a86d3005103563ae8de50022583c3f183b70d961dda03dc4db04f2003406a824303b62e3c37c8c31154a2ff45eb83c30af21d3c2398f0300b63f0c51a8a3b146628fc31a86371a82365c5038d1d117a337c719867f0676218c433807b10821f2c50f89f30a1a087a19dc3c306b20b2c286832a81ab09e4027800d07ae1a4461881db171e0f0c1ef8bd70e9e208402d8a350c4a18c46cb8beb0b9e035419d43df83b602145f5863109a2016a1edc11907ee0d2a1ecc79925f50f5e13c804f001a30c40ed8b8f0786090c5eb874f1042016c51a86250c62365c5f585cf00120cee2d280bf0675090e0ed8b8f04f2013c006808503cb07945f5407f80fe010c12182c30e610f5668888ff04cd0f4e2018379161a0efa1e5cbb70e9e2eaa004c5cf0b42117c8928f0501aa1a340048dcb09da0f2a0a1c071176e29d45d68bab1b2a1d3c0a18a3487971eac3ed8797051a51321dcc58703b500b60678bad0c6200b213ccfdf03b6136c5c780711781013e26d8c1b009e076c08f8b8e809f013c7e7421993e61f2431a88568343225452090a2828718c42b88eab11b104c614180f3175903ae31581a11f49038606f93c0801f) (ReplayFast.packedGroup 6 0x2f0404983b3018601bc5f540c380060ecc55286f916e61d440cb8531146a28ec51f862b0c6a18dc6a08d4f140e22f460d930f059202145aa8bd70086031c03c832b0f960d64095886680f30ba4151827480df18c47214055987e00b402a806f18622f0404983b317d62a9461886ad065a069c61c86ed01863e4c5fe8823265228d451d8a331f860c046a08a071a3a296c4f9891f13be108423b8da1257a06dc34080791e22339439987510495030e61c83b3154a05ac5aa8ea91f8628d451d8a3f0f32350450388bd14b635444f980c317ae031c3a7812b0419031e1f49302818718940b586850ed6175c2b285c50db612140c781c30e3501be02a8bc106da3a3202ac003005a015435681410c9a525c0378823147628cc6a78de7140e30c45eb8b5517fa1d3c2398b73008616e4258807f0a52149c8884055805a30c45e0805501272ea4a4c82fb05a62dca02acbc10766306c5528b730ea2065c2988a3b14661904503805517fa567c0d38c39278e034c43384790cf21f3c888405580062f043a88197147e22f451e8d811476281c60d832d076616b455781a700aa2d540498c3917ae0fa40958ae6813f052453e408b84de000a038d657179a1d6c5b4406f8b9e1a14037864d224a16942e2808b09290156001845d236a1fbc02a8a870c4a0f62016c1db184e30c43a48821146a36243728d4102fe2f041d98e930bf214c4a668a331a3a28ec503802d17fa2a940d380190af2337c31b8a1f1306126c0a387c900bb0c0c434402785f603ec4128a35147628cc4c18a0718d234742be857b1916136490583f1048e1ea445c87291fea1f3c01340598006178c38f402d83b600b402c8bb5013e2f7a02cc0590d5a00b46188beb154a2f043a4805d00e214c204fc3b31c863f0c038c63100c101763728749104228d46c4945325f618c43a48821146a36243728d4102fe28cc97d8859263e0ef4529843d0f92314c210405983b600b4995805c805b076c9958821146631a43ca80032656208451a8d8919f6350451e802d0b9e4a94356846700c601bc6188bc1184e2dcc5aa86e513a230fc298930f0bf2189431b86350f321f6c2d285a10fee016421989b522ba08544678983060604a420b808301ca156418a8bd7084a116429b828909da1e5a037c5cf0c9a16942d0868508ce054ca048623034e3d44273829e80ab1954900402d83b64cac5e083b300aa59bc51a802d1781018e001821b2711015602d803d8c56306a016cd4100c24c3a006c3070007000c07780031712000c7cd800d000621da006d009001900a631a86370f92235c49782c4801b000c00640239f4a215c3188bdc8037565c0958062801b01c45dd40038006075480480038052006c015800d00060de401187df0e565a3411c8469005a00f4424851901e6256c7b580d5098100f620e83790fea142a016c00d00461d7401487df108a000c09684c9003611440158e7b1bca00f401688491bfe043c64f81cb1a6100b61df846306f20514283850b005a319c8d1862b03c61bd43798a510192030c6de89d710d222f42aa8e610f9100f600680230eba379401487df2d1a042c01e8d311bfe015464f403d824a003401180291cf616b439582390fbe5a343ae800306f20514422812d0992006c22885070056142c63391a30c56292c6de895d042200f426080db1cd20cf420181b5014a46bc12d90b905c223ba01ed3b120ea0642011c00306f205140148845025a132400d845100560e243768023083a15e406f40238052211400184c907121bb41bc8145025a006c228802b001a008c016888b0d1e212401e81672a2a18c40708402807b00a4006802b0036000c4228451025a13241c486ed004600b442480c7021d00b61df8379028a141c28586a11062468c31581e3149e294420180bf019236f441d89eb117a1fbc20a8e6108c60b0479086b90aaa2332011c02900060de40a28845025a132400d84510056008c42495a30a3213040b380f307ca18c44ad8e5f1662100a011c029108a000c26483890dda0de40a2812d00361144015800d0a1620c48d1862b080602fc01185d50b4e115c0aa884902cd000e014802b001a000c016806f0fbe1d74395968d047211a43b3803d04a615e404f828b01ba068414b409f8052006c001802d00de00f442480cf075a211415082530566003439582390056027c06a8283052e0ebc163842d02ae256a01ec0290fbe00343ae87672d1a212400d8f01007a03747688fc3248e287206ec88b0fbe37ac1c686b707fa0faa01ec02910923c04015809f007903563ef968d0eba222c6f58767019b1adcb0e89cc813f00340a6838701a901be0168029003621140378111104502563a7813a80df01bc014802b10923c0401ecd211a82231c01e407b8af2027a037c003001a021401680290036211401588491e02208c7e18a35147628cc6a08d9701e6281c68e8fb919e62edc5dc8bab175e2d6c1e589f308e6337c7d893c70cfe2102016c0290006006c0068849005a01bc06783ad00f61f7c3ae872b1bca37fc11c8081014e1a5c0e582c7051634c44ad95b9050501ee014801b005a000c4458849019e0eb4037884505421a3c015800d04d61bb403d82830ae2061ca7b881d1b2a25340668257061e0a2c3b58d8f1a0608441e481ed042501ee016826b0052000c42480cf108a)))) (q (q (q (ReplayFast.packedGroup 6 0x2843a88bb717c2208c1d9937681432cdc5af8b5b00df18c46918ea88067006c016802b0066208c3a88a3516ca2d6c6a08dc8805f006c038802d00f6006c017804b024a1d1c422802b010a042c0378a91173e2f840f08c5080df1d445af8b5b16d62d645b082fb28a1012e445810300e100be00d807b005a2114015804b104628d46a0829500de02843158fa50f3200bc6a883ca805f3944017406f81fe01c2025c003005a00ac06b80fb005e00ce016802b1c560a52017c75116b62dac5ac83b305f6087a00dc01b006603244128a3d1b0244d45198d1d1476281c6f38d4f146a3504016884500961ab403d86f9005601bc2c280d101ba30a45b48b4b17e62f34a6f8227008618d431b87cb0fee26bc4c6802f1f7a112c2ac867d237103764128a3d1b0244d451f88bd1466347451d8a071a9e28d44c089671a8214c41d9930f0c6a18dc06e81ad06b227cc420812b19be2f1206ecb6b169a2f3c195804300f103465db8b3d175e2eac5ad847319be03aa064c02d108a006c019804b00f60214037c825146a3504016802b00de03247f18be0819300fc097406f904a28d4688809f1466347451d8a071a8200b401581d3176e2ee459e8baf01be2d6c5d687a319be16d49e395f90221012e016802b104228d451d8a33147a28fc6a08a071a3a360445e8295019244d402581d90a620ecc3158637018e304c5f789f306b2337c420404b904228d46a08bb917662ebc0ec827d0dda012a019c003003601ec016806f11161a3c06180330b9e171402792a52a2a1f1c2179322806700b400d806f018621140158825146a350401980d117c218c4a6f40d1904a28f46c09135147e22f451d8a07146a3504072930f0a620ecc31b8631018e2f8c5e1835913e604ac4204033904a28d44c08d411a2200b40158b3d17562d6c5d687150c6215c42c8959b118e4bec138858f018a0a9401981ff03f64d62027c88b0442013a061c68f111603cc3e9406f803601ec01688450056208451a8a3b147a28fc6a08a071b0222f414a806f226a030c06485310c5618d431b8c1316ca2f240ec83b30f464f1c09580c7090103265a3862b05f9030e4108a3d1b0244d44f58a3b140e28d46a08bb917662cf45d58b5b012b33fc1e380c880df208451e8d81146a3504422802b0ed6516489a80e500de00fc087406f904228d46a084e91476281c5dc8bb316b60bb45d687151b4609f43d193c70f96044a00dc02d108a0494037801b0d5a03740618179012a00b40158a91176e2e7c9968821044e12b41d982fb1c6e4b6431a847d084d0256092802d00561bb40688825147628cc5038c691a3a51eca13857908e6337c719819d012a3c1c165867f06062462061c0dd003601bc092802d005603840618141152204ea0a0c02d005600fc5af8b9528de04c617d82d281bb000c016801b024a01ec422802b0592568c4128a351a22027c06e81310277007c5f04131904a28d4688809f003e04be4128a351a22027c51f88bd1466347451d8a071302259c6a08be317b214c41d9822706b206b466f86370223210410c401b800601bc092807b005a21140158821146a28cc6888d4118d2347414a81110036035c050947b0a66509a088c125005603ec084809f0186007c087cdc917b90426001837d27123ea4073822d06de48dc2d48457021103ee001837d0056035c875406f80f600b4422802b0ed603ec44580850206042c0378bb717c218c4256406f805a00ac0e9882500de28d45198d4118d2551451382fb066e231c5ca410b8be21594445802b0d1e5bfc681851f03360ed2081c0030be215943b5837d038e370cae982512386014c1b786e281f701ec3b5802d108a00ac4108a35147628cc6a08981140e31a468e829501f603fc3bc947b0c5633fc7d285790ce64bb419b8f71144e184c199877f280103fe001876b06fa370cae991a500a60eac17f88c719fe08d45ee40fb800600b40158821146a35045198c69024a035c24887790c56354406140eb8b6a01fa072c01f168101be51a8d11013e074c0378bae81432fbc2bc80a0819304ac9e380ea803700b4422802b0186209451e89eb146631a451d8a07146a3504688801b19b6007a00dca7d17c62e545ee8bc305f63d4c00d40c394ea037203dc02d108a041c03d80c3108a041c064407b805a2114083807b176e2194410407b805a2114083807b005a00ac4128a351a820392079c4cb0bae119a072d30f01bf20d45d640dd803e2eb2049d3c7039d01ee412800301be01ec1c58a35146631a4016884501ba55140de94dc80f728ec50380df005a211404986ad27ca041c19680e5007621945198d1d1476281c422802b17722d6c59e8baf2cba2eac9e3807a81cb000c44585650bc64a942ca921e81bf037c41240e18006034c2f3888b0d1e4eec2e295151b95037e51a8d41005a211404980d3020e4c3c06ec0031a8236240838bb5177232cc7498211075615da06dc0030aca039c44593bd1d2205f46f793051055034e00180e727123ea415a935081a32e445d78bab0af2025201dc88b0d1e173c69885c51bde4df40e5848b2aa6104401d4093820e00b401580930192030e3a480c3176d03265da80c387663f0a049c10710424bec51a862b1a8217e45d9406f946634745c88bb9175a03fc0684055946a3504011402d83b630fc02a802d1862) (ReplayFast.packedGroup 6 0x1d7c80e810700af1b1c97d401b8bc6006c02b8f31090e0f0403040698bc615943b2805904aa58649fa860d0db617647c740618bc615943b2864d02960164345961880af000c2b287650bc61fa48fc803704aa016404193c1244a1eb4ab186108037000c0248765003501560018bb916b62ed43ab81bc805b000c000802d0056211402b806100aa1e6407e810680c300b4422802b00020124083804080ab01544114057801a0004016802b002a010671581d8805b000401680570082208c51a8d111a8213a43cc806f00c101060208057805a015c000804900c3208c5e08a351a82526460d8c270d8e081c98783b30242018202bcaf7000100b614d8001005a015c4118a351a223504274879900d238a4037cef908664f8a034c7650fae4074773880b10120bbc2b082a926c9015e0168041853600043b284892502208c51a8d411c5213a43cc82d5057900b614d80010092208c51a8d41005a00d6083930f178100b600187650fae47e480e8ee704aa120c9bd8083097a12d42d3401b81ce0df45728aaa8003000400d8f9a8043056431983b125f1006e00d8001004200b4020802a8037000401a858d005a00ac0108125003500d60008021005a00ac01a804197762f940378b4e806b0004010802d0056049401a8823146a344404f88d917c900d6000802d006630ac5dd948116da04c45d140218042000401a858d104228cc63495488043000c0108041059200b400080350b1a208451f88bd1466347451d8a071bce353c356802b18562eec5a78bd100ae0ecc31280c700d22fdc2398cdf00fe2db2034c0030b9e34c408c85a1254a0ce41014035804200040208c2b17763f5429886251de100860008041005a0dac4108a3514663504634825d0c4a008403b8078804301a4006800106d6208451d8a07146a35046c48a33005a00ac6108c2b177600845e886e5261e0c040ce803480ef525c0014069805a00041b58821146a35045198c69008201a403b8079977605dc5d184091a6101de001825d0c4a53ea034c04100020dac4108a351a820974312805903ea00b46c48a3b140e28cc010c00d0056097431b863506d633ec68e8c2118562eec372817f07664c3c74980190f921fdc0108a1f119e2fdc49c8cdf0606051c434404180023e6c000802d005601a4315804080d3000460a40578a622eea020c2dd104500d60108bf6805f34b400140278ae21ac200dca99003e2f92000c02d0056211400d826b019e0a8437680350d5a04743a88041051601a40138257005e0004185830d12be281c01d40018516095c021826b0ea21ab442282a10056013c129837303de1f343e887cf0002265446e813f139e16d2000c02b04a615e413583730516095c3a8884505421bb465b8d1d0e5e0bdc7838239047e19c4078800106a2105c4e684970abe153416882bb038100be02187510dda0acc1418e870ae228d451d8a331a22283c6a78de7140e0414095805704f60ba403c9579072e1e3c39384e109621084aac4027851604743a8888b108a0a8437682b300561594061876b010a094c7c9802f004e20941808303052e28ec5198a3f140e347409f93c711721cbc39485b704721f34078835107f64dea034c01b00820a2c135811d0ea200d4356802d108a0a8437680cf056600ac0c0806904ae3a1c51a8a3b146628fc6888d4f1bce281c1538c69025604141858283009e094c1b9813f00fd01a60c0828b04d604743a8888b108a0a8437682b30056159406182530af2009c13295a5052e0c041818a35147628cc51e8a3f1b1234444c08a071a3a04fc9e3809311720a0c6d885b71f62178c11c80f10ce20d441fe8ee48083006c08e802d006a222c135884505421bb4067802b008201a403b8297061a0bec070802e80ef000c12b8751056600ac16495a30506094c0178825060628ec5198a3d140e347403b4069819e02140818283052e15c49ee4041803609ac08e8751006a00b442282a10dda033c0158041052e0c2c9ee895f0ae215e4503828304a6036c070404183021d4442282a1056600ac06995a30506094cad2802f146a28ec51e8301060636246888981140e024a01ac00d003600b442282a1019e09ac159802b04be04743a880a105160d8417c8a35147628cc51e8a3f1a9e281c6348d1d1b0227ac45e93c706163db401a804104ae010c095853303662b9c0db84a107d2421c0ef8ab080830d84145825f093a1dac020945904a615e433985b51f06183c05b40419a220acc14185710c4e093c6d186bf0cea044caa3817112fa09ec4714035801a04741358a3318d23db442282a10ea228ec50393c7147e22f451e89eb1b0228d45078d8904be1bb4159802b030201ec51880410b5a00840b980b900d206cc1bd803515ce06dc05281df011d01a60208a3f117a28f44f5806902e219dc3578159076208cc46a40a18036047412f826b005a00ac05080c904ae39f45198c691a3a0c2c29980fb04a50326050801b0ed60b9400180a10036097c016802b06fa03ec08491a504a60a0c91b867328e9028600d802d00560604b3782e5146a344403d806300660e0412b407b800659bc51e89eb146634740c0811d04be09ac422802b04a603b42bc867325da004cb26861d04ca3754b3180af025100ce2248002805f0984141401b803601c4019802f003601ec016802b010a)) (q (ReplayFast.packedGroup 6 0x1f7c7f2846906421d9c12f402980223e6c0008011019e006400580290072095c39582390083047473e8a3318d20b1a01cc25700564ec4053811d0eb61aa44138a3d147e36044f588bd110a0102014c00100320044014400b80223e6c00880cf0002006401c829705f6060401582b30e4a2114150833100ba095c3aa90531042094c51a8a33147e36244c18c69117a15c4141811d03760b1c1d78883048208f407888cf1a62097c005830880bb211419893270fbe00ac2bc90ff04a500e60068003030200e412b8755104228cc0158a351b1228f46c089eb147e22f402e82530af2126c68e8a0f002a0acc392884505420cc45788e3b20a61c2c220843705060c0c10888ad11124e2450c828b00de01943fb83b103ba103a037c3990f1a0b3478887d480bb003412b8015030200ac9d880a7108a047415086a9016221c414180411116173c1c185c508ce333439f404180060474822828b008616b4196825f06c21b0407b80f115ce0d440d2936a8073060408e9203146a28cc51e8d1d13d600a47cd800d0056094c2bc8d8905be047400a8181108a0a841988af113061c2c3b3830304be19cc0099663044500a673d8f9a803b000c00e875d0112298403680e90cb216a422b803104aa3bfc70b933f269100660ed80119c56004400c952e8023003400c8001005200ac0088015108a2e8c0fc803917760f9417d8821076614c471b8a35146628fc6a0896718d222f48b0839f0742220c801860b129e4acc49c87c9125e081200cc001005200ac00c8057008238ac02a40418006000400c802900ae1f7cb46875d01120044530806d01d20104445922502fa16a422b86b6808300a4020802a80af00340018799002a03f444584c2805300a461f405580f2215a014c001003200741e0807b00060064008802900021d747a4801d01121e6477c8621007e208c51a8a3312ce31a402a9499154a2f0461c8beb1752089c1d987a105f623b41d080571a82296a02bc829229101563ae808906be427c77c83350d1601bc311806d08aa05b201fc29b28ca159a014cc3f007e00640148000807f30fc0018001003200443ae8089003a298403680e90cb216a422b8823146a3504018822d1dfe080484f4031806202f4b6986232c2247440e6962880731e84619403597861d6c5af402d96e61d6c5eb40278f32009a014c3c1003b1d74044889511fa026200cc011059e0064014401b8fbe0b6200cc011059e00640838821146a350498780030032041c00882cf104228d46a088591ee20eac6c48f55003a00ac97d86350c6e2eac5da8b5b00360f145788211042a1fdc21b88cf11121c4c05480af079a4d7459e4029803200444108a35020e36246a088591ee20ecc5da86e703ed007600c808e80372ee497f8bb48033211461f8019108a069c3be8011059e208451a8a3b146635044b38d1d154a2f046138bd717fa14c41d9930f0af21e9c24d801b0dd210dc23591b90c0a10a200dc6370c6a1f2402e8028803321140d3801100320b3c00d803f17d5006e5d58bad1d822ed200cc845034e1df4008801b29320b3c4108a35146628fc6a0896718d222f45528bc1184e2dcc5d4930f07661e9c00c82fb200624cc1cf92b3047a0a1200dc845034e004400082cf104228d46a0801b1782372460d401b80061f5c2e78039254a119c3d68293091e0c9c14684b3003900460008011005a012400d81ab005500b6008802d020e199c4108a351a8254ba016c845003730fc008c001005a1d9c01685650002006c008879900aa3cc41c588231f8628d41d58035002e000c3b287c7099e3ce201ac0110f3200d44118a351a82215c93b81a680ab00443cc803500aa208c51a8d4124ee215a02ac003005a159400d8035000200442f880550f32023c3e3875f03da038c3298fc30756068c77f803080ab1e643d5805524ee015a02ac0030f5a038c0f687ab0f32100400087f90ca61a2c34386e3100e0b8c94f92de8023000401680510782004200bcd41020e4c3c02a4011800200444118a3318d2006c01682eb002d0046000802d00a21d94008808f0113574c0014011800600b42f880011dee014401a85650eca023c6e18ef9213e1d7c0368433045a00440e980890c4a208c51a8d111a82163c42d83b31759022600181ed01b21b6c04482ef101a1f8c7898163029e0c640d14089811a022430040118ff21a2c34387e32d860042047c10700f751547e140518aca1d943eb8611203a0144b07851c80f318c4b3f4061800648941a4806c806b0004016801b006a0f0403040598aca1d940248079101a1f8c04780590c4a015a02cc00300b208a403d83cc811f000c0f585e3244a0d2436d806d03920adc03dc3ab10b2292c6138d750cd101e600180e72ac64d42030c0030aca1d942f1864d254a0164a4b85a1084a08a41c5814b08b215dc8e1868b05625ac201ac0030aca1d9401a861106ca0ac41578576806b000c2f192a50f59006e001802d0aca00043b2835b003601847988823146a34446a08035088a574c6e184cf006e460403684ef00de074c93b88570f323be4219858f17d501be1af868b055900d6000802d104628d46a08035003615943b287d7203a3b9c0d3927710ae1e6430880510a3901860018001005a15943b285f106fa00dc572808903d659540868f7f029e1b6c06c86250906) (ReplayFast.packedGroup 6 0x1e0048821146a350400a800f16aa1c5461c8c31154a16b451d8a0713023444000838f065a3f7c318857104ce4bec51380c513e6246c02c899116e6001c0fd951f03fe4d6424f4025875602fc052401f918e0eaca5380a480132fac0048015104228cc68e8c691476281c007801f17fa2a946188b5516e630e45d493c7048a09b4a3f80970361007e1968005001200544108a3b140e379c6a7800f154a30c45aa8b7318722ff465e801f183602145eb84730b7201fa00fc8211476281c65e93c7147e22f4000838f03c609f40dc801f008611cc0c185b90901007e00f867b07e602a200fca3d13d635d479688e0801300544108a3d13d6360451d8a07146a3504002800f000200245f580111e620e2c00f8039023e44d401240398b9e01ec01c401f80d6007c02e4009802a2fac002800f00023f7c01e80850b9e002201ec00f104228f46c091351e6227ac51d8a07146a3504002811f004b30c45aa8b731872306c04a8bd68013119c03d80090f8e00e432d801f00ea48340534005800221240ed8001109230fc00a8005103e28d46a08a2324ee0042002c015020e003ca67882125f628d46c48d4110b2062c0088635000a00941e28b73184e2d545eb8bfd18723f642bc92ff086e1c4c10a812912ea16ba012c025002a041c00794cf25f6208451a8d890c4a173c01e85a0800b009400a800f299e208451a8d891e62001405a803d88663f62012c015020e003ca6792fb007a0042002c00110920054083800f00220014a67927714510016008801527ca041c0078001071e1614a678c27104a28a47e18cdd146a28ec31a863707560f1410880251b12283c50387f700961c244c680bf16e630c45aa8c39042a4f1c467818904ca0014057935d088d02ae3188010815338dc240400f8002212461f80011092003a001cca30005029e5438002814b03e400140a1a77a000a04fc0d70005027619380028133058400140939dfe000a047cf390005020e0418002811b4e24001407ba54a000a006c00d2b5d01e630f800280eb43f40014071a8ae000a032d3bb000501868fb800280bb47fc001405ba34a000a02cc00d12250156555800280a703a4001405181ce000a025c329000500fe192800280530c74001401f845e000a00cc2290005005e116800280270df4001400f83b6000c0008013024a005c552802d16e60da45eb8821001e004400f8beb0592012c5d48bfd047600a4618400f8002004c00b802d06d2208451a8d41183600643ae8089001e00fa00cc003002e2f5c009802d06d2208451a8b73154a04946188019175208ec5fe801111b2035c5f54019800630c400b8bd718360004009802d06d220845198d1d032a1ee40288aaf026e0062028c00306fa0da45f5836d1a8a0eac1928323017e086c2814029800600a43ae95d301ce29848fb86988053000c3ae837d032a47143dc80290669012e00185db01ce4eec0e8845f2351006600181951f52195418f40178026000400b8c4d005e04947ef8aa517d6078441140178006370c0ca401383b604940008017059e004c5528beb003e3f7a009c003002e0b3c00c8c4d104228d46a080130002012ca4b404180061934a4b4019802e004c00880d3184e2f5c5f585710c6205d200bc1250022006455286c7002d00660018019002617c407380410006039c00c8c4d002601dc912930500a2041c02c4041989a0004b378a351a82012c2d240198022004c092800100824cac00c800327123ea415a83d100c1011e5af875717bd010602080028027004400982cf0002207c51a8d41007a0cfa009c125000212745528c270d8e2dcc3348369183628d451d8a3d040e36246888d411302353c4f580471fbe014c3158bfd057e492c05685790026184c2918170808f306c1038aa506da2fac1a3924b00b61c5403a87c9118626bc0238707042a22d477e40538006039c8d6804b8c4a0cfa020c765006e00a61fb965480332a9400bc01f17d50056426800080233f7c000c001299e000409e800d000201041a98011002e313402e9331003200ac014804b00e2005406a87df00aa5a34525846913920c840c9404b802200040208353002e313402e9331005600640bd81250dde007a014c003000201040bd8017189a0064008802b06a61dac6e191a52ba6014c1d58065118e292c4e4806f009600a2037d181139a0c12014c00100820d4c0088017189a0174998802b005248dc3a880f125da2d92032c00300020d4c00b876b1b86574c02983ab00820044015801902f618c46a2405da1d6000a020c00d0006000400c8c4d002e0044084802f27123ea41648aaf002a2b74117836f0756092468085d303ce07e438c809c802f004401580010032005c020817b0c6209740558a4a802f0044422800100320d4c00b8a3500ba0b3c40f405d800201040bd8011108a0dc4626801900560d4c41a8747265600dc8c083fd060901060018001002221141b88c4d003200ac1a980e72712034c55582291d7a07641d3834d14964cc407889c925da064a01cc5cf264500a61bb8b6880330ddc08e401186d20002005c7df1bd61adc1fe834107d500060088f9b002200a401c825700320004005872b047201043ef968d0eba094c12b802b0af23b9c08e8e7d146634741bf888b019a089201cc019002200a41298001104628cc68e8f9b0056))) (q (q (ReplayFast.packedGroup 6 0xac1c4808508c6003c20e86ad109214640f7832f1a821f443e780430ea60ecc2bc86ed025a289c42f83030602189401084330b52014c3e387210006029c01492370106158c57190f10d2a02ea010c00108e615e42578995133e347409f8e330b06181448b401f8002005c007841d108a0e1400f80010056100c1c484c9025a14fc1ff800500121d3431885790dda0ecc42f8a4b149a29144fc8a0512760a9c4b5849b15e23a149e383030389007e002800100220efc1c280170056003c20e8579001a1ab41c4884509921bb409688490a320ecc00f885f149629345228a511a8227e4502893b1422126c09f830302e614fc3a682a7065e2bc49e384630866219c2f185a7087602fc0ac81dd0319007e0008005002e21144248519001a00441df83850056003c20e85790d5a04b426483890c4a18dc31a853f0e9a007c231832f1b12289c97f8af1060610dc094401f802e003444580448023000400280170056003c20e8579001a0e2442284c90dda04b406988490c0e146452283b310be189403b400f8002001400b800d11160e2442284c90dda04b4015868f109214641d9800f080621642b88631149629345228a51137a23e44938a1112d6181cad180f30a7e0efc2318c5b0c960dd4021875300420e5406284350022056ca618614802300240b986ed022a1f143e88b1904e5003e0078017001a222c424868f010a00e42e78011009e019c3dd85c52a2a10ba007c0050002005c006888b109214641d9868f0712211426486ed025a00ac1c2801f080621642b88631148a181cad180f3001d007e0008017001a212428c8389108a13243768d3101e200440618463009e1d2c2608ad9007632544414011802e0034445868f0b9e01ec14e884900a21a5c070804d05ae01c404080b2801b00040028017108a04b4264802b0712142c315800d0df2004420e86170af24d7c4e389e70a66118c00c802f0806008c8e78ecb2d16292c27089bd09fe38ba00cc0010c2e0e8c28540118002005c015850b108a132409680190002001400b8845025a00ac1c484c9003e008c5268a1102e6294445e8a4f13d629144b58965080615c4006850b0c561bb442480fb0a3214fc1df83b306ea18e452481e3094220ec1748010803f000400b800d0056027c00f83be804b0014ac08f78803f000400280090a16078c0d78017005618ac1c4884509921bb409688490a3214fc7bc83b3149a29145288a1112ca25ac45e8173223618e452481ad10c60ba400888190272233a008c0090002004400f84e1080a05640c683a5018209da00fc619073a1e3a008c00106060c041cd858309c21862006c001002e2114096850b0056132400c8001000a005c422812d07120e1428580110806119423184c90dda212428c801f0066107430b800c803f00040028009002e21140968389070a142c008840308ca00ac2b884c90c56215c5268a1102e6293c4f58a4b137a1bb41df81e3049e049c2508589022a26b43e88840802300040088017108a132409680010a1600ac00cc8490002001400484c1071218ac42b8a4d142205cc522896b12ca1bb428c807d0c0e0ecc1f291cd073e056413d828104fe057a008c0050012000400b8845025a00ac1c484c90a1618ac42b8a4d142205cc522896b070a1bb442485190022107430b81230af2267446884e10936056c0ae87d10b05004600080050012005c42288490a320ecc196812d00560e24264850b0c56215c5268a1102e6294445e8a4512d6259452588f913f20e142d6853f0022563c1df83750c7229240d6886304d223c457940178002136a00ac1f30009004600080050a7e018c05085e10c4a46aa007c00105cd00260008506800b0de4000c0011092076c0028747001e005400494cf104628d46888d41002218c401388568013002400c8be48013005c012800f00120d9c4118a351a22350400f8010804b006401a8004802f00143a38015004a02246e1806d00020184004800f07161dd40474009800a0004424802d001e00540128019299e00040048823146a35047ef80050e8e02246e180372302018403683f702ca024400b89f70132082c7c78079096a12dc3cc860d004500660008025002a0014024884900590056002800f002a006402394cf0156290a00cc005059e199c0078f31004a1d1c000803d0716012c2f18565016a1fa422c806100ba00fc02980830032109201ec00f299e005400282cf0cce3cc4012804b0bc6121c01e80688097004400794cf002a0014521862b033100f63128a42804b0004424800509a230c2003c05301150016000884903b6001400794ce800b30fc0128011104200140038a351a222fac31892fb0c961e648f34025800a001c61f8049001e00043ae8a61004a0224030806d00a6024c025821116aa2dcc5eb93590472413c3a187e31f1205947c34025801e00043ae8a6101120e2c030806d00a600fa004c75d0fae11148c486bb0e79001e61f80150012003c0038821146a34440a48a331a3a28ec5038d4118622d5461c8bfd0e2a32f4012803d24da0042012d3c716e5001e0048821147e22f451e8d811476281c51a8a0f1a82003c00a8aa518622d5461c86ed0e2a001c5d495972532009401e87cf1a0e3e74295847515f61e2a01ec84110ce27cc97d8fc30c8620da012c00f03ae0fb40398025081d) (ReplayFast.packedGroup 5 0x383c08b401180020d5c0d4400f8002098a006c5f50a3201f492885f8800f0004001800d0eba01245308089000e01b40088039244a10740078579002e1f7c395884911165a3428c800b09824d4403d85a9077e572c2ce86712a29003e00680030eba0224008922514c201b400380490082003c00a85a908ae00c41c5805a802300140008003001a29843ae808900da001c285801700561f7c02b872b0c565a3423480110982007c04f88490039007e00080050a16107430b8fad1f6100761df80250a310046000800508d2142c31580490f362b7420e86170af24d7c4e389e70b66004435c80f1002649ea00ac003051e0032007c003001a01247ef801c801b0004001800d077e005c01587df108a17d400784c1003e14fc1b180151092146403e83e5081610746988dff0396046a00ac00500020054015401f8002003c2608017108a17d400187df005600341df8ad9003e212428c807d07ca102c20e816f0b9e34c46ff95550139007e0028001001e0034260801700560efc00ac1f10a15003e0008009000a005c015800f083a15e40068845109214642fa812d09920efc1c280030bf2292c5268a45149e29444fc88f9124e2664508896b13d604fc008853f0ece0dd4153846300861d641c8870b15e20e4c10a843311ae007c07a8889025218dc00a861507ce0c6a00fc00906ea04d409981dd017e04542d482c30c4a101430c401180020014285862b0031003e0008005002e21144248519001a0ecc196812d00560efc00185ad00362bdc28581d90a7e118c31581e31496294476a88f9117a0f3a006c017109200040028009002e21142fa812d00560e1400185190766003410b80d308c6130403e83e50a7e0d743ac800f083a20bc2bc823d21be24ec90e821d12d2292c282843711ae0e82007c5e70d1e028403285c50cb65bba006c0050002005c42285f5025a132401583850006142c0ec862b149627e429f800d00fa07a477b806508c610cc02f400d800200140288385011a004c02a821115ca1d1c97f400380020e2400b802b108a1324096800f083a000c00683bf07fe00140048001080618c42bc86ed0766216462d8a4b149a291452880cb018a26f44e4893b14221cd409f8cdf06021f44457858304f613843c7400d8002005c015800f083a15e41c4884509920034260853f01460ffa006c001000a04940018403003e005c015800f083a15e4006888b0712211426486ed025a212428c81030a7e0ecc231875310b2292c6a081011275000e00080030982003400f808508c6005c015800f083a15e41c48011041e0efa001c001000a003400b801f0a7e211426480d3077e)) (q (ReplayFast.packedGroup 3 0x2a003c0050002003400384030006142c1ab863b025a215c52589c9002e1f7cb4684690012107430b91968013000400280090006005c00687df2d1a001c201802b0ae21cac1ab812d0a1618ec42b8a51117a29144b28a4b137a132473d8463072a212429f864b04ce14642198435017e0ecc77c87c70f3613041ae807d07ca473498681fc801b001400080070806003c2b88011002e2114424800c8023001400080070806003c3188011002617b4494864a802700440078015000a00040018007080618c442b8a4f13d609640018019002e004c03740158002000c3b2800f000e31e41ad8489077e27dc04d8671010e) (q (ReplayFast.packedGroup 1 0x3ba001c0050002000c006801700ae1cac42482390a320ecc42c8a4b12ba001c260835d1ed5001e00180170fbe0034b4680070ece222c395875d0036) (ReplayFast.packedGroup 0 0x30002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h63 h64 h84 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2896,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z808 1),Z3784,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1582 u96 96),Z4133,(R Z1582 u96 96),(R Z1582 u96 96)⟩,Z2276⟩,⟨⟨(R u71 Z303 71),Z3291,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3919,Z1022,Z1022⟩,Z1774,(R Z2406 u63 63)⟩,⟨⟨Z495,Z3441,Z495,Z495⟩,⟨(R u57 Z1234 57),Z3986,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1920 6),Z2551⟩,⟨⟨(R u6 Z644 6),Z3620,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1411,Z4055,Z1411,Z1411⟩,(R u57 Z2083 57),Z2704⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3825,Z863,Z863⟩,⟨(R u1 Z1653 1),(R Z4149 u56 56),(R u1 Z1653 1),(R u1 Z1653 1)⟩,(R u125 Z2318 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3318,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3935,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,Z2429⟩,⟨⟨Z525,Z3501,Z525,Z525⟩,⟨(R Z1316 u89 89),Z4004,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1958,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3661,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1451 u61 61),Z4072,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2164 u105 105) u122 122),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,Z3866,Z903,Z903⟩,⟨Z1705,Z4165,Z1705,Z1705⟩,Z2345⟩,⟨⟨Z422,Z3351,Z422,Z422⟩,⟨(R u7 Z1118 7),Z3952,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1835,Z2462⟩,⟨⟨Z560,Z3546,Z560,Z560⟩,⟨Z1353,Z4021,Z1353,Z1353⟩,(R u71 Z1997 71),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3713,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1493 32),(R Z4089 u63 63),(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2205,Z2796⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3184 u58 58) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z954,Z3901,Z954,Z954⟩,Z1741,Z2369⟩,⟨⟨Z457,Z3390,Z457,Z457⟩,⟨(R u71 Z1156 71),Z3970,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2486⟩,⟨⟨(R Z602 u5 5),Z3578,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u32 Z1382 32),(R Z4038 u84 84),(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2049,Z2676⟩,⟨⟨(R u32 Z755 32),Z3752,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R Z1533 u96 96),Z4117,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2259,Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3791,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u32 Z1601 32),Z4137,(R u32 Z1601 32),(R u32 Z1601 32)⟩,Z2281⟩,⟨⟨(R u71 Z311 71),Z3296,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3923,Z1037,Z1037⟩,Z1780,Z2411⟩,⟨⟨Z503,Z3458,Z503,Z503⟩,⟨Z1274,Z3992,Z1274,Z1274⟩,(R u6 Z1925 6),(R Z2562 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1425 u84 84),(R Z4059 u56 56),(R Z1425 u84 84),(R Z1425 u84 84)⟩,Z2124,Z2719⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3095,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3837,Z876,Z876⟩,⟨Z1661,Z4153,Z1661,Z1661⟩,Z2331⟩,⟨⟨(R u1 Z376 1),Z3322,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z3940,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1820 u44 44),Z2433⟩,⟨⟨Z529,Z3512,Z529,Z529⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4008 u56 56),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1968 7),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3677,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1475 u89 89),(R Z4076 u63 63),(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2168 u105 105) u122 122),(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z164,(R u125 (R u121 Z3144 121) 125),Z164,Z164⟩,⟨Z916,Z3875,Z916,Z916⟩,Z1716,Z2353⟩,⟨⟨Z433,Z3359,Z433,Z433⟩,⟨(R u7 Z1127 7),Z3958,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1841,Z2467⟩,⟨⟨Z572,Z3559,Z572,Z572⟩,⟨(R (R Z1370 u89 89) u123 123),Z4025,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2003 71),Z2649⟩,⟨⟨(R u71 Z727 71),Z3719,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1499,Z4105,Z1499,Z1499⟩,(R (R Z2220 u105 105) u123 123),Z2803⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 Z3194 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,(R Z3905 u84 84),Z963,Z963⟩,Z1746,Z2377⟩,⟨⟨Z466,Z3417,Z466,Z466⟩,⟨(R u32 Z1174 32),Z3974,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1883,(R u57 Z2496 57)⟩,⟨⟨Z612,Z3593,Z612,Z612⟩,⟨(R u32 Z1386 32),(R Z4042 u84 84),(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2060,Z2684⟩,⟨⟨Z769,Z3760,Z769,Z769⟩,⟨(R u32 Z1537 32),Z4121,(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2263,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2910,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3806,Z845,Z845⟩,⟨(R (R u32 Z1611 32) u64 64),Z4141,(R (R u32 Z1611 32) u64 64),(R (R u32 Z1611 32) u64 64)⟩,Z2294⟩,⟨⟨Z315,Z3304,Z315,Z315⟩,⟨(R Z1053 u69 69),Z3927,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1789,Z2415⟩,⟨⟨Z510,Z3472,Z510,Z510⟩,⟨(R Z1292 u58 58),Z3996,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1940 70),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3642,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1429,Z4063,Z1429,Z1429⟩,(R (R Z2140 u44 44) u58 58),(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z88,(R (R Z3099 u122 122) u123 123),Z88,Z88⟩,⟨(R Z892 u84 84),Z3854,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨(R (R Z1687 u105 105) u113 113),(R Z4157 u63 63),(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2335⟩,⟨⟨(R u1 Z385 1),Z3327,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z3944,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1824 u44 44),Z2444⟩,⟨⟨(R Z550 u44 44),Z3521,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1333,Z4012,Z1333,Z1333⟩,(R u7 Z1976 7),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3691,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1484 32),Z4081,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R (R Z2191 u44 44) u59 59),Z2784⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 Z3155 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3879,Z935,Z935⟩,Z1722,Z2358⟩,⟨⟨Z442,Z3376,Z442,Z442⟩,⟨(R u71 Z1142 71),Z3962,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1849,Z2474⟩,⟨⟨Z577,Z3566,Z577,Z577⟩,⟨(R (R Z1374 u89 89) u123 123),Z4029,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2013,Z2656⟩,⟨⟨Z735,Z3733,Z735,Z735⟩,⟨Z1513,(R Z4109 u56 56),Z1513,Z1513⟩,Z2251,Z2819⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 Z3239 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z975,Z3909,Z975,Z975⟩,Z1752,Z2382⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨(R (R Z1214 u84 84) u96 96),(R Z3978 u63 63),(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R Z1902 u69 69),(R u57 Z2503 57)⟩,⟨⟨(R Z627 u69 69),Z3611,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1390,(R Z4046 u84 84),Z1390,Z1390⟩,(R u57 Z2070 57),Z2694⟩,⟨⟨(R Z789 u96 96),Z3773,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨Z1546,Z4125,Z1546,Z1546⟩,Z2267,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2928 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3820,Z854,Z854⟩,⟨(R u1 Z1644 1),Z4145,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3314 u96 96),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),(R Z3931 u56 56),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1797,Z2420⟩,⟨⟨Z519,Z3488,Z519,Z519⟩,⟨Z1306,Z4000,Z1306,Z1306⟩,(R u70 Z1947 70),Z2586⟩,⟨⟨(R u70 Z673 70),Z3654,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1439,Z4068,Z1439,Z1439⟩,Z2154,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3861,Z898,Z898⟩,⟨Z1698,(R Z4161 u63 63),Z1698,Z1698⟩,Z2340⟩,⟨⟨(R u65 Z399 65),Z3335,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z3948,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z554,Z3539,Z554,Z554⟩,⟨(R Z1344 u59 59),Z4016,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1988 71),Z2630⟩,⟨⟨(R u7 Z706 7),Z3707,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1488,Z4085,Z1488,Z1488⟩,(R (R Z2195 u44 44) u59 59),Z2791⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z945 u84 84),Z3897,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1730,Z2362⟩,⟨⟨Z450,Z3384,Z450,Z450⟩,⟨(R u71 Z1150 71),Z3966,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1857,Z2482⟩,⟨⟨Z590,Z3572,Z590,Z590⟩,⟨Z1378,(R Z4033 u84 84),Z1378,Z1378⟩,(R Z2035 u56 56),Z2663⟩,⟨⟨Z746,Z3742,Z746,Z746⟩,⟨(R Z1528 u96 96),Z4113,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2255,Z2834⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u125 Z3251 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1011,Z3915,Z1011,Z1011⟩,Z1763,Z2387⟩,⟨⟨Z481,Z3434,Z481,Z481⟩,⟨(R u57 Z1226 57),(R Z3982 u84 84),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1909 6),Z2541⟩,⟨⟨Z633,Z3616,Z633,Z633⟩,⟨(R u32 Z1394 32),Z4051,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2076 57),(R Z2698 u84 84)⟩,⟨⟨(R u1 Z798 1),Z3778,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1573,Z4129,Z1573,Z1573⟩,Z2272,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2897,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z809 1),Z3786,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1583 u96 96),Z4134,(R Z1583 u96 96),(R Z1583 u96 96)⟩,Z2277⟩,⟨⟨(R u71 Z308 71),Z3292,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3920,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1775,(R Z2408 u63 63)⟩,⟨⟨Z496,Z3445,Z496,Z496⟩,⟨(R u57 Z1235 57),Z3987,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1921 6),Z2553⟩,⟨⟨(R u6 Z647 6),Z3623,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1417,Z4056,Z1417,Z1417⟩,Z2086,Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3830,Z868,Z868⟩,⟨(R u1 Z1655 1),Z4150,(R u1 Z1655 1),(R u1 Z1655 1)⟩,(R Z2324 u105 105)⟩,⟨⟨Z368,Z3319,Z368,Z368⟩,⟨(R u6 Z1076 6),Z3936,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,Z2430⟩,⟨⟨Z526,Z3508,Z526,Z526⟩,⟨(R (R Z1317 u89 89) u122 122),Z4005,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨Z682,Z3665,Z682,Z682⟩,⟨(R Z1452 u61 61),(R Z4073 u56 56),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2165 u105 105),Z2762⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3138 121) 125),Z161,Z161⟩,⟨Z905,Z3868,Z905,Z905⟩,⟨Z1707,(R Z4166 u63 63),Z1707,Z1707⟩,Z2346⟩,⟨⟨Z424,Z3352,Z424,Z424⟩,⟨(R u7 Z1120 7),Z3955,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1836,Z2463⟩,⟨⟨Z566,Z3550,Z566,Z566⟩,⟨Z1354,Z4022,Z1354,Z1354⟩,(R u71 Z1999 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3715,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1494 32),Z4102,(R u32 Z1494 32),(R u32 Z1494 32)⟩,Z2214,Z2797⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 Z3186 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z955,Z3902,Z955,Z955⟩,Z1742,Z2371⟩,⟨⟨Z459,Z3408,Z459,Z459⟩,⟨Z1158,(R Z3971 u56 56),Z1158,Z1158⟩,(R Z1874 u5 5),Z2487⟩,⟨⟨Z607,Z3579,Z607,Z607⟩,⟨Z1383,(R Z4039 u84 84),Z1383,Z1383⟩,Z2051,Z2678⟩,⟨⟨(R u32 Z758 32),Z3756,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1534,Z4118,Z1534,Z1534⟩,Z2260,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2907,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3792,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u32 Z1608 32),Z4138,(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2283⟩,⟨⟨(R u71 Z312 71),Z3298,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3924,Z1041,Z1041⟩,Z1783,Z2412⟩,⟨⟨Z504,Z3467,Z504,Z504⟩,⟨Z1275,Z3993,Z1275,Z1275⟩,Z1926,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3633,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1426 u84 84) u96 96),Z4060,(R (R Z1426 u84 84) u96 96),(R (R Z1426 u84 84) u96 96)⟩,Z2126,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3839,Z878,Z878⟩,⟨(R u65 Z1670 65),(R Z4154 u56 56),(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2332⟩,⟨⟨(R u1 Z377 1),Z3323,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z3941,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1821 u44 44),Z2434⟩,⟨⟨Z532,Z3514,Z532,Z532⟩,⟨(R Z1321 u122 122),Z4009,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1971 7),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3680,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1481,Z4078,Z1481,Z1481⟩,(R Z2169 u122 122),Z2780⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u125 (R u121 Z3148 121) 125),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z919,Z3876,Z919,Z919⟩,Z1718,Z2354⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨(R u7 Z1129 7),Z3959,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1846,Z2469⟩,⟨⟨Z574,Z3560,Z574,Z574⟩,⟨(R (R Z1371 u89 89) u123 123),Z4026,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2004 71),Z2650⟩,⟨⟨(R u71 Z729 71),Z3721,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1500,Z4106,Z1500,Z1500⟩,(R Z2221 u123 123),Z2804⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3198,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z964,(R Z3906 u84 84),Z964,Z964⟩,Z1748,Z2379⟩,⟨⟨Z468,Z3420,Z468,Z468⟩,⟨(R Z1186 u56 56),Z3975,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1889,(R u57 Z2497 57)⟩,⟨⟨Z613,Z3596,Z613,Z613⟩,⟨(R u32 Z1387 32),(R Z4043 u84 84),(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2061,Z2685⟩,⟨⟨Z772,Z3762,Z772,Z772⟩,⟨(R u32 Z1539 32),(R Z4122 u63 63),(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2264,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2911,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z3816,Z847,Z847⟩,⟨(R (R u32 Z1612 32) u64 64),Z4142,(R (R u32 Z1612 32) u64 64),(R (R u32 Z1612 32) u64 64)⟩,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3307,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z3928,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1794,Z2416⟩,⟨⟨Z512,Z3477,Z512,Z512⟩,⟨(R Z1293 u58 58),Z3997,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1941 70),Z2579⟩,⟨⟨(R u70 Z667 70),Z3651,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1431,Z4065,Z1431,Z1431⟩,(R (R Z2141 u44 44) u58 58),(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z894 u84 84),Z3858,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨Z1693,(R Z4158 u56 56),Z1693,Z1693⟩,Z2336⟩,⟨⟨(R u1 Z386 1),Z3328,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),(R Z3945 u84 84),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1825 u44 44),Z2450⟩,⟨⟨(R Z551 u44 44),Z3524,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1336,(R Z4013 u63 63),Z1336,Z1336⟩,(R u7 Z1977 7),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3692,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1485 32),Z4082,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R Z2192 u44 44),Z2785⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3158,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3881,Z937,Z937⟩,Z1724,Z2359⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨(R u71 Z1144 71),Z3963,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1850,Z2475⟩,⟨⟨Z578,Z3568,Z578,Z578⟩,⟨Z1375,Z4030,Z1375,Z1375⟩,Z2016,Z2657⟩,⟨⟨Z739,Z3735,Z739,Z739⟩,⟨Z1514,Z4110,Z1514,Z1514⟩,Z2252,(R (R Z2830 u56 56) u63 63)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 Z3240 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z976,Z3910,Z976,Z976⟩,Z1754,Z2383⟩,⟨⟨Z477,Z3427,Z477,Z477⟩,⟨(R u57 Z1220 57),Z3979,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1903 u69 69),(R u57 Z2505 57)⟩,⟨⟨(R Z628 u69 69),Z3613,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1391,(R (R Z4047 u63 63) u84 84),Z1391,Z1391⟩,(R u57 Z2072 57),(R Z2695 u84 84)⟩,⟨⟨(R Z791 u96 96),Z3774,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨(R Z1560 u63 63),Z4126,(R Z1560 u63 63),(R Z1560 u63 63)⟩,Z2268,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z856,Z3821,Z856,Z856⟩,⟨(R u1 Z1647 1),(R Z4146 u63 63),(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3315 u96 96),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),(R Z3932 u56 56),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1798,Z2421⟩,⟨⟨Z521,Z3491,Z521,Z521⟩,⟨Z1307,Z4001,Z1307,Z1307⟩,(R u70 Z1949 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3656,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1440,Z4069,Z1440,Z1440⟩,Z2156,Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,Z3862,Z899,Z899⟩,⟨Z1699,(R Z4162 u56 56),Z1699,Z1699⟩,Z2341⟩,⟨⟨(R u65 Z405 65),Z3337,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z3949,Z1105,Z1105⟩,Z1829,(R Z2459 u64 64)⟩,⟨⟨Z556,Z3542,Z556,Z556⟩,⟨(R Z1345 u59 59),Z4017,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1991 71),Z2639⟩,⟨⟨Z709,Z3708,Z709,Z709⟩,⟨Z1490,(R Z4086 u56 56),Z1490,Z1490⟩,(R Z2196 u59 59),Z2792⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z947 u84 84),Z3898,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1731,Z2366⟩,⟨⟨Z451,Z3385,Z451,Z451⟩,⟨(R u71 Z1152 71),Z3967,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1860,Z2483⟩,⟨⟨Z596,Z3574,Z596,Z596⟩,⟨Z1379,(R Z4034 u84 84),Z1379,Z1379⟩,Z2042,Z2667⟩,⟨⟨(R u32 Z749 32),Z3746,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R Z1529 u96 96),Z4114,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2256,Z2835⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 Z3252 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3916,Z1013,Z1013⟩,Z1768,Z2389⟩,⟨⟨Z484,Z3436,Z484,Z484⟩,⟨(R u57 Z1229 57),Z3983,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1912 6),Z2545⟩,⟨⟨(R u6 Z638 6),Z3617,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1395,Z4052,Z1395,Z1395⟩,(R u57 Z2078 57),(R Z2699 u84 84)⟩,⟨⟨(R u1 Z800 1),Z3780,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1578,Z4130,Z1578,Z1578⟩,Z2273,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2899,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3787,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1584 u96 96),Z4135,(R Z1584 u96 96),(R Z1584 u96 96)⟩,Z2278⟩,⟨⟨(R u71 Z309 71),Z3293,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3921,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1777,Z2409⟩,⟨⟨Z500,Z3446,Z500,Z500⟩,⟨Z1237,Z3988,Z1237,Z1237⟩,(R u6 Z1923 6),Z2557⟩,⟨⟨(R u6 Z648 6),Z3627,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1422 u84 84) u96 96),Z4057,(R (R Z1422 u84 84) u96 96),(R (R Z1422 u84 84) u96 96)⟩,Z2117,Z2707⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z870,Z3833,Z870,Z870⟩,⟨(R u1 Z1656 1),Z4151,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2329⟩,⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),(R Z3937 u63 63),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1811,Z2431⟩,⟨⟨Z527,Z3509,Z527,Z527⟩,⟨(R (R Z1318 u89 89) u122 122),Z4006,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2594⟩,⟨⟨Z686,Z3668,Z686,Z686⟩,⟨(R Z1453 u61 61),Z4074,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2166 u105 105) u122 122),Z2770⟩⟩,⟨⟨⟨Z162,(R u125 (R u121 Z3142 121) 125),Z162,Z162⟩,⟨Z907,Z3873,Z907,Z907⟩,⟨Z1710,(R Z4167 u63 63),Z1710,Z1710⟩,Z2348⟩,⟨⟨Z425,Z3353,Z425,Z425⟩,⟨(R u7 Z1124 7),Z3956,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1837,Z2464⟩,⟨⟨Z569,Z3553,Z569,Z569⟩,⟨Z1356,Z4023,Z1356,Z1356⟩,(R u71 Z2000 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3716,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1496 32),Z4103,(R u32 Z1496 32),(R u32 Z1496 32)⟩,(R (R Z2217 u105 105) u123 123),Z2800⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 Z3192 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z957,Z3903,Z957,Z957⟩,Z1744,Z2372⟩,⟨⟨Z460,Z3412,Z460,Z460⟩,⟨Z1163,(R Z3972 u56 56),Z1163,Z1163⟩,(R Z1875 u5 5),(R u57 Z2490 57)⟩,⟨⟨Z609,Z3589,Z609,Z609⟩,⟨Z1384,(R Z4040 u84 84),Z1384,Z1384⟩,Z2054,Z2679⟩,⟨⟨Z761,Z3758,Z761,Z761⟩,⟨(R u32 Z1535 32),(R Z4119 u56 56),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2261,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2908,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3801,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R u32 Z1609 32) u64 64),(R Z4139 u63 63),(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩,Z2285⟩,⟨⟨(R u71 Z313 71),Z3301,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3925,Z1043,Z1043⟩,Z1784,Z2413⟩,⟨⟨Z506,Z3470,Z506,Z506⟩,⟨Z1277,Z3994,Z1277,Z1277⟩,(R u70 Z1935 70),(R Z2565 u58 58)⟩,⟨⟨Z656,Z3635,Z656,Z656⟩,⟨(R (R Z1427 u84 84) u96 96),Z4061,(R (R Z1427 u84 84) u96 96),(R (R Z1427 u84 84) u96 96)⟩,Z2135,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3097,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3840,Z880,Z880⟩,⟨(R u65 Z1673 65),Z4155,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2333⟩,⟨⟨(R u1 Z379 1),Z3324,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z3942,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1822,Z2435⟩,⟨⟨Z538,Z3515,Z538,Z538⟩,⟨Z1322,Z4010,Z1322,Z1322⟩,(R u7 Z1973 7),Z2617⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u32 Z1482 32),Z4079,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2170,Z2782⟩⟩,⟨⟨⟨Z189,(R u125 (R u121 Z3149 121) 125),Z189,Z189⟩,⟨Z921,Z3877,Z921,Z921⟩,Z1720,Z2356⟩,⟨⟨Z437,Z3373,Z437,Z437⟩,⟨(R u7 Z1130 7),Z3960,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,Z2472⟩,⟨⟨Z575,Z3563,Z575,Z575⟩,⟨(R (R Z1372 u89 89) u123 123),Z4027,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2005,Z2651⟩,⟨⟨(R u71 Z730 71),Z3722,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1506,Z4107,Z1506,Z1506⟩,(R (R Z2222 u105 105) u123 123),Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3200,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z972,Z3907,Z972,Z972⟩,Z1749,Z2380⟩,⟨⟨Z469,Z3422,Z469,Z469⟩,⟨Z1193,Z3976,Z1193,Z1193⟩,(R Z1900 u69 69),(R u57 Z2499 57)⟩,⟨⟨Z618,Z3602,Z618,Z618⟩,⟨(R u32 Z1388 32),(R (R Z4044 u56 56) u84 84),(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2063,Z2687⟩,⟨⟨Z778,Z3763,Z778,Z778⟩,⟨(R u32 Z1540 32),Z4123,(R u32 Z1540 32),(R u32 Z1540 32)⟩,Z2265,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2926 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z849,Z3817,Z849,Z849⟩,⟨(R (R u32 Z1613 32) u64 64),(R Z4143 u56 56),(R (R u32 Z1613 32) u64 64),(R (R u32 Z1613 32) u64 64)⟩,(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3312 u96 96),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z3929,Z1057,Z1057⟩,Z1795,Z2418⟩,⟨⟨Z513,Z3483,Z513,Z513⟩,⟨(R Z1294 u58 58),Z3998,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1944 70),Z2580⟩,⟨⟨(R u70 Z668 70),Z3652,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1433,Z4066,Z1433,Z1433⟩,(R Z2142 u58 58),(R u125 Z2734 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z895 u84 84),Z3859,(R Z895 u84 84),(R Z895 u84 84)⟩,⟨Z1695,Z4159,Z1695,Z1695⟩,Z2337⟩,⟨⟨Z391,Z3331,Z391,Z391⟩,⟨(R u70 Z1100 70),(R Z3946 u84 84),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3528,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1339,(R Z4014 u63 63),Z1339,Z1339⟩,(R u7 Z1978 7),Z2626⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1486,Z4083,Z1486,Z1486⟩,(R (R Z2193 u44 44) u59 59),Z2786⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3178,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3895,Z939,Z939⟩,Z1725,Z2360⟩,⟨⟨Z446,Z3380,Z446,Z446⟩,⟨(R u71 Z1146 71),Z3964,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1851,Z2477⟩,⟨⟨Z579,Z3569,Z579,Z579⟩,⟨(R u32 Z1376 32),(R Z4031 u63 63),(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2022,Z2661⟩,⟨⟨(R u32 Z742 32),Z3737,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨Z1525,Z4111,Z1525,Z1525⟩,Z2253,(R (R Z2831 u56 56) u63 63)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 Z3241 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z977,Z3911,Z977,Z977⟩,Z1758,Z2384⟩,⟨⟨Z478,Z3432,Z478,Z478⟩,⟨(R u57 Z1223 57),Z3980,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1904 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R Z630 u69 69),Z3614,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u32 Z1392 32),Z4048,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u57 Z2074 57),(R Z2696 u84 84)⟩,⟨⟨Z792,Z3775,Z792,Z792⟩,⟨Z1571,Z4127,Z1571,Z1571⟩,Z2269,Z2886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3823,Z858,Z858⟩,⟨(R u1 Z1649 1),Z4147,(R u1 Z1649 1),(R u1 Z1649 1)⟩,(R u125 Z2305 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3316 u96 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),Z3933,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1799,Z2425⟩,⟨⟨Z522,Z3495,Z522,Z522⟩,⟨Z1309,Z4002,Z1309,Z1309⟩,(R u70 Z1950 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3658,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1442,Z4070,Z1442,Z1442⟩,Z2158,Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z900,Z3863,Z900,Z900⟩,⟨Z1701,(R Z4163 u56 56),Z1701,Z1701⟩,Z2342⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3339,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z3950,Z1110,Z1110⟩,Z1830,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z557,Z3543,Z557,Z557⟩,⟨(R Z1346 u59 59),Z4018,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1993 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3710,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1491,Z4087,Z1491,Z1491⟩,Z2201,Z2793⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3182 u61 61) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z949 u84 84),Z3899,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1733,Z2367⟩,⟨⟨Z453,Z3386,Z453,Z453⟩,⟨(R u71 Z1153 71),Z3968,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1863,Z2484⟩,⟨⟨Z599,Z3575,Z599,Z599⟩,⟨(R u32 Z1380 32),(R Z4036 u84 84),(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2043,Z2674⟩,⟨⟨(R u32 Z751 32),Z3749,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R Z1530 u96 96),Z4115,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2257,Z2836⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u125 Z3253 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1017,Z3917,Z1017,Z1017⟩,Z1769,Z2393⟩,⟨⟨Z490,Z3437,Z490,Z490⟩,⟨(R u57 Z1231 57),Z3984,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1915 6),Z2547⟩,⟨⟨(R u6 Z641 6),Z3618,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1404,Z4053,Z1404,Z1404⟩,(R u57 Z2080 57),Z2700⟩,⟨⟨(R u1 Z802 1),Z3782,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1579,(R Z4131 u63 63),Z1579,Z1579⟩,Z2274,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2900,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z814,Z3789,Z814,Z814⟩,⟨(R u32 Z1595 32),(R Z4136 u56 56),(R u32 Z1595 32),(R u32 Z1595 32)⟩,Z2280⟩,⟨⟨(R u71 Z310 71),Z3295,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z3922,Z1031,Z1031⟩,Z1778,Z2410⟩,⟨⟨Z501,Z3456,Z501,Z501⟩,⟨Z1269,Z3991,Z1269,Z1269⟩,(R u6 Z1924 6),Z2560⟩,⟨⟨(R u6 Z650 6),Z3629,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1423 u84 84) u96 96),Z4058,(R (R Z1423 u84 84) u96 96),(R (R Z1423 u84 84) u96 96)⟩,Z2122,Z2710⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z871,Z3835,Z871,Z871⟩,⟨(R u1 Z1659 1),(R Z4152 u63 63),(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2330⟩,⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1079,(R Z3938 u63 63),Z1079,Z1079⟩,Z1812,Z2432⟩,⟨⟨Z528,Z3510,Z528,Z528⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4007 u56 56),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1967 7),Z2613⟩,⟨⟨(R u7 Z688 7),Z3670,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u125 Z1458 125),Z4075,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R Z2167 u105 105) u122 122),Z2771⟩⟩,⟨⟨⟨Z163,(R u125 (R u121 Z3143 121) 125),Z163,Z163⟩,⟨Z913,Z3874,Z913,Z913⟩,Z1715,Z2351⟩,⟨⟨Z431,Z3355,Z431,Z431⟩,⟨(R u7 Z1126 7),Z3957,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1839,Z2466⟩,⟨⟨Z570,Z3557,Z570,Z570⟩,⟨Z1365,Z4024,Z1365,Z1365⟩,(R u71 Z2002 71),Z2647⟩,⟨⟨(R u71 Z726 71),Z3718,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u32 Z1497 32),Z4104,(R u32 Z1497 32),(R u32 Z1497 32)⟩,(R (R Z2219 u105 105) u123 123),Z2801⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 Z3193 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z958,Z3904,Z958,Z958⟩,Z1745,Z2374⟩,⟨⟨Z463,Z3415,Z463,Z463⟩,⟨(R u32 Z1168 32),Z3973,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1880,(R u57 Z2493 57)⟩,⟨⟨Z610,Z3591,Z610,Z610⟩,⟨Z1385,(R Z4041 u84 84),Z1385,Z1385⟩,Z2059,Z2681⟩,⟨⟨Z766,Z3759,Z766,Z766⟩,⟨(R u32 Z1536 32),Z4120,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2262,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2909,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3803,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R (R u32 Z1610 32) u64 64),Z4140,(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩,Z2289⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3302,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3926,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,Z2414⟩,⟨⟨Z507,Z3471,Z507,Z507⟩,⟨(R Z1291 u58 58),Z3995,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1938 70),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3641,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1428,(R Z4062 u63 63),Z1428,Z1428⟩,(R (R Z2138 u44 44) u58 58),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3098,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3841,Z889,Z889⟩,⟨(R u65 Z1679 65),Z4156,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2334⟩,⟨⟨(R u1 Z382 1),Z3325,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z3943,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1823 u44 44),Z2437⟩,⟨⟨Z548,Z3517,Z548,Z548⟩,⟨Z1325,Z4011,Z1325,Z1325⟩,(R u7 Z1974 7),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3690,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u32 Z1483 32),Z4080,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2185,Z2783⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u125 (R u121 Z3150 121) 125),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z924,Z3878,Z924,Z924⟩,Z1721,Z2357⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨Z1132,Z3961,Z1132,Z1132⟩,Z1848,Z2473⟩,⟨⟨Z576,Z3564,Z576,Z576⟩,⟨(R Z1373 u123 123),(R Z4028 u56 56),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2011,Z2655⟩,⟨⟨(R u71 Z732 71),Z3724,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1512,Z4108,Z1512,Z1512⟩,Z2250,Z2818⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3210 u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z973,Z3908,Z973,Z973⟩,Z1751,Z2381⟩,⟨⟨Z472,Z3424,Z472,Z472⟩,⟨(R (R Z1210 u84 84) u96 96),(R Z3977 u63 63),(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R Z1901 u69 69),(R u57 Z2502 57)⟩,⟨⟨Z619,Z3610,Z619,Z619⟩,⟨Z1389,(R Z4045 u84 84),Z1389,Z1389⟩,(R u57 Z2067 57),Z2690⟩,⟨⟨(R Z786 u96 96),Z3764,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1545,Z4124,Z1545,Z1545⟩,Z2266,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2927 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z850,Z3818,Z850,Z850⟩,⟨Z1640,Z4144,Z1640,Z1640⟩,(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3313 u96 96),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z3930,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1796,Z2419⟩,⟨⟨Z516,Z3486,Z516,Z516⟩,⟨(R Z1295 u58 58),Z3999,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1946 70),Z2583⟩,⟨⟨(R u70 Z670 70),Z3653,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1434,Z4067,Z1434,Z1434⟩,(R (R Z2143 u44 44) u58 58),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z897 u84 84),Z3860,(R Z897 u84 84),(R Z897 u84 84)⟩,⟨Z1696,Z4160,Z1696,Z1696⟩,Z2339⟩,⟨⟨(R u65 Z396 65),Z3333,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z3947,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,(R Z2457 u44 44)⟩,⟨⟨(R Z553 u44 44),Z3531,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1343,(R Z4015 u84 84),Z1343,Z1343⟩,Z1979,Z2627⟩,⟨⟨(R u7 Z704 7),Z3697,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1487,Z4084,Z1487,Z1487⟩,(R (R Z2194 u44 44) u59 59),Z2790⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z3896,Z942,Z942⟩,Z1727,Z2361⟩,⟨⟨Z448,Z3382,Z448,Z448⟩,⟨(R u71 Z1148 71),Z3965,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,Z2478⟩,⟨⟨Z580,Z3570,Z580,Z580⟩,⟨Z1377,(R Z4032 u84 84),Z1377,Z1377⟩,(R Z2034 u56 56),Z2662⟩,⟨⟨(R u32 Z745 32),Z3739,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1526,(R Z4112 u63 63),Z1526,Z1526⟩,Z2254,Z2833⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3247,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3912,Z1004,Z1004⟩,Z1760,Z2386⟩,⟨⟨Z480,Z3433,Z480,Z480⟩,⟨(R u57 Z1225 57),(R Z3981 u84 84),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,Z2511⟩,⟨⟨(R Z631 u69 69),Z3615,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u32 Z1393 32),Z4049,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2075,(R Z2697 u84 84)⟩,⟨⟨(R u1 Z795 1),Z3776,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1572,(R Z4128 u56 56),Z1572,Z1572⟩,Z2271,Z2887⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z35,Z35⟩,⟨Z860,Z3824,Z860,Z860⟩,⟨(R u1 Z1650 1),Z4148,(R u1 Z1650 1),(R u1 Z1650 1)⟩,(R u125 Z2312 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3317,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3934,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,Z2427⟩,⟨⟨Z524,Z3498,Z524,Z524⟩,⟨Z1312,Z4003,Z1312,Z1312⟩,(R u70 Z1951 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3660,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1450 u61 61),Z4071,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2161,Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z3864,Z902,Z902⟩,⟨Z1704,(R (R Z4164 u56 56) u63 63),Z1704,Z1704⟩,Z2343⟩,⟨⟨Z421,Z3341,Z421,Z421⟩,⟨(R u7 Z1116 7),Z3951,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1831,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z559,Z3545,Z559,Z559⟩,⟨(R Z1347 u59 59),Z4020,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1994 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3712,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1492 32),Z4088,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2203,Z2794⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3183 u58 58) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z3900,Z952,Z952⟩,Z1736,Z2368⟩,⟨⟨Z454,Z3388,Z454,Z454⟩,⟨(R u71 Z1155 71),Z3969,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2485⟩,⟨⟨(R Z601 u5 5),Z3577,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u32 Z1381 32),(R Z4037 u84 84),(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2045,Z2675⟩,⟨⟨Z752,Z3750,Z752,Z752⟩,⟨(R Z1531 u96 96),Z4116,(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2258,Z2837⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3262 u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3918,Z1019,Z1019⟩,Z1772,Z2395⟩,⟨⟨Z493,Z3439,Z493,Z493⟩,⟨(R u57 Z1232 57),Z3985,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1918 6),Z2548⟩,⟨⟨(R u6 Z642 6),Z3619,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1405,Z4054,Z1405,Z1405⟩,(R u57 Z2081 57),Z2703⟩,⟨⟨(R u1 Z806 1),Z3783,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1581 u96 96),Z4132,(R Z1581 u96 96),(R Z1581 u96 96)⟩,Z2275,Z2893⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
