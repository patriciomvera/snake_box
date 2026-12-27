import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8389615675) (lf 286739) (lf 286739)) (node (lf 1053944579064422562) (lf 109963377180726) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 35738221944865) (lf 1117015867454570708)) (node (node (lf 47832446984211) (lf 3547567) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840803) (lf 1835104) (lf 3959840803) (lf 3959840803)) (lf 43435608825923) (lf 140202833862815)) (node (node (lf 10805829783) (lf 3178813) (lf 10805829783) (lf 10805829783)) (lf 3825655849) (lf 7315628109) (lf 6778560549)) (node (node (lf 1026915284316102818) (lf 3285391) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 95507501207548606221221916) (lf 12544182333624451366932) (lf 1941613))) (node (node (node (lf 1679533) (lf 140754468831420) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 141300197630113) (lf 120960373571738)) (node (node (lf 10330573028833030750228) (lf 3326223) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 29140480991253) (lf 136355146301546) (lf 29140480991253) (lf 29140480991253)) (lf 127008023109831) (lf 12986944728738600517664)) (node (node (lf 6510092321) (lf 3227975) (lf 6510092321) (lf 6510092321)) (lf 106115288719529) (lf 5302214727) (lf 61029808365639)) (node (node (lf 100617059360931) (lf 3539321) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971885) (lf 52232641372183) (lf 1135037413930598572))) (node (node (node (lf 82814444134824463330082835) (lf 140754603065534) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449600047) (lf 138551351017536) (lf 7449600047) (lf 7449600047)) (lf 13624713411) (lf 15101304989)) (node (node (lf 1286173) (lf 3391779) (lf 1286173) (lf 1286173)) (lf 846777897163571348) (lf 114912455614601) (lf 8302034753247350751392)) (node (node (lf 6644097059) (lf 3359063) (lf 6644097059) (lf 6644097059)) (lf 94905178124558541550665754) (lf 8781650092566125297862) (lf 8121016361)) (node (node (lf 89462576903014139050622984) (lf 3539327) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956063) (lf 1777753) (lf 131407411994799))) (node (node (node (lf 5704491029) (lf 1157564759124213952) (lf 5704491029) (lf 5704491029)) (node (lf 97318524526761) (lf 128657088397396) (lf 97318524526761) (lf 97318524526761)) (lf 112713432342723) (lf 69825498701911)) (node (node (lf 14832378013) (lf 3309873) (lf 14832378013) (lf 14832378013)) (lf 105015777091735) (lf 129206375243971) (lf 15504023779)) (node (node (lf 55528894275619) (lf 3514795) (lf 55528894275619) (lf 55528894275619)) (lf 1548349) (lf 5839151171) (lf 109412288167125515646877738)) (node (node (lf 58827831894059) (lf 100067638165556) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117039) (lf 8120901717) (lf 1666398938913718322)))) (node (node (node (node (lf 1597587) (lf 2072701) (lf 1597587) (lf 1597587)) (node (lf 4094009387) (lf 125356540198966) (lf 4094009387) (lf 4094009387)) (lf 11806208975238511067168) (lf 14967087307)) (node (node (lf 118208171532435) (lf 3326217) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 126459138850916) (lf 12148170915) (lf 12148170915)) (lf 56630687883331) (lf 17114587343)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (lf 4362543157) (lf 15906480331) (lf 125909316706469)) (node (node (lf 1368103) (lf 3359091) (lf 1368103) (lf 1368103)) (lf 106115557187741) (lf 121510599237829) (lf 68726792429645))) (node (node (node (lf 647215) (lf 69827243532351) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 9445602264933595480224) (lf 68725987057749)) (node (node (lf 1269787) (lf 3375385) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 2064508) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1035945575865450695) (lf 141302345490653)) (node (node (lf 123708011454623) (lf 3162443) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184565) (lf 7449862223) (lf 131407143526567)) (node (node (lf 819750800968704162) (lf 3391869) (lf 819750800968704162) (lf 819750800968704162)) (lf 9298023808194401697948) (lf 12617996333166656798742) (lf 1135037413527748780))) (node (node (node (lf 14161191059) (lf 141304359002361) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 123158724870216) (lf 16040468655) (lf 16040468655)) (lf 14161600707) (lf 16980353229)) (node (node (lf 2214830101) (lf 3309861) (lf 2214830101) (lf 2214830101)) (lf 1499191) (lf 7969930299079227113608) (lf 9445746396616225063072)) (node (node (lf 11476967587) (lf 3539287) (lf 11476967587) (lf 11476967587)) (lf 105016045559963) (lf 114912858317001) (lf 6778593321)) (node (node (lf 101716705222823) (lf 105564391079976) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705583) (lf 5973401685) (lf 140203773452463))) (node (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318457409704) (lf 139652204838996) (lf 97318457409704) (lf 97318457409704)) (lf 125907840311491) (lf 69825364418639)) (node (node (lf 8117414157133615939732) (lf 3473717) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855785096552530070) (lf 15772278987) (lf 15772475619)) (node (node (lf 10773348923201055662114) (lf 3391845) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 33539064504365) (lf 14295916739) (lf 131407546245291)) (node (node (lf 102816082665643) (lf 116560312827956) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866551) (lf 8120901705) (lf 15168323762)))) (node (node (node (node (lf 4899282953) (lf 1711436586065559612) (lf 4899282953) (lf 4899282953)) (node (lf 7315267629) (lf 136351656640566) (lf 7315267629) (lf 7315267629)) (lf 106115691389105) (lf 14832722075)) (node (node (lf 117658348609682) (lf 3260685) (lf 117658348609682) (lf 117658348609682)) (node (lf 12282388627) (lf 138553766936676) (lf 12282388627) (lf 12282388627)) (lf 118210990497987) (lf 9371954918370892693662)) (node (node (lf 14966841503) (lf 3522881) (lf 14966841503) (lf 14966841503)) (lf 8120639541) (lf 14832738501) (lf 125909249589412)) (node (node (lf 10846928735012546469922) (lf 3539315) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 139100906021045) (lf 990910679573217476) (lf 139104127639781))) (node (node (node (lf 1695919) (lf 1720444884831944766) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 116561118134336) (lf 3288719403) (lf 3288719403)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 102814874558611) (lf 3522841) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973740181) (lf 139654889193596) (lf 101716973740181) (lf 101716973740181)) (lf 4899528773) (lf 141302345490641)) (node (node (lf 123158188531870) (lf 3178833) (lf 123158188531870) (lf 123158188531870)) (lf 1116998273120780468) (lf 14966989007) (lf 130857387704486)) (node (node (lf 1035927981531652258) (lf 3506557) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 35738356244535) (lf 119311441649815) (lf 69826438324303))) (node (node (node (lf 12013756563) (lf 141304358969537) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 1638472) (lf 12819226791) (lf 12819226791)) (lf 8338874188302428700867) (lf 123709890928797)) (node (node (lf 6241361941) (lf 3162411) (lf 6241361941) (lf 6241361941)) (lf 11437260579666835947542) (lf 972891882211803272) (lf 6778806339)) (node (node (lf 12013854883) (lf 3162463) (lf 12013854883) (lf 12013854883)) (lf 105015911276699) (lf 114912791199944) (lf 1925227)) (node (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96111964126363120197550110) (lf 66526426882121) (lf 1144045712696787118))) (node (node (node (lf 116558702747794) (lf 3260675) (lf 116558702747794) (lf 116558702747794)) (node (lf 1466419) (lf 128657222615126) (lf 1466419) (lf 1466419)) (lf 125908377215173) (lf 15101321431)) (node (node (lf 4228128799) (lf 3408183) (lf 4228128799) (lf 4228128799)) (lf 1515577) (lf 5167996997) (lf 15772442787)) (node (node (lf 99517413499043) (lf 3457383) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 14430134419) (lf 131407411962027)) (node (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (lf 140200551833759) (lf 123709622509769) (lf 141303956054201)))) (node (node (node (node (lf 630813) (lf 141304224653501) (lf 630813) (lf 630813)) (node (lf 11879686315) (lf 109963645616186) (lf 11879686315) (lf 11879686315)) (lf 106115557171361) (lf 14161633435)) (node (node (lf 5972877333) (lf 3211535) (lf 5972877333) (lf 5972877333)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (lf 127008023060679) (lf 53332690018337)) (node (node (lf 53330676293663) (lf 3227973) (lf 53330676293663) (lf 53330676293663)) (lf 8120639529) (lf 1695823) (lf 7449927779)) (node (node (lf 127004935774371) (lf 3424633) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138589) (lf 990909030104334484) (lf 139104127639725))) (node (node (node (lf 1812111379) (lf 141304358887615) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 126456722931776) (lf 4228243499) (lf 4228243499)) (lf 5570617411) (lf 12839492372788570325020)) (node (node (lf 10671579283) (lf 3178785) (lf 10671579283) (lf 10671579283)) (lf 103916265447573) (lf 114912455614661) (lf 141302345474257)) (node (node (lf 2885984291) (lf 3391829) (lf 2885984291) (lf 2885984291)) (lf 1531963) (lf 16040714443) (lf 8121016421)) (node (node (lf 3288670247) (lf 3408255) (lf 3288670247) (lf 3288670247)) (lf 35738356211759) (lf 999917878962176150) (lf 13503516619794991923246))) (node (node (node (lf 3556941843) (lf 141304224555201) (lf 3556941843) (lf 3556941843)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 12684861595) (lf 3309867) (lf 12684861595) (lf 12684861595)) (lf 105015777091763) (lf 113813212455107) (lf 6913024035)) (node (node (lf 8338730055520019054755) (lf 3375457) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844221082) (lf 1728595) (lf 109412288176133265261609034)) (node (node (lf 828759099802173576) (lf 1376296) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200686117051) (lf 66526963769429) (lf 1007667))) (node (node (node (lf 5838659603) (lf 3416479) (lf 5838659603) (lf 5838659603)) (node (lf 3557187603) (lf 139652339056726) (lf 3557187603) (lf 3557187603)) (lf 1026937276696404162) (lf 123710025162959)) (node (node (lf 4228112407) (lf 3359035) (lf 4228112407) (lf 4228112407)) (lf 66524279136309) (lf 6241787981) (lf 6778806309)) (node (node (lf 125905692598437) (lf 3457387) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311917) (lf 48933972369429) (lf 1071986469458690218)) (node (node (lf 129205167022243) (lf 138550545711156) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751483038) (lf 136904298930389) (lf 16711876792))))) (node (node (node (node (node (lf 548883) (lf 8523833451) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (lf 11806208975238779568176) (lf 1117015867454570696)) (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840787) (lf 136354475212896) (lf 3959840787) (lf 3959840787)) (lf 47833655337027) (lf 14967038159)) (node (node (lf 12819112095) (lf 3277117) (lf 12819112095) (lf 12819112095)) (lf 66524279136297) (lf 14027432139) (lf 13134568224772871192612)) (node (node (lf 1026919682362613922) (lf 3309935) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 95509714830349899919622172) (lf 12544200349672429617172) (lf 68726792478821))) (node (node (node (lf 13691617436) (lf 140754468700348) (lf 13691617436) (lf 13691617436)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 7121298999747529801888) (lf 122059885199514)) (node (node (lf 10330573028832359645192) (lf 3522835) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 33538661720085) (lf 138554169589866) (lf 33538661720085) (lf 33538661720085)) (lf 963883583378350274) (lf 12986944728738332016672)) (node (node (lf 10625756967207516225564) (lf 3342663) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 136902151184567) (lf 6375989323) (lf 61029808365607)) (node (node (lf 127005338427555) (lf 3187075) (lf 127005338427555) (lf 127005338427555)) (lf 139100905971869) (lf 12617996333166656897094) (lf 1067481769849749676))) (node (node (node (lf 10134659219) (lf 140754602934462) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 139650862661696) (lf 11879702699) (lf 11879702699)) (lf 14161584323) (lf 14832804045)) (node (node (lf 2214830107) (lf 3424547) (lf 2214830107) (lf 2214830107)) (lf 828761849185206420) (lf 119310502125705) (lf 9445746397716005191840)) (node (node (lf 6644129827) (lf 3408215) (lf 6644129827) (lf 6644129827)) (lf 94905178124558541550600218) (lf 53331750412361) (lf 6912811049)) (node (node (lf 97318121824421) (lf 98967321215016) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148527) (lf 53332287348821) (lf 140203773485263))) (node (node (node (lf 5704687637) (lf 1157564758855778496) (lf 5704687637) (lf 5704687637)) (node (lf 106114751783085) (lf 1736788) (lf 106114751783085) (lf 106114751783085)) (lf 117111478853827) (lf 53332690001951)) (node (node (lf 12684861589) (lf 3375413) (lf 12684861589) (lf 12684861589)) (lf 105015642841239) (lf 15772262603) (lf 15772459235)) (node (node (lf 29140078370853) (lf 3195235) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026805) (lf 5839151123) (lf 109412288176132714901618730)) (node (node (lf 58827831861283) (lf 102266661453876) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117023) (lf 66526963769417) (lf 1859795)))) (node (node (node (node (lf 1597603) (lf 68726792364093) (lf 1597603) (lf 1597603)) (node (lf 7315234859) (lf 126456051843126) (lf 7315234859) (lf 7315234859)) (lf 11806208974138999439392) (lf 14967087259)) (node (node (lf 118209782145171) (lf 3178765) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 128658162139236) (lf 12148170899) (lf 12148170899)) (lf 56630687948871) (lf 17114587295)) (node (node (lf 14966579355) (lf 3375425) (lf 14966579355) (lf 14966579355)) (lf 66524816023605) (lf 14027432133) (lf 130307497435301)) (node (node (lf 56628540153895) (lf 3391859) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472891) (lf 121510599237781) (lf 68726792429613))) (node (node (node (lf 148439304618014) (lf 69826438225983) (lf 148439304618014) (lf 148439304618014)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 9445602264933327044768) (lf 53332555767837)) (node (node (lf 1270031589472165906) (lf 3408153) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11363464594523139899412) (lf 2080894) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1035945575865442498) (lf 123710025179345)) (node (node (lf 123708011454621) (lf 3195211) (lf 123708011454621) (lf 123708011454621)) (lf 136901614280873) (lf 100949364644900102929465414) (lf 127008828350631)) (node (node (lf 1035923583082487970) (lf 3416479) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 9298023808194401632412) (lf 119311441748167) (lf 1957999))) (node (node (node (lf 10403111059) (lf 141304359002337) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 125357748158536) (lf 11745452199) (lf 11745452199)) (lf 15235342531) (lf 16980353181)) (node (node (lf 4093911069) (lf 3162407) (lf 4093911069) (lf 4093911069)) (lf 34638307680279) (lf 936859236700815496) (lf 1859683)) (node (node (lf 12013838499) (lf 3178845) (lf 12013838499) (lf 12013838499)) (lf 103916399648939) (lf 123709085573325) (lf 8120770601)) (node (node (lf 101716168335497) (lf 109962437656616) (lf 101716168335497) (lf 101716168335497)) (lf 69823216705567) (lf 53332287348809) (lf 1144045712696983758))) (node (node (node (lf 117110136283283) (lf 3195139) (lf 117110136283283) (lf 117110136283283)) (node (lf 105564995961004) (lf 123159664394326) (lf 105564995961004) (lf 105564995961004)) (lf 125908377182403) (lf 69825364418591)) (node (node (lf 1302559) (lf 3506485) (lf 1302559) (lf 1302559)) (lf 828762948696850582) (lf 15772246211) (lf 15504007363)) (node (node (lf 95119098552483) (lf 3424613) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 14295916691) (lf 130307900334283)) (node (node (lf 129204361732267) (lf 117659824472116) (lf 129204361732267) (lf 129204361732267)) (lf 140200551866543) (lf 123709622509781) (lf 2039929)))) (node (node (node (node (lf 145140367032329) (lf 14020088513050138345532) (lf 145140367032329) (lf 145140367032329)) (node (lf 4094009381) (lf 138550679928886) (lf 4094009381) (lf 4094009381)) (lf 106115691389089) (lf 14967005387)) (node (node (lf 117659959222418) (lf 3293453) (lf 117659959222418) (lf 117659959222418)) (node (lf 12550824099) (lf 139653278580836) (lf 12550824099) (lf 12550824099)) (lf 127007083520195) (lf 1843297)) (node (node (lf 8191210140627843104918) (lf 3547567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362543145) (lf 15906480325) (lf 1062975421309026468)) (node (node (lf 10847144907794660253730) (lf 3252619) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 139100906021037) (lf 8117540287063797563540) (lf 130307900350669))) (node (node (node (lf 13825851550) (lf 1720444884026638398) (lf 13825851550) (lf 13825851550)) (node (lf 4228259887) (lf 117660629778496) (lf 4228259887) (lf 4228259887)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 10537361555) (lf 3162395) (lf 10537361555) (lf 10537361555)) (lf 103915996995733) (lf 44535120437257) (lf 141302345490593)) (node (node (lf 123158188531868) (lf 3211601) (lf 123158188531868) (lf 123158188531868)) (lf 1116994424628740264) (lf 16040730831) (lf 127008761233574)) (node (node (lf 1384489) (lf 3539325) (lf 1384489) (lf 1384489)) (lf 35738356244527) (lf 122609976631447) (lf 69826438324271))) (node (node (node (lf 14161240211) (lf 141304358772929) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (lf 1613893) (lf 139103322218701)) (node (node (lf 6241624093) (lf 3195179) (lf 6241624093) (lf 6241624093)) (lf 11437233557518980268054) (lf 1663051) (lf 6778806307)) (node (node (lf 15235080355) (lf 3277151) (lf 15235080355) (lf 15235080355)) (lf 105015911211163) (lf 123159329751244) (lf 61030211084331)) (node (node (lf 828759099802173604) (lf 125355600674856) (lf 828759099802173604) (lf 828759099802173604)) (lf 106115691405495) (lf 5973401673) (lf 1144045712428351662))) (node (node (node (lf 116560313360530) (lf 3285391) (lf 116560313360530) (lf 116560313360530)) (node (lf 3691421747) (lf 1753174) (lf 3691421747) (lf 3691421747)) (lf 125908377247941) (lf 15101321423)) (node (node (lf 6375612447) (lf 3424567) (lf 6375612447) (lf 6375612447)) (lf 35737953558581) (lf 6241755211) (lf 8634112179769926238370)) (node (node (lf 125905692565667) (lf 3309929) (lf 125905692565667) (lf 125905692565667)) (lf 35738221977645) (lf 1728707) (lf 131407411765419)) (node (node (lf 102816082649251) (lf 128654940913716) (lf 102816082649251) (lf 102816082649251)) (lf 7084410014100092207262) (lf 136904298930391) (lf 17181909208)))) (node (node (node (node (lf 147339658756124) (lf 141304224522429) (lf 147339658756124) (lf 147339658756124)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 141300197728441) (lf 122060556353738)) (node (node (lf 2214780937) (lf 3244303) (lf 2214780937) (lf 2214780937)) (node (lf 31339638579221) (lf 138553901154406) (lf 31339638579221) (lf 31339638579221)) (lf 118211393151171) (lf 53332555800609)) (node (node (lf 4362346525) (lf 3293509) (lf 4362346525) (lf 4362346525)) (lf 106115288719541) (lf 5436465223) (lf 7449927751)) (node (node (lf 100617059377319) (lf 3449251) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472885) (lf 990910679573102740) (lf 139104127590605))) (node (node (node (lf 3422724115) (lf 141304358756543) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 128655746220096) (lf 7449468971) (lf 7449468971)) (lf 6644359235) (lf 15101305045)) (node (node (lf 12550660251) (lf 3211553) (lf 12550660251) (lf 12550660251)) (lf 101716973625493) (lf 119310502125765) (lf 141302345474209)) (node (node (lf 6644080675) (lf 3424597) (lf 6644080675) (lf 6644080675)) (lf 34638710399019) (lf 14966972615) (lf 6913040457)) (node (node (lf 2751782921) (lf 3441023) (lf 2751782921) (lf 2751782921)) (lf 35738356211743) (lf 972895731106496662) (lf 13503584176538449985582))) (node (node (node (lf 5704425491) (lf 141303956119745) (lf 5704425491) (lf 5704425491)) (node (lf 35737416605737) (lf 123159530176596) (lf 35737416605737) (lf 35737416605737)) (lf 55531042054213) (lf 9298167940976408625308)) (node (node (lf 14832345243) (lf 3178801) (lf 14832345243) (lf 14832345243)) (lf 101717107957927) (lf 13893214411) (lf 7181459523)) (node (node (lf 1351717) (lf 3408225) (lf 1351717) (lf 1351717)) (lf 855787295844155546) (lf 5839167571) (lf 109412288176133265261609002)) (node (node (lf 828759099802157192) (lf 136350717116456) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691372719) (lf 6510288981) (lf 811091))) (node (node (node (lf 3691241495) (lf 3449251) (lf 3691241495) (lf 3691241495)) (node (lf 3959873587) (lf 125359358771296) (lf 3959873587) (lf 3959873587)) (lf 1026937276964839618) (lf 140202833862871)) (node (node (lf 6375596055) (lf 3391803) (lf 6375596055) (lf 6375596055)) (lf 35737953558569) (lf 7315529805) (lf 59930162520133)) (node (node (lf 125906229469349) (lf 3178861) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311901) (lf 51132995624981) (lf 1071986469458493610)) (node (node (lf 837765199746654370) (lf 139650057355316) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588483047582) (lf 136903762026697) (lf 140754200232120))))) (node (node (node (node (node (lf 141841429446674) (lf 8523833403) (lf 141841429446674) (lf 141841429446674)) (node (lf 3288703019) (lf 117659958689846) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779568160) (lf 1117015867454554312)) (node (node (lf 10256777044239291965458) (lf 3211529) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12282405043) (lf 138553498501216) (lf 12282405043) (lf 12282405043)) (lf 47834058006599) (lf 17114587351)) (node (node (lf 14966595743) (lf 3162431) (lf 14966595743) (lf 14966595743)) (lf 8120639543) (lf 13758980293) (lf 130307497681093)) (node (node (lf 1026919682631049378) (lf 3342703) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115557187765) (lf 119311307530389) (lf 68726792478797))) (node (node (node (lf 385055) (lf 139104060407996) (lf 385055) (lf 385055)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595545776) (lf 1810525)) (node (node (lf 10330573028833030750216) (lf 3227927) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 11363464596172608782372) (lf 139653681234026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1035941177416278210) (lf 12986944727638820388896)) (node (node (lf 106113677910173) (lf 3424585) (lf 106113677910173) (lf 106113677910173)) (lf 136901614297257) (lf 6375989319) (lf 13208364209366475784230)) (node (node (lf 127005875298467) (lf 3219847) (lf 127005875298467) (lf 127005875298467)) (lf 7084401006900703232156) (lf 12617996333166656897046) (lf 1135037413930401964))) (node (node (node (lf 10403094675) (lf 1153061708313116862) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 116561655005256) (lf 11879702695) (lf 11879702695)) (lf 15235326147) (lf 16980353237)) (node (node (lf 1946378261) (lf 3178789) (lf 1946378261) (lf 1946378261)) (lf 846776247694688404) (lf 119311039013061) (lf 9445746397716005126304)) (node (node (lf 87650737709102135901454371) (lf 3424599) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 94905178115550791936065562) (lf 53331750395977) (lf 8121000009)) (node (node (lf 101716168335525) (lf 100066832859176) (lf 101716168335525) (lf 101716168335525)) (lf 34638576148511) (lf 48934106603593) (lf 140203773485231))) (node (node (node (lf 46732801187861) (lf 1157563659344150720) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 136353669906516) (lf 106114751783081) (lf 106114751783081)) (lf 125907571876035) (lf 69825498701903)) (node (node (lf 14832345237) (lf 3391797) (lf 14832345237) (lf 14832345237)) (lf 105015642742935) (lf 13893198019) (lf 15369789635)) (node (node (lf 55528894308389) (lf 3260771) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026797) (lf 14430150867) (lf 131407546245347)) (node (node (lf 10994520702001000833058) (lf 105565196386356) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309487) (lf 6510288969) (lf 1859763)))) (node (node (node (node (lf 13020446866) (lf 1711436586065690716) (lf 13020446866) (lf 13020446866)) (node (lf 3288703013) (lf 128655075131446) (lf 3288703013) (lf 3288703013)) (lf 106115691421881) (lf 14832787659)) (node (node (lf 118209782210711) (lf 3195149) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 1867876) (lf 12550856883) (lf 12550856883)) (lf 12027736546106405347394) (lf 140202699579599)) (node (node (lf 12819095703) (lf 3408193) (lf 12819095703) (lf 12819095703)) (lf 3825639465) (lf 14832771277) (lf 129757741859012)) (node (node (lf 56628540137507) (lf 3424627) (lf 56628540137507) (lf 56628540137507)) (lf 103916399665325) (lf 119311307415701) (lf 13429720636300764741676))) (node (node (node (lf 1433759) (lf 1720444884832075870) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602263833815416992) (lf 68725987057741)) (node (node (lf 102815008792731) (lf 3424537) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 138555109113976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1646665) (lf 141302345490649)) (node (node (lf 105563922088092) (lf 3342667) (lf 105563922088092) (lf 105563922088092)) (lf 136902151184553) (lf 14027448523) (lf 131407143297191)) (node (node (lf 1035927981128999074) (lf 3441021) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 9298023808193998979228) (lf 122610110881991) (lf 69826438324327))) (node (node (node (lf 12013723795) (lf 141304359002305) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 126457259802696) (lf 12819226795) (lf 12819226795)) (lf 14161633475) (lf 123709890928845)) (node (node (lf 6241394717) (lf 3227943) (lf 6241394717) (lf 6241394717)) (lf 30239992635415) (lf 972888033719779464) (lf 6913040483)) (node (node (lf 15235063971) (lf 3277149) (lf 15235063971) (lf 15235063971)) (lf 103916399648923) (lf 123709085573321) (lf 1621361843396968520)) (node (node (lf 97318121808009) (lf 116559507521576) (lf 97318121808009) (lf 97318121808009)) (lf 69823216672815) (lf 66526963769431) (lf 1144045712696983726))) (node (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 105564995961000) (lf 125358687682646) (lf 105564995961000) (lf 105564995961000)) (lf 117111747322053) (lf 12913153249393488019486)) (node (node (lf 2214846491) (lf 3522869) (lf 2214846491) (lf 2214846491)) (lf 855785096552431766) (lf 1053955576194228418) (lf 15504007331)) (node (node (lf 99517145063587) (lf 3539301) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 1761491) (lf 130307900137643)) (node (node (lf 102815948431523) (lf 123157382692916) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866527) (lf 119311441764553) (lf 8120901689)))) (node (node (node (node (lf 1376393) (lf 1711436585126035516) (lf 1376393) (lf 1376393)) (node (lf 7315234853) (lf 139650191573046) (lf 7315234853) (lf 7315234853)) (lf 141300197744825) (lf 14967005339)) (node (node (lf 117659959279767) (lf 3326221) (lf 117659959279767) (lf 117659959279767)) (node (lf 12550824083) (lf 128658296356966) (lf 12550824083) (lf 12550824083)) (lf 118211393167559) (lf 53332690051161)) (node (node (lf 1318945) (lf 3391811) (lf 1318945) (lf 1318945)) (lf 66524816023593) (lf 15906611405) (lf 129757741613220)) (node (node (lf 96218610196643) (lf 3375481) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021021) (lf 990910679573217428) (lf 130307900350637))) (node (node (node (lf 1204243) (lf 14093884496544365527102) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (lf 6644342851) (lf 12839366271999003951132)) (node (node (lf 12550643867) (lf 3195163) (lf 12550643867) (lf 12550643867)) (lf 99517816152213) (lf 4899512329) (lf 141302345474265)) (node (node (lf 1335331) (lf 3342673) (lf 1335331) (lf 1335331)) (lf 1116998273120780456) (lf 13893198023) (lf 130857387475110)) (node (node (lf 26940786663461) (lf 3359103) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244511) (lf 122609976533143) (lf 69826438291535))) (node (node (node (lf 7748434236364146507923) (lf 141304224751841) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 138551887888456) (lf 16040583343) (lf 16040583343)) (lf 46734412128323) (lf 139103322218653)) (node (node (lf 10805813403) (lf 3244331) (lf 10805813403) (lf 10805813403)) (lf 11437260579666835849238) (lf 58829040083011) (lf 7181492323)) (node (node (lf 12013887651) (lf 3318163) (lf 12013887651) (lf 12013887651)) (lf 102816351084699) (lf 123159329751240) (lf 59930565173291)) (node (node (lf 792726454291169416) (lf 126455112319016) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115691405487) (lf 8120901719) (lf 1007715))) (node (node (node (lf 116560313417877) (lf 3326211) (lf 116560313417877) (lf 116560313417877)) (node (lf 3959857203) (lf 136353804124246) (lf 3959857203) (lf 3959857203)) (lf 954875284611965122) (lf 17114603743)) (node (node (lf 2080595991) (lf 3506487) (lf 2080595991) (lf 2080595991)) (lf 31339772813353) (lf 7315497035) (lf 1876069)) (node (node (lf 125906229436579) (lf 3391851) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977629) (lf 1728659) (lf 129207851638955)) (node (node (lf 129204361715875) (lf 1474612) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751548590) (lf 136903762043081) (lf 17181909176)))) (node (node (node (node (lf 1417373) (lf 139104127525053) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 141300197728433) (lf 122060556353690)) (node (node (lf 3825475607) (lf 3260687) (lf 3825475607) (lf 3825475607)) (node (lf 33538661834789) (lf 139653412798566) (lf 33538661834789) (lf 33538661834789)) (lf 127007486173379) (lf 53332555735073)) (node (node (lf 6509830173) (lf 3342661) (lf 6509830173) (lf 6509830173)) (lf 101717107974313) (lf 6376005711) (lf 7449927719)) (node (node (lf 127005338443943) (lf 3473785) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472877) (lf 1761367) (lf 139104127590573))) (node (node (node (lf 1812127763) (lf 140203773386943) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 1572928) (lf 4228243495) (lf 4228243495)) (lf 97322144410151951708749891) (lf 15101305037)) (node (node (lf 12550627475) (lf 3277089) (lf 12550627475) (lf 12550627475)) (lf 103915996881045) (lf 110514274869385) (lf 141302345375905)) (node (node (lf 2886000675) (lf 3490133) (lf 2886000675) (lf 2886000675)) (lf 94902964506261946789871642) (lf 16040714439) (lf 6913040425)) (node (node (lf 3288670245) (lf 3473791) (lf 3288670245) (lf 3288670245)) (lf 69823350956087) (lf 999917878962077846) (lf 140203773485287))) (node (node (node (lf 46732801122323) (lf 1157564759124410592) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369121227842879528) (lf 125358553464916) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 55531042086981) (lf 1826911)) (node (node (lf 10805813397) (lf 3244337) (lf 10805813397) (lf 10805813397)) (lf 101717107957911) (lf 129206509478091) (lf 7181459491)) (node (node (lf 29139809902627) (lf 3440993) (lf 29139809902627) (lf 29139809902627)) (lf 846779546229620890) (lf 5704933443) (lf 109411845445267746617638954)) (node (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (lf 106115691372703) (lf 66526426865737) (lf 811059))) (node (node (node (lf 5838725143) (lf 3482023) (lf 5838725143) (lf 5838725143)) (node (lf 3691405347) (lf 126458870415456) (lf 3691405347) (lf 3691405347)) (lf 1026937276964864197) (lf 123710025162911)) (node (node (lf 6375858207) (lf 3440955) (lf 6375858207) (lf 6375858207)) (lf 4362543159) (lf 6241755205) (lf 59930162520101)) (node (node (lf 125906229502117) (lf 3309933) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810925) (lf 12544200349672429731908) (lf 1062978719843958954)) (node (node (lf 1053937981860438178) (lf 102266795671606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371806279240076607646) (lf 136904298930377) (lf 8523849851))))) (node (node (node (node (node (lf 1335443) (lf 8255266875) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 123157516910646) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779502624) (lf 14967087315)) (node (node (lf 100615985488019) (lf 3227913) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550840499) (lf 139653010145376) (lf 12550840499) (lf 12550840499)) (lf 56630687899719) (lf 14967038111)) (node (node (lf 10671579287) (lf 3277119) (lf 10671579287) (lf 10671579287)) (lf 35737953542185) (lf 14832738507) (lf 130307497681061)) (node (node (lf 1026919682631073957) (lf 3482023) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557187757) (lf 121510330785941) (lf 68726792478765))) (node (node (node (lf 647199) (lf 2089087) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 1523770) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595545760) (lf 53332555767885)) (node (node (lf 10330573028833030733832) (lf 3277079) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 11363464596172608782356) (lf 2031736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1035945575462789314) (lf 123710025212121)) (node (node (lf 123705863954589) (lf 3457353) (lf 123705863954589) (lf 123705863954589)) (lf 106115288703145) (lf 7449731143) (lf 131407143526599)) (node (node (lf 127005875364007) (lf 3375485) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401697964) (lf 12617969311018801217558) (lf 9298226494919463764140))) (node (node (node (lf 12013707411) (lf 140203706269886) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 117661166649416) (lf 12819243183) (lf 12819243183)) (lf 13624729795) (lf 14832803997)) (node (node (lf 6241361947) (lf 3227941) (lf 6241361947) (lf 6241361947)) (lf 846777897163456660) (lf 972891882211819716) (lf 9445746397715736690848)) (node (node (lf 11208532131) (lf 3490135) (lf 11208532131) (lf 11208532131)) (lf 94905178124557991190806554) (lf 1513254010252525640) (lf 8120999977)) (node (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705591) (lf 66526426882133) (lf 140203773452495))) (node (node (node (lf 99516339626131) (lf 3162371) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 138552693194836) (lf 106114751766697) (lf 106114751766697)) (lf 117111747289283) (lf 69825498701855)) (node (node (lf 14832607389) (lf 3424565) (lf 14832607389) (lf 14832607389)) (lf 855785096552530086) (lf 129206509461699) (lf 15369789603)) (node (node (lf 55528894341157) (lf 3309923) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311931) (lf 1745107) (lf 131407546245323)) (node (node (lf 10994736874783114616866) (lf 109963242962996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 105015911309471) (lf 8120967257) (lf 1728691)))) (node (node (node (node (lf 1122313) (lf 1711436586065690684) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 1490998) (lf 4094042157) (lf 4094042157)) (lf 141300197744829) (lf 14832787611)) (node (node (lf 100066162565266) (lf 3244301) (lf 100066162565266) (lf 100066162565266)) (node (lf 12282388643) (lf 136354743648356) (lf 12282388643) (lf 12282388643)) (lf 113812943986883) (lf 140202699579551)) (node (node (lf 14966579351) (lf 3440961) (lf 14966579351) (lf 14966579351)) (lf 66524279119913) (lf 15906513101) (lf 129757741858980)) (node (node (lf 56628540203047) (lf 3506547) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665309) (lf 121510330671253) (lf 13429788191944442740780))) (node (node (node (lf 1695903) (lf 1720444884832075838) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (lf 1597507) (lf 68725987057693)) (node (node (lf 10671595675) (lf 3490073) (lf 10671595675) (lf 10671595675)) (node (lf 101716973740197) (lf 139654620758136) (lf 101716973740197) (lf 101716973740197)) (lf 44535120453701) (lf 123710025179297)) (node (node (lf 123156108132508) (lf 3457359) (lf 123156108132508) (lf 123156108132508)) (lf 864792845495992488) (lf 14027448519) (lf 130857387704518)) (node (node (lf 1035927981531660455) (lf 3473789) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1564735) (lf 122610110881943) (lf 61030076833839))) (node (node (node (lf 14161207443) (lf 141304358969569) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 128656283091016) (lf 16040452267) (lf 16040452267)) (lf 15235375299) (lf 139103322218709)) (node (node (lf 4093878293) (lf 3457321) (lf 4093878293) (lf 4093878293)) (lf 11437260579666835947558) (lf 972891882211819656) (lf 7181475939)) (node (node (lf 11476983971) (lf 3342685) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 123709085556937) (lf 1621361843262521384)) (node (node (lf 101716168319113) (lf 117659019165736) (lf 101716168319113) (lf 101716168319113)) (lf 69823216672799) (lf 6510288983) (lf 1076488969238724782))) (node (node (node (lf 98966516703378) (lf 3227907) (lf 98966516703378) (lf 98966516703378)) (node (lf 105564995944616) (lf 126458199326806) (lf 105564995944616) (lf 105564995944616)) (lf 125907840344261) (lf 12913288357932668928030)) (node (node (lf 2214846487) (lf 3359031) (lf 2214846487) (lf 2214846487)) (lf 855784546461073558) (lf 1679437) (lf 15772442819)) (node (node (lf 125905424130211) (lf 3424615) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 14430134467) (lf 131407411962059)) (node (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (lf 140200551833775) (lf 136903762043093) (lf 206716306915384)))) (node (node (node (node (lf 1638537) (lf 141304224653533) (lf 1638537) (lf 1638537)) (node (lf 7315365933) (lf 105565599039546) (lf 7315365933) (lf 7315365933)) (lf 141300197744817) (lf 14966939803)) (node (node (lf 2214780949) (lf 3162383) (lf 2214780949) (lf 2214780949)) (node (lf 6863008549520194945170) (lf 1884262) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 127007486189767) (lf 53332690051105)) (node (node (lf 6509830175) (lf 3178821) (lf 6509830175) (lf 6509830175)) (lf 8120705081) (lf 8707854109071898132676) (lf 1892455)) (node (node (lf 100616656707747) (lf 3408249) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138605) (lf 972894631594852500) (lf 139104127639757))) (node (node (node (lf 1543675923) (lf 141304358887647) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (lf 5033746499) (lf 12839492374438441746460)) (node (node (lf 102815008776339) (lf 3277083) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447589) (lf 99135164195684672269221896) (lf 123709890961569)) (node (node (lf 2617548835) (lf 3375445) (lf 2617548835) (lf 2617548835)) (lf 1116998273120764072) (lf 14966972619) (lf 1071983720075411622)) (node (node (lf 2751782949) (lf 3383707) (lf 2751782949) (lf 2751782949)) (lf 69823350956091) (lf 999917878962176198) (lf 69826438291503))) (node (node (node (lf 1220629) (lf 141304224751809) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 139651399532616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 10537361557) (lf 3260715) (lf 10537361557) (lf 10537361557)) (lf 11437260579116744491030) (lf 1486230763086635074) (lf 6913024067)) (node (node (lf 15235113123) (lf 3342687) (lf 15235113123) (lf 15235113123)) (lf 855787295844221098) (lf 123159329734856) (lf 59930564976683)) (node (node (lf 828755251310133384) (lf 128654135607336) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115691405471) (lf 53332287332425) (lf 1007699))) (node (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 138552827412566) (lf 3557187619) (lf 3557187619)) (lf 1026932878649893058) (lf 15101321375)) (node (node (lf 6375596059) (lf 3522871) (lf 6375596059) (lf 6375596059)) (lf 3825655861) (lf 5436448837) (lf 7315693667)) (node (node (lf 99517413531813) (lf 3441003) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311925) (lf 1744981) (lf 1071986469458690250)) (node (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751548574) (lf 123709622493385) (lf 140754200232120)))) (node (node (node (node (lf 1679517) (lf 140754468831452) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (lf 141300197695649) (lf 122060556288154)) (node (node (lf 10330573015638220111880) (lf 3293455) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 33538661834773) (lf 1917034) (lf 33538661834773) (lf 33538661834773)) (lf 127008023044291) (lf 12986944728738600517712)) (node (node (lf 53330676293661) (lf 3162439) (lf 53330676293661) (lf 53330676293661)) (lf 136901614297269) (lf 7449747535) (lf 6912794663)) (node (node (lf 127005875314855) (lf 3506553) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472861) (lf 47834326425623) (lf 1135037413930598604))) (node (node (node (lf 5570256915) (lf 140754603065566) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (lf 13356277955) (lf 16980386013)) (node (node (lf 837756402579759250) (lf 3326241) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571364) (lf 119311039013063) (lf 9445746397716005191888)) (node (node (lf 3422871587) (lf 3539285) (lf 3422871587) (lf 3422871587)) (lf 94905178124558541550665770) (lf 16040845519) (lf 8121016393)) (node (node (lf 2751766537) (lf 3506559) (lf 2751766537) (lf 2751766537)) (lf 69823350956079) (lf 999917328870719638) (lf 131407411994831))) (node (node (node (lf 3557007381) (lf 1157564759124410560) (lf 3557007381) (lf 3557007381)) (node (lf 1369129474381430828) (lf 126458065109076) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 11953940561512800755778) (lf 53332690001999)) (node (node (lf 12684894365) (lf 3260721) (lf 12684894365) (lf 12684894365)) (lf 105015777091751) (lf 13758980291) (lf 106993846205060452603936802)) (node (node (lf 29140078338083) (lf 3490145) (lf 29140078338083) (lf 29140078338083)) (lf 855786745484361882) (lf 5704933395) (lf 109412288176133265261412394)) (node (node (lf 58826892337187) (lf 139649252048936) (lf 58826892337187) (lf 58826892337187)) (lf 140200686117047) (lf 5973385289) (lf 679987))) (node (node (node (lf 5838921751) (lf 3514795) (lf 5838921751) (lf 5838921751)) (node (lf 3691405331) (lf 128657893703776) (lf 3691405331) (lf 3691405331)) (lf 1630279) (lf 140202833862863)) (node (node (lf 10805829787) (lf 3522875) (lf 10805829787) (lf 10805829787)) (lf 66524816023607) (lf 7315497029) (lf 7315693605)) (node (node (lf 810742502202319010) (lf 3342701) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570810909) (lf 12544200349672429731860) (lf 1071985919098699946)) (node (node (lf 1053944579064430763) (lf 105565330604086) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1581121) (lf 1008925627905638600) (lf 8389615723))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29242f98a46999717d42fe8a6a9993144423d4cc793b229443a18cad152d32e665c8a8c998732fc3cd879d19853316370871099872c8c0118cc1873e208a65fc81f10420e745914cbd861a00440534cbb94f217bc5344cb994a21d244ec4cb7996e29343a489d4996f1cec39e89ca996b15b4311861b0b7e012c32580be9647192c5914cb387be210a658c39b058132be24b872e995b1f1c0194cab87621012654c30b0fdd329e13281d8994b05dc651c26703b532863708ac8924f261c4934c9f8cf212542de4c9d8f021c3264dc47f0e6d326639883b1192f06241674c95878e3122649cbaf132d32461138022991f0ef44174c8d83121cc2645c6e90e5d32265d78582990f06241754c85910625042d14c83901a32065d289a698ff198463ec3bd106131ee3308c4918f32e3c2d149459336251263bc9b71281241e01583d1113a26044834c758a96145a639c5670fd131c637187e8986701ac05e80548a3b14746194951934625424a9c265084522861438385057d21de0158877114121ce44e887312a619b2637c36d068131b605e8622985f15b46174c6b927226ac4ad4c69887e1292633c31f0ff131961c8882498c702f41af4c618736208a62fc3230ff131763da882c98b709441fc4c59864a1fe262bc5c117593156238870c98a70f7c5e54ae195c2239a628cae11275313e17887f4980b0f4c6024c4d833e1cc2625c28d07d20d62624c6611061311e3468c458f8e20fa621c6e1188312643974bb7833e2eda4accba512b130fe47288aa987b09440194c3b90f62572595cb2b136930e618f87f6986f23944864c358cca1a8c619c51f105930c619487f691cb26ac4724c2f8ce216e24b4c9ab12d130b619687f8915f25844574b8d971a20ba615c7ad0e4930a62368590984f23bc612c9b71215308e43d899898430fec126835c9167268c4594c1f9332266c4874c1d8b821fca60dc11107f530664188529105d305e312836110453056312861c98270a1c1ac48b5934a22d2605c28d181530462fd87f8981f13ac3104c0d851a0ba420d835898170e2c1ac4c098b46149c4164c0787220d62602c28d05d1300e15e8712980317e43fc4bff863e1fd25fec17b0e1d2fee2ad858097f30a1418f82e8919f0d9c408487d90fa233a5fbc7e111c626dc4c44bf58d062fce274862297e31e740114bef865a1fd25f6c65d10592fae4cb8be9935626a25f3c5f317cb216c3f94be3974a238a5f0c5ef0ff12f7e2f787f697bb21443fa4bdb90a22f6619487f497af17d43f94bd5859e2f4e57e88e297a30f645794bcf8be6213c3f94bcd8cba16e25e5c28506360ba25e4c6870b7d2e7e5cf88ee978f1eac3984bbf8ace2efa5e2cbbd05492f0e27586229783215c3fa4bbf8c761872476c88111d92ef647288791777265c3f74bb9873a008a5dbc285063a0baa43fc87f12792ed61548bb3927a2ec64b088ea975f26ac49c4bad86561fe25d5c327175305ec0e94ba7932a2e964db89b497471a142df4ba1936a2e7e44189950fdd23364c988cc973b0c8c3fa4b9b867e23e644188f89733213440f4b9786461fda5cac499171121b6015886d11312e4e3c88820972317ec3f9486d90da22d40554b8f928a2e364cd89ba971712643994921932624825c4c5650bda16ea5c3c6e10e652d465a888e4970b0a1418f82ea970712642fa87330fc616ea46bc8b71302235a5c0c27506da0a925bfc51100452df6239858d16f70b145bcc399072e008a5b0c50716c12dde2b285ef0b712dd613989b51376220c43d88e3121623cc1538405012e0b425b9c7110e1e144c23a4b718a7a2da25b7c7c90a7a00ca5b6c1f90efd2dae36787830eb12da612a803296cf142410f802296cb2c9c0f9835e96c714243104b618a12207a5afc7e7069a18725aec0bb00652d6e0f4835a96b30fb45abc3eb00652d5637687e896a71b9c3f44b519356265a5a7c08301022d324b8c98712e12d360c6818f15cb2b940024b4b80ae15fa5a4c04d0fd12d1e1f6868f108d2d162b587e896870d64088861c9683003459fc0bd0c392cf603f82d096772cac4a04b398eee192429f861a966f14543bb4b358b8216dc55a4b338d162cc63448032965f21e447282a6965b1ba43f44b2b910624da580c00502ce2c02594c621164f15d4592c57300192c8e324802296430e5457b4b1f85262c7614a800c96371de43bf822b163314240114b17816a2bda58ac4e300452c4e05e800c96231f0c0194b0f91322c3600d886d11192c2e433800496131bbc275877c960f1bbc582c6f100192c0e0028b018036219c4d1888a95ff265457ec9b711dd2bee424883e95f31f2455d4af78f321e5c0114af589d21a2430d4af3850e0e141ac4af18fca2b42577c3c7105d2bb61bb880e95d712642db4ae9891e2b9e272845095cb00ac43589a511312b8e44c802a95c321ec4d64adf8fde2b7617f8a3c95b715bc56cc57100192b5e24c8ad583321cca569c49915a3067c3994acf88e22922566c16d05852b2e17f87ee959305ec3884ac7861627fa562c9ff062a2712561c5c1156a16442388ac1958229ac2f18a46958317342e88a48957f2af44ff830b13c12af617c82ff13c92aee5538a8d15731ce454b4ab794da173453d4ab5956a2adc52c85cd14b52ade2ec85c714d52ad65328a750b862a0a559c0d70045) (ReplayFast.packedGroup 6 0x175469b4e81843209aa73fc28d1c0939f637187930e1d39ee0908309080939e6073865b1cef00841d64e7589421cda739c4e90eed39c627486e90f7e1dda737c6e90e6d39b62f387ee9cd713a42a04e698ada16da733c2f7167925e64c38978935326a43f74e65838e132a731c5090c3d39860bc81da9cbf1da43874e5d9742345272dc76d0c41239e4cd88e69cb31b8472bc1790e1d25d64d589749cab070c3984e3d8cc238c244cc52f0e5d22363fe8e3f0f6200ac44c89a5111a38f43c387850035394e3f287309ca311942284e4f88de1c52726c7930eee141438649a99352265a725c10b06b1392602c80a09c8f2bdc4104e4583e20d5a44bc8970055390e10f81fc8cf719ec4214e418a0a1c4a71fc62f06fe204271ec80f101a0dfc1be862d003538ee120823f059d38e61e78e378cce20c202fc05f06fe0a9a71ac0d1054d21ce439802a9c6705241ab4893803625544494e3184e601fc17b82d31a8e16a2717cbe9128538b63fe880e90d721ac002491b92aa246a48cc9931231322e24c8c8a9c571f7c69b4e2987162082713c7ab1056326c2d44e2582920612711c151029e0d5a710cb8f1a6d387e249872e935326ac4d4880e9c3b0d6c14981fc9c3714243d24e198f5a20b270bc1f906ad385624885ba9c2705ec4504d93852a364a708c4910b6d383e34288469c1b15b43f44e0b81fe03540974e098baa2962703c46f0e192c6e03b82ec8f430d7c1ab80d916351e7e3cf80210f4135560298d54923f268c48f4e05833e0b9a701c27b078e0d02700caef105e37fe1db89fe9bfb06941774dfb803e00743d14df98ace191441189b51bef186c11580d916c2008a1fbc10d02222dda1fac3f7005a0fd2612c2fd024234dc2028c251281032e4d6895d0c5e204406586a09beb0f3c6f9c66b1061347e3768d1e9be301fc2e985a69bdf1f645e24ded8cb2195c0114deb8ca619540114de98cbe1a8c28d85a29bcf106c20782e69bcb007c01083a49bc704441fc4de18b8634ca6efc2c3057e038c0384ddd944a0d9c51d4ddb85f6376613d8dd787620b3a6eac2710fd1262e4c587e09ba705bc3874cb7996e2a24525874313a537461f588409b9f0fc44214dcd84ea09cc4fe4dcb8aca17bc2ca4dc98012002c6c8444d8c3a187c22684ec9b8f1b343678a9499ff0364310493999fe24e469b48979346225a6e2c44109d9370e3f089390b453706423883f07b221926dfc275054936f604b8d249b771ffc3c1880c9a2b1ff468a4db98ffa20326dbc2bb0e2136d614682ee9277266c49d4db38f7a20fa4b5c99b12d522b64cd88ac9b6321443fb4daf865e1fe26d6c7750c4536ae1398cdd05e636a2492c99b124935fe2f68d7e9b5326b447982d09b4f01ac16048f7922623da68cc009009634626d2c803105d368e3718aba9b431dd41af4d9f80a202fa6cec009093e366e04785be9b330a143f44d97851a1fa26cac45b0b05364e02583589b230a5c3f44d8f83321cc26c6c28718e1362e23f85a29927324c2be4d8985161fa25d8c5650b6d24f649e8bb1054d361e1db882e9b0b01fc17e8d37077a351c1684d8395fa24da5a7c2d1169e0b3a44dc89b005525664ac86a09b032134659495f92c2257a6bfc56515d535f600480bd1a3135ee16082c502f60cd26bccbeb102935de3f384eb16120d543114d7588d61c326b9c47f00ee16a26b8c7810e1d35be400836d102135b603b8054919f20044674d6b8bde1fca6b4c9b311da0a926b3c7d30eed359664088109ac720346b0cc811059357e5f4895a9abb1fe419188609ab709cc1524d59851a0d5a6abc06b058930ee2f38c3a9aab35143f447718ee20d7a6a9c4990bea133a6a8c5f50ff1353e03182a89a9b26ec479c99b11e525be4cd896e9a9717846a4c3170fdd351e4a3896111e9351600380090de524e64a189ab131521e649c887912b61a826a1c55b090e116c2d18b3b0af935061428d3f8dc21fa261dc31702421fbc35089999876266269ec361102134ee35487f29a7331dc4ca4d3780fe1692697cd2f054d34d622d857c9a67156c2be4d31864a3362697cc7711c534b62ba80be9a5711fc2654d29864a0baa693c32b0fe934962ad857e9a47045c3514d21834a1cda68fc1a50e65347631f88229a371e8c4124d1989da188a68bcbbd055924464e08405110322044884d158cc220b2689c55b0c5215fc62888129a2309ec1684d0f863e0a1415f4d0d8ac221a2685c7831025342603f8d0787620b42682c55d0abe2c0a681c8ef136e22a2680c7ff0f06203a67fc80704f61f8267ec47f099617fa67dc3bd171b0b3c5c688f290d726944354b0f961e00aa67cc47f0b4d33de03f85a699eb01fc1694cf384e60b42678c7630eb613d426b4cef80be0a9a5fdc06317f533b61b1840499d70c2c13a83630549222e445801a99d30ddc1858cdf1021339e2ad8ce580c615fa585c3110fdd21a64348b0a99c7121c2d14ce1933e21fc2bf4cdf935a21ee43d89990fdd33761bb881097eb018c15349838ada2fd23dcc02b0f72227c4aa89829253268c49443a98882141423d43a7875200741d349b58ace1872441c7fd1022269c44189b515dd336e026808e99b3067c0ec4bb9873e2ee266bc50f0a161c3266ac1a30e65334e0d1873099a30c841734ccf907e210c1f18b70999b144423a4ccb9996)) (q (ReplayFast.packedGroup 6 0x1d2c54d8d7f14a937e619c8df913be29a455785670c8a208c40f8df704561d1c5498cc30f223d741d24df994c627646fc830f154d37e64ec8645103e3dac7b8865d1bf13dc64ec8831076e28f45538f6f8e8e3db66618a8c9ed7191441183610ace09d44dd8f6911ce3d7c51f8dbf198605945474f59873e2ee45b085130c423d642cc4f5f91ce308c15387ef00ae17042ca4f2d9ebe299c5588f2d0cc235ac53b4f2d93ba0c347968a6704ea26ec4798d6b14ee3da45208b9d14260f1c59e4f69938222047b3c3b71ecb0d8c73d4f5f9ebe298a7b1c0c51ec308ec4364f2186c63c826fbc823103e37dc30e4f019dfa19243258f009ebf0ce467fc6451046207c11585671bf233fc3c8879b00463d7606c80e30c4216647adc537128133fe3228823103e08ac2b38df919fe038c0118b610c423d660228eb699ff08ac2b386450b2a16642fd851308ee008c2208cfe99c333843f74f5791fe27027aac93b08a616027a9c62b0c4e2c327a8c30f1e6709d47994f4f85221fa2682c15d02c634127a6c93b0af93d2e1868bb580c62ed47a34f498aba157c4344f478bb633927a2c65d00ee2dda7a1c363054d3d063a089d89e7f151434f4f3d99d606f420149d59532275479dc30f0fdd3ce62298f378e221c3479ac22902fd3cce1b48f3182c60a92797ca2f0646280228dc5c30ab626ec4df893b128a146c4604f2d90623ac41db8a13173a2902642cc8513293cae0d4800b028e2dca794c8311d620edc5058b9d14713c9e7938a5b0b8a2922793c5c30b962912792cf2118913c8e44089c09e43270478fc8811cf53c761e382d09e371b543d689131e3326e44164f178a7a128a78acd37141d3c4e370872e9e23308c5854f0f8ad211ac2284f0d8dc21c32785c747139d3c261e583c9161d3c1e3f282e89e0b0bc41534f039dfa196432b8f0195ee2ee4410491f8d9a1b3c51187bd1449146e4af85a3095e1a7a002c45f000a2472257c43b0a3615fc2be805d095e13dc48f4eff84ea244a77ec81f10463bee1cf8af6923f117c48b891f10d21b642464ef9851e06aa77bceb11deb244c4dc45218a42123400289229de7189c778c45d0af93bbe45a8ae29ddb3bb418a830b13853bb64e4830f13c93bae7758303061e2782775c9c305f227124c5c36313153ba64028dfe9dcf09ec1674ee58d1a3b8e34780329dc314c429d84ce9dbf003422585ba9dbb07e43d04edb80da0e641604ed980fe16a276bc3050632271276aca0d0f062822769c9d10bc6272a768c105025d3b3e23987129d9b093c12981589d97068c39b4ec9951e34045504ec7806214dc762c77f12ce07ea761c8010ffe2892760c53b0a6e114275fc10f01293ad629d84aa9bff37fc75a4ebd876e0f1c4ff4dff90623ac46ff4ebb954a1e0c5494eb99d62283a75bc10b017d3ad650b8c7d13f93ace54f878315193ac61e388309d5f14fc3e98ead805a1a42755c6f11d530a243f44ea790021ff45164ea58ad23a8e37787e89d43043c0484e9f9d3e17a42f38a489d3f2a0c2f28a528993118c2644c0b9b3a302a74ec6eb0e5d3a6e14487e9029a0afa74ccc1119713a5e18982fd13893a562b386e308d613ac2cc877712ce18843c98ab29d03179c53d4d9d8bce17545354d438b2e03942c84b4585162d124c9c6431325344e04582e89957110423389a49323001c145899098172a0c2e78a74936f27b44f585cd13ed26ae00f80be8b3f167c16949a58eee259c3d44965829225924d1c2f1063e283c0908caa933705945c049938c12191c4b38022932301ac4c7c2c30582089c0c0498d8ace13ac271860908ee16424c5c275060e0594152498987620bec20149878dc6159c235898189d611424b3c777043e1dfa4b2c21b02fd258e613840292c3170c68949558ade36724a3c5c51a8524be1e98c0a9213090c740401b9212006a002c909000922fe48488be91132424444402b92aa00aa44fc981113d22464c0889090eb260443a4871930221c246fc98111bd21be4c9886e918f264c46348a593262292443c993110d1b7e4d286de9257269449548d3934a234a482c9a3120923464d188d09197268c46548c19336230244ac99b1129244e4d5898a887b26ac21e41459356051247dc9ab11f5228e4db88a28083244c02048ff922623fa458c913116124564b089468a57261c29547e193221f82461c98f0fc123064c687e0914726243f046df92c61b7a44fc9650dbd22764b386de8a5724bc295443d922a10f20a2c8c10289225646181448083228c020402b913e00aa448c89d0055006e44a801a911f223c00d48759122006a002c875000921c6438800490df21bc0024e938e8227640bd873f14a211c438887e30dca1b9c006806b0b321f941628e9181ce1c54115851500452db63788b6c91df0c144774b7585ee2dd2747c6eb1ae935560288d549a3315d468c4d7d8aea35f2561c7eb158539363718e4c992b201464a4c0d87d23032615c6d5185537f61478dfc980f0a1c6034cd58dda3352746c5cd19512bbe4028aee9d171bb456a4e898ffa2bb2743c7fd105d2dae3ff8b6a9c4b086c7124e2990ae38a2709c329114137161938e12928314146e248ef8baa01fc3f78995136e23bc4a08cf985aa0b440c487df19f21cd2742c16d02ee07f2462c6cd0dae1b64433c00502d2219c4d188c49d07) (ReplayFast.packedGroup 6 0x3f1613a8f2d054e01740554fc38c5235bc4d688e7127609d41b68ae3116a30240558065055615fc0ae8fac9813157c02e857e813f0ce40db8ea7078e0edc7e1809f146a22965ce8a068d4b19a460444b38cd231e462e409f876e0f241e383cb06da18a46b789ad134e26c449d88ad11ce23e45d2895f1f7a176c4e489c5064609d47c68ae3113622d445280631e8e0aac2c18d250abe3eb44e7808502720d140558d51023a272c35284b3013d3f0e7e189d113b618a42ec8d6f1e233c444d64fc387920f2c7de8a83061e3efc7e0c5e10fdd3efe187827506da265c4ca8be911ca23ec6b7880f1ea236fc79682a70a02057402e857b1116223c43788a31166234436d80ab03ce0d127dec30d1f7718a46b789ad11ce09d41b68bf49f1b19947c641b7836e27d27acc645103e208c2b38f591bed3ee609084049f6f208c4108fb58f3a2c8a22ac5d9112e2b8c7a984551f5a338222ac06100b6222c22a886a9f6712642df4fb18da61b44435466d8cc23e0a0dbc1b71501030e18380c317e9096e37086e314fa1eb453f40c3860e0d8c1db880504ea238c47588e511f22e9443f890d06820cfc4178831080a100c07b823b0a52030c12d889715c621dc44588b512ae02ac33680630b92158c69284fd0b0106de0db8aa89f5f3d4c7a38fad8aba157c4354fab807a02127d4c4530e213e9e3708f13093e2dca7d2c89715c6226c437888b1ea611526fcc14f03f52f3647889b905a220c403b8bcc836f37e40db880515553e8e3c886e30e1d06de0db8aaa9f43156c53c4f9f94860ec450a4f9d927a34920dbc9d9061a06da7cdc56d189e16fc7a5c6830065313e2508032836f06dc13a8c4f13b23d2c55385d90fde265c4728d4e9f2f02a430e4f7b84762c3a7a5c27502ca05740b18f9b0bb21fbc4cb8995133e2ebc4728ba512be3cb47bd887110560f2c1e480631e96147462e87b10d3e189c6828893113b244c2c0843511393d2e2ec87ef132e2ebc7a548718bb21fbc4ca8ba510621994333882f132e239479688fb175e057413a887111f62ebc0b1815d02ca09d43138f531a0a224c57189130f661edc11d889d086a0cfc151858090e33e54438855d0afa10d4489487190e221bc45b889b01563e5a7cdccc3151d3e5e11d83469f17225c571888b1ea611742c14f7b8bb21fbc4cb88e51e5a26545d28baf105a20bc333866507923d2e44b889b15c6222c7a984551f2a21ba627c1b7189e3dec7a5865d0cce19943308f8f147e17647cb882b0e8e3e2c3f7899711ca3cb447d82751042207c1b0862506820cfc7ca8f609f2f17643f7899711ca3ccc7968baf04ea20bc1e4889711362b8c4458f5308aa3e54437815d1a9d3e562af805d19c111562ae84550af93e4e61188fc9f1f09d41db8f809e973dec7a54f8d8a3a1a7a7bdc9bb18463dec51f8f898bb21fba7bdc9bb11ce270444083b706c63db620181bd1b7d3bbe7c281e6989f09d44ed89c90bb20edc1b18f7b0fde20bc41889970cce199447288fb1e5a0a9c1a0833f00ba3d820dbcc4f13b206dc7778f891f1a19847b686f519722f5c5394f8d9f2a2e7475c4f8993b206dc7778f8d10563e244878f6514793e364ec8eef1f1226ec7a54f8991ce36fc1b18a3c9ddf05947b68eef02ca3d2c32e86611f123e2e546879d164637dc2b68a729f1328f4410836110563e2c472890d1cf5235e05588d703cd3d2e7c788309ddf05947b68f8c836f27640db865d0cce19943308eef1f2a20bc57783af07923e5c7c482751f26238c47588af197e330457b8f4b1bee15642b688a31f331b3c5384f4b8c4a20745918225085204542ed80631e960284448855f114e02127cbc82f076e0f245778275146622442b688a71bee176c031862505523d2c475855f115e0214051801117ae28ba7cac9bb11ce3e4e13a8d4e9ddf06dc33086650cce19744ec816502ba058c7778aef1f1220bc1db83c904ea28dc519889b15c615b47a98df716461e74410836100c60a9c475887f1e8e15742af886e9ddf27640b281b70cc219943338f931ddd33063258cc09f27330c5368f9197ae32e27c7c3b714793bbe4dd88e71e5a3bbc51e4f8b84ea3e2a0dbc9d9105a26ec4738275036e0f1c7c78d4f02ca3e265ce8f889f1f20b47c6c9c111023d9c51e4f8b90420d845fa41b793b220b44dd89c111023d9c4738275147a353c4dd88f302ca06dc5ce8ee71f13330c5044f878bea13427c2c55d0db623027c0c36300c639ec7becc37054d3dee4e08881137223ec4dd88e706c60edc6df8f811efa3dea7c1c55b0b493e061b1811908093dfe03182aa9efb0da413a8167040e274c19f8cc3076e27227bdc9bb11ce3cb44e08881137223ec13a83b706c63bbc2018341054e00a446fc039015622dc46f825c9ed7156c4604f2d84ea0dac03282a69ddf270444089b911f626ec4738275076e0d8c1a0833f054e100c01c80ab04623bba6fcc3391bf2201440389df156229a4552864519fe207c55787910e8e2a4a6fccf2d1bf23dac5584f79820a10a27b5caad13ba299c7b5865d0cc23d767ae8a769eef0a9c062834089eb1d6c27a87629ed7299c4ee8aad061e39b44ca8ba5105a1eac7b58a910e821d2c54d8a551eeb1b8423887311e6b1c4438681471e693dce45a88d303ce0d1401c80aa9ee31b8c3ca87129ed71d1c5564f5d8e82))) (q (q (ReplayFast.packedGroup 6 0x1c6433089cf0cca199c5cd836d1ade203c3168695114e1fbc6b589da914f09d44cb899511ca23ec5d28dbf067e20bc10a8f7a90fb0ce4753830d10fa159c5cd8e490def2e6c13a836d1ade203c312862d0d3a1bdc41889bb137226fc45688e711f6257c153834100ae16542e08b0d1ea224cc01380f501da229a37bc6f7173709d41b68b9a9d2b179c58548e191c239264d38ba50e9a20c2470c27506da35bc407862d0d3a1bdc41889bb137226fc45688e711f6257c153899b06822c3402b8f511266009c07a80ed1d92229e35180a50022151a43ec4d5114e0bd4183887d1405229e13a836d114e280c4708b9b9c7e26b44d388e711f23dda470c27506da1d3441889bb1372239c4798be911f60b446b7834101ea18b47a848a784ea1d5c3a688311ed221f65ce8a308eaf38fc570805e8e9b1994333827506da1bdc38cc9ad134e239c47c8ba5054e0d0419f882f00b23d8237bc6650cce09d41b68d6f101e18b434e8b0d11262b8c4be86f7105e26ec4dc88e711f63d441a046f784ea0db43d9823b067e1e3447e88e713351a7613a8b9a89ab29941878e6d04ea0db44cb899517d2239447d8ba51ade38fc1a088310c5a199c7a84085867206dc75383c7076e02144e289c909aa2e744ed452b9362257c350451d8c5a3cfa26ac31108730f241e5827506da179c3f78997132a267c5f488e511f62e944578d6f1c7e203c6df82a70c5a085402c871910ea222c449882d116e23444be888d01561e341a2816103cd02160db83391d4e027c1868481183a021212fc3231821026e02b8dca810b026c1b6827511ce0a9c02c805f1b7e05744cd8f330fd60f241e58085135e269c4d8897911f22e944af825f105a10e47a8888b068a234474a8896887320b41e483cb04ea0db43168f8d0d3e00ac571854512e61d347b9425f87920f2c13a836d0cca20ac44d8ae310de2c347b984d50f0a1b6c3ac408586da09d447382a700b2017c4cd8f331b7e0f241e383cb1ade203c3168f511116224c7e5889712fa1994042834511fe2704416888d0f190216473805f0c5a222c44b866511a221d4453815d115a07040f388c1111a1d5c2b08439105a02144de852b0d3a06fc05241c18eaa079a04dc8fd12ba26b44dd86f711d2238c475887d115e35bc316836d101e38fc38c882d18ee0db44078d6f0c5a38fc1e483c70796223436f851d18ba149c3518a63141e20b43d583b707920f2c1d7836d04be058c1088d6b1c9216a403b809b038206241778e531e51097e13a888b1126223c45988e112fa097c3c681651ad639242d485a300f2026c2b080ab038221bc09e83449c932e7451946df87920f2c4488ae3116e1b7a38cc3c9078e0f2c13a86650cc21a5c4488ae3116e229c586820b068a02ac7d58e488dbf35bc316836d101e38fc1e483cb04ea2c34446820b0f160d14055803f0002000c45187190dbd1bde4d68fd089030db413a86f7135a239c1538057133626c44af89a7174a23e44d78979184624942408ec98bce3b227e9c4710e293b262e08a65151e159c2cb84711d3d3a563d881e6890309d402f87ef06da36fc0ae899b04ea0a9c7998e950c4a18b42404e9587920f2c13a836d1f1a00ac44d8ae312e62c347b987851d2a1a7c41685450e9b1eb43a64e959056016443786db09aa1d6237bc27506da35bc71f86250c5a1bdc473892518460a9c02b84810b82179c5328c8b8ace1652240c2751e660db41538057161a266c1e483cb0fde2994547856715c61664229847114a6150c02c80111f96120425b46f793760db46b78e3f07920f2c37b862d0c4a203c2e085e70d2a302c74f8a65105a15b47e787ab151e3b243c58b0d15c631746458a988def3f4447689a111c626ec47e836d101e35bc31686251c7e0f241e383cb0fde299450885671fa620b43d5888d15421bdc3c58a8f0dc63a547eac7e913ab0a3c148800c8def26ec41687ab11fa1e041e483cb04ea2c3443a8ae3116e31744ea86e90ef207741a280ab0dee00fc4514fd387920f2c13a836d0cba19945718b0d04160d1405489b49fa326ec47e8d6f0c5a38fc1e483cb04ea0db46df8f331ea205745868893068a2b8c46c866503ce22344164fcf88e216427e5cdbf1e663f1e0ae8b029f8b158c01e85a49f7b11ac2c846f7912625f437b878c9ea309d479982a710ea00e445b80aa977b2ef47a8409f836e027c5438fbd13bd229607886a0813f06dc19c8ea7013e3f1c4e888a5061a09d41b68fcb10623f144dd4fcb84ea0db407b834111fa3f164738bf4914b096c4e88fcb114a09d41b68fcd1f8a20ba7e6c27506da1ecc3db823b14fe29f419f86e911fa23fc47389b31b7e266c407815b1ae229ea7e5c25b13a23f24452c307146a0bd44524fc984ea0db47e48c191f8b26ec4dc88e717d223ec7968f331ade0d043188fc51166222a7e4c27506da224444b88b71f9235bc40786310c66222c5cdcf3304162e6c4714fc984ea26b44d388e711f23f141a0425b93a209d41b68a83061e1d1c53d8fc1132e26545f488fb174a203c19f882f0f021d4c0ee87ab04b61de453f4fc19f822a0a7e3c5db0c5235bc4d38ba510621994333882f06da09d447c833f04760d044d688e7127630244488ae3116e02ac03282ab0afe04e47d64fc38cca199c3148d6f135a308c7e189db06223e227e1c5db1f85) (ReplayFast.packedGroup 6 0x159c3228fce807f00fc54041438286070262fc8e7054d2b86063887c914f156c6c5474d97d223c201fc9d9114e00fc3a6492795c235ba492ca6311d30c345fa475795c20a9a3a6c36d04ea0c343a689ad11ce0a9c0318a628e9b35bc042c62914c500fe4538809010a00fc43046df88e2165a0dbc5610b4500fe01f88a70dbe06da37bcbe917991b7e4028275061a1d5c3308a730e9a17bc1e38c5f141d096e6b78d5f0d3d06de2b3803f114e0db44028275061a1d5c0db89bb1372239c5f488fb17020a9c7998d6f0dee203c0ae805700b2189431683cb0792372c7a8888b068a23440e0891314e615847e541b7807e229c0db88051d62283c539832317c106de4028eb1141e0c8c186880504ea20c44168c110b9e1eac1b68a5100221b7c4738925128a1d0c5c0899b054e2a5c0ad815d151a01647898cc508fe114c2d181b70ac2096a36fc3c907960db440288fd135a3f44407888d11d2238c74c8781153e249c36f86e30e1a114c0db48a7807e021478e89dd10ae27241db88a7139a3dce1848f729e3b00fc04288a71e3a2aa27e0c55b0b453e3e04382e89e3b215c1868f1c9ed3205c30d4f618bea2baa78eca631f1e28f2769c3b710613236268870d099a143c5cdc52f0aa5229e4538aa891c3323416748a7914e23824e9cf770b292386042803f10ae238451e49c59eee372a470c645100a3da47b08831015219744da48a7810a00fc55483b7113b215c51e44d58bf63f3a240cdcb1eee26d221cc53509d90d1e44e861a807f00fc4ed8347061a2a0c4ed836d100a09d421c848114ca18a46b789a711f22e941a0833f105e13544184439950623844ed425b90d63c7201fc347100a10e44e8830f007e296c7e0825b07960f247df403f8aee0c3c4028567138a0f2c01f4439862210e226ac23b1f8510e61a3836d100a3eec21c89bb1372239c6118be917021fbc407815b0dfe1e0426a89cd1da63f4c4e94439868e201421c88311832199c74a880517360db44cb8be91ade203c31688a689ab0d1c7dd88051fd2120426a4fbb8c523e245f58d6e890320147dd84809fd30d1c470c577100a12045cd8577100a12044704347868e2a027f3c9650ef93f9624f800c9e9f15d47a74fe395421b3c5474f3d86c63cf21a3c347154e26ec7f0cc231d290d1e1a38a809fbf0a3c7eec6f10fd12d4e1478b52868f2a9c1a3885d01093f6e0c48c9a9fb3127c74e4fd79eee18821a3c34713b1227608586208877069c3984347868e227421d4fab8d4613e4350443b887638d432285670bda3f3c7d54c35834e1cda21dc6450bce2c2c4cf895f132a31dc4cb88e5061e2014418882d04ea29cc21d85270f6230d42d48097054e0aa41b08165153e1154546443b94e6179c71a8f1d0c8a159c1878b0b132e23944ca8c7712ea201413a8fab08e2166402b8f77054e0aa4310836106760574269882508aa10ec3c085a5153e1f6c3b0443b80f221ac2b089130876168a7e6c1a105cd3eae3a38a8c9eef035c022806e913b22745534f6184ea0d8c73d83411ebb23ec486489d8cc219741a3889d1eba277244ec9d9068e179c18887ef132e2394188865d04ea0ce444e866114e617b471ac74b14a134163a08a9a913b159c32285910b2a26d430d805701ae011405f84410a0a0a9c017836109da21c657b882486d309d41b44347868e2a021b5c275054e0d0419f805d01ee3d821a3cf77068e27641b58a6288ab1e44412436b8c56189c55380630bb60c34402883107920f2c416827516162ef44cb8baf11ca0aa40b2815d08aa224c62e87b11a0a22721b4c36b1c690d1e312880504ea197433386650cc21a5443889db139a273c2b6861d01520c445858063132e239447d82a706d23d4c78e882f068e0d04104823b1ea62b8a7bdc50116193dde7bb89d914c6201441883c907962a9c2ed8805161611544cf895f1f193dde43889d89ebf1e44389487190e2298a677c27506d633ba438cf5f10e22a9a7b9c2751f0121c603185db061a201413a8b0b132e239443882a89ebf0f243328667154e115603185db061a09d45858bbd132e2ebc47282a902ba115279fc1dd0ef12ef61878bbc9e530dbc407820b067d3c761e583c915c53b2613d8f1c9c930edc5674085810a27d21a1c33f06860a0c0554acf86ce3ee244fc0970d41150e2e68a78896f11c46624485990220c201ec0f5007a02aa042c085155506de2a18485096d027e07e865f15c5021604f8339036e3a9c04289d114b6159c44f830d138b09d41b6894f135a269c47388f9174a0a9c1a0882f1062306406280391f9a03dc436494f84ea0db46b7880f0a021a7443e80c701a20d0415388e711f9227e18683b7146a0f1c50383cb007e2e74541487d8c6a1c6643a894c807f296c13a836d0e8e29ec01f89ad11ce308c15387ef00ae17043a58acf0b2d00fe52d836d0e8e29ec13a8d6f101e18947af88fd0002034415388ed13421fbc2e0874b1f9e2922000c50104ea0db431a894b129e2534459801b1e66082c3c388e3068a02ac0008003007e1d0444f88a2810b027c0db83391d4e021443e89cd0e320c444ed830905ee27245ce89c48e3309d41b68b9b0e3220c44dd89b911ce2fa447d8dbf054e35bc1a0833f040e04e401c862d111e224c43a88c711b222dc0b480ab1a0200940f34719973609d41b686670cca)) (q (ReplayFast.packedGroup 6 0x41563c5837910293dbe2f58f6ea0a71e543c98022a0a3020443747a7803e00743d34449889214bc255504f8912122c572504d87420e8c0114b7f9042207c1d083a316fd412e410881f0e1e039c648504787260e54823504991ee1f82823cded0046144c40f504599fe1914411881f07260e54821c5130045400e2ad85c92005410605a8620927b156c2e48063127a160281fc43f095540f62e7865f1db140ee54e873d13bd40e62e48ce6a06f087c1ae503585a22cbe59788f0a0670d6410e835e9b5301fc6d44237846e04f40f2503198260d741268e42a05f0ef41398da91d1140b63ee82a4a057159c7e3863b1eee18744c68620a0530414096502787d20d5a812c6d304ee2302580c1611601408e1f88090a0430df43c5880ea03f0c7c1734bb3854e2ecc2bf501d8d1a1f1c4234fff820e023a11ec2d1047a0b4a241c5610906169a7e4c19f064a075a7b6ce3f0fb2017a79dc05904f20a9a762c7e51d893cce2368e989ddf114c38a4cbd8b7614ec6344bbd8bd2174c53a4b978bf22e5a20cc6c908321fda4bec00113b1253e2f08063124b2c2c5a882a68d3b171c7c142078272081c0f3415d827605a2061c5c70ab6169469c87ee8003030c6c5815d000112c64a285a6886b010c037415d896210d434e85f914c60c340ae469d929e24940aec36d100a09d434e89ad134e239c47c8ba517020a9c799833f068220bc60c815d00ba03dc11d889b005621bc46c8eee8d3b0db440282751ade203c31886330d3a224c586897d177a1e344cd88e311f22e9419f8341105e306407b823b15c52ef640282750ea6239c7c282a700ba3f2a3a9c80511fa26ec3a9494f861a298c1b682750d26253c4d688e71ed9253e402894e886b12c41b6880504ea1a4c1e583c9076e2ef42e085f90be617f45318a7314a223a40318669086a23ac44b89ad115e22e46b78cbd0c66048a258cf3b0b8217e42f985fd09613efe42d8b9c9eeb22c44a444b186da09d45318a7314a223a4031855b11c623ac63b887f0b4612c42c04f3b86da201413a8693177a20c44dd89b917d223ec6b7880f1e520d0479d8925860e0bd44924f3b818e1404449897d111e239c1b6827513362e04153878d02ba00e44378f8510f92ef61e383b7124b283c51e836990b62e5a187c22304d100060618d8b1eea0db440282750d262a9c1878747124a170479d8bbd132e26545f488e511f62e946b7880f06d21404449897d0f1a00043a9c33f0ea620ba000c99717d235bc402836d101e2394187836911f61d1c1e583c91f7e0002492caa7061e0db440282750d263ffc49288e311da23e45d289b3067e0d04417823b01ee3f244a74925924a2a9a7ffc747151a19741e38a0f124a23b44d08f3b0e961d045288a971ffe29cc24c85bd0b6e347c045901b8ade0032492c36d04ea2494187827506da3db27bac0c31eea17041b68805154e0c3c3a38f3b177a265c4ca8be911ca2e946b7880f106220b41b485011e12224c3d8897d0f193dd60618f751b154066459803c91ff23fc4d94f75954e40645398f7514c6406c47689a10bc23cea80dc36d04ea23a27bac30f06da1d1c54682750aca3dd415380570b2e11c471a501986da09d480c8a630b8e3cec4cb88e511d14066187836d0e8e2a3413a8f6d1eeb20144718ba5105a1eac3a5874114a23dd454b4f6d854e015c7e340c38186276277ec87f118538861848bf481873bf46c58e211eda2aa413a8693147a0d8c80c85f90186298a80cc8550cba0ce431f86c3103e208c06f901584560e927b6cf6d1551402e21f84769f8f159c31d85949edb216c7b685fd14a2330c3a48a8c9edb216c6f58a9f172e283c17a8f6d151a0594367885b172e283c1e3880504ea0ce47e388e311ca228c2ac900b179a29ca7e3c275055236fc0318361202a298a7b6c85b198538867108f6c886b00442ad8063061a09d449d88ad11ce23042c080a3055233bc7998459086a01e47e3501790aa1fca7b6c805147a0edc1b18307106226ec4e088e711023db2710cefd1c42362a804c6dd10dd38865548e2117ce29ca710c33910b6402c4028b9d0fe63ae450785c11c41401642d8f3d8bfa1fca77ecf3d13b137ae77e86551bd53ff633e867900653cf679e8ffc97e31e6c5f84ffb8c9e3dbe2b285949e7b3dbc8029009100a28f41db8831137627044738f3c9edf3fec7b74deb9dfa391c1ce8deaa02b193c4114f6f954e3dbc55450138daa244a808c73d152d403e00d8934a01b0d84213500b8ab63d645314ffb9ff63ff671a8aa69ff7362c7fe8ffb200940261878307147d401e2b28fcea00b197451e83b720093ffe2e38fff14c5401651e8aa70e822a5c8028f3b1a9617545318d7f14e54016553830f132e26844728f3d91023cf2801c0630b0140062fb8fff8c76159c7e74aeb8be22baa7fec8051ffa20c44dd89c111ce22045548859154e0c3c79ecaa71e7a28f27fec3b7147a3fee42c8aa89ff30c4c72443718c5e0dc44084fcd851e3f326dec945127636f47c14ff7937626fc49d894512be349444f8f829feb08544074ff3824210227f8c18b1dcd362e6c589f49fdf110428284769fdb3ddc2cc4fb9876e3ee27f5c6e702e61c3a7f4c52b1add3f46586809e9f87120c0db4f51823e03443504f1d88e23a662b285ed0b21362e01f8aaa9abf159c32285948383) (ReplayFast.packedGroup 6 0x51c0c051ef888e12928f6c5710fd147ae4a289bb18fd47a633085cf167a351c76c51e7819a10128f2c1750e1d32ae2358caaa3c7001c05f51e1906203e42d251df86f6477631988109df30ba477c82eca3b701dc5fc51d98ae61fa28ebc2fd00c60ddc1398b2f2389475603182ac8077117c437803b0b0101f603e866b0b49474e1908e048d4b31dc5d286a4967f15d459f51d182ea0b128e7c7b71d0d47364dd89b912762fa48cb857c993b114c64e51cb850e1fa28e4c80106ce203a8e3c071058947161de8b3ca38713ac30d51c183f61dfa8dfc013014d46f65d28afd106246ee3ec8b3ca3730b0c0218ddea36f112c25551b58422100a8d9c0bd06b946c63f2832105d146be1bb82a6a01f403c2a349339266151a8d6c7f103b146ae1b082aca35304844ac51a7817a18828d2c44508ed468e2229142a34323c459e519f865a07625a4ce230351013e0278b48a33b15a47de519b89461cba8ccc1890e65465e2298c9d10194656267903f09a1464e3c984690eee14f4228519187a6463c06b8af2a31f0c6c160518d86ce27f28c5c3250fe946261c8828706ad167e3ef859e9a6b1f5c2ee8d3492ff1ffc5f48baf0fae18a42be8c0900ca25fc40a518785d643cc174518581ca33348c1c00900e146060fc877ca2f30b0c15f80e322f145fe14382bf22fb0e341c78022a2f70a2437382c3057e1c3c38880e30a2645e61158022a2ef21dc4c25175865600528b9c0b501d145c62ff916f802a132a8b6c25507fa00bc3e851678aca459a8b5c6e70e2545a62ba8687017218728b3c5ef0b21459628a80e70045458e57b83a3104524160ce873087a30db41be83d1120a222a8b0c3e31085457e426915d8f920f844204c1f90a22fba34ccd7f172a043c04746978d32204434ac6970d2a307a34cc9ad1366308c44087ef0d3210128adc82f183203cc11a8ae2a2b30a2c3748289001a0a1c76284470e5d455e398872f092606940065155a1c609f4437497f842a2c0427f878d803625fc3c6514f8ace416c4da4c6b8b8601948a78c6b1a49454e0278ea0a14f09cc853515184e60bcc167514f823e18ac350514d8fce0b9c175810d0121112626884490999452e0248072a293038c0374ff190863a841774faf94de3fc450e4431858601246ef41b7886206da442c063024244a488e80a71f5e2214009514780de16628a2c0e701b60d6a8a1c51308ed450628484ec869708741a5513f844609aa89ec87b121d44ee06c80bea273086c0fd513781c204ba89ac2c1058a0cac0c051338cc21a7a898c84b103d44be1bb88149603117422b8b00a25b169c29285a49bd721646f5512b86420f4c73f512982c209dc154512786420bb2892c07f01412e5e42d8b96924f249c5c050798dd21f0483c51238f7a2102890c1070121447e42a8f3ca23b0dcc0b382aca23712942df51198b4e062403b82eea22f189466e51158d6a1872889c3af1085433e86781aaa223091421550cf84a6433a887c7ad1b49321e03b8c86a21b18fc40f510b82420282884c5fd0ff5441e31490c30fbe3d1a882c5f9109e1fda881c7bd157544061e08b0ea1ff18a469950fd8c3614fc3bb50fb8f861a2442350f9855a09dc0d9816881e703c40798830a1ef024417750f5805a0242879c251035543c612981aaa1df2fa448650ed9002203a875c7ff102143a63128db8827f04fc09b82a49ebf1b8c7af50e78ffe26a2872cd470b4d438e13f855f1225438601b8b0299f323cc4a28cf8a1bf0e4416250138ffe404a86ec5c91a6d436e1f58356841b0dcc152820d080543660ce87348083017402050d78c5235ba86ac62920e5434e0fb835ea1a317743f750cf84961de2866c25507f5432e0fb83eb06bd06d61bb83bd04e60bcc4dd89c111ce23cc44082a5059e06d4864c3770805431e13982f30776020c1684c1f8fde307c2024ced85e60ec4676494d849e210231bc875129a18da83bd0771061253e1bb894ea18b2fac56550c386ee018c31485db054e23ac473887f135a15fc3eb8cdca183093c1af50bf80c617247ce4d958bbe365285ec5f3202d42ee0c58e31890e38c285cc757101d42de3128810a16b1ec444b50b3879e0b4407d8830a163092c0fe407b879e01ec16850af8fde34e42d3470191861f8443f88ed0b021c0415450ad8c8a42ae2b38598a153171c3f750a78d9a370a852c2c3081a0b127ddc2f91f7510ce21984d6a1472fac7c450a188261b0a452c6631149427e04185a4a13b2bf4169438190ea240c1c0509b9146265284cc38506ad425e40283cb1c6d4256188894ea127213466750918b8e3492847c84b107d13e627b84f91a6542368458405019a0324692508b81a6033c692434b869607ea844c19d210f099412b50858cea210a841c859104542061b689a8a0ff066c1ed82eca0fb059c1b982a4a0f70f3471d882ea0f307dc3bc5077983221ca83ac3bd059d361e4028d868df72fa44068baf12261bec2be50738ffa3372838c11102160d6a837c5f31863216c618506d8da21b4c434506b83ae076c122826aa0d318c45814d2f8ab617240318d2f1a6d339e2e48d84973713345cd84d090f3170c090887919cd419e16d8732a0cb0f644288842a0c7117422b8b02a0c3228c4d3505f8b86156c69b8b3b1e8d41763df8ec4a0b714dc310505982120fca82bc3190fdd)))) (q (q (q (ReplayFast.packedGroup 6 0x4d861928014a6bf17bc5d84e45872639129aec5fb18b14d6e18b830513fd40a636490290d7d43868a68197001904fe410881f0cae4132068c37705e609cc41789bb1372270447388f317d2220416782d119ba2bb410682a7027e034428090e0a6b308740ff535787de4b1a9aac16f0e214d4e42b8f02a6a305b415f4f178e623c5c399534f83ea00ca9a5c7e702e20e841624ecf8f9221022c3c58707420e8c76745878fce0b149a58587269b2fc4412534b8fce01b4162534987120e1c0115347904a4d161ca839300454d0e411881f26830e545f84ecf8fc6008c5f88ecea67f1f8c5b68779164208ac28487a8a67b20bc60c87b8a36b085c8da533b9082210c127853f00654ce61a992dca66f2a443a389dca66b085c1c0509b8ab6426c85453338aba157c5a65331892e1cd2997c6470c86008a996c22703094cae0e88b8b002d4ca61848f3aa64f1bb4992c6eb00194c8e37286e700194c8611482c4a63f1a2c019531d9082464c177531b9bda1e9298cc7e3262f144c28a8598a62b05ec5fe87112627144c8bc531195560ef451e530f8b6a3afa986c3bd05a14c2e2b8808ea613089c983c0e707554c161158229058d403e34f8f51201d4c0e3148dbaa6032bdc3bc52ff872a0e4c1a480231646138c30f51c585d61ccc8e28730a5fb14e497dc56d0c462e8c30d92f981b649d297bc043011d392e0888e4aa5eb0ef41e38a411c2628aa979c7e50e663a74978c25303514bbe3268651004545563ec9154a5db0a440038b85063e010c4c752eb8b96338a974c6430c414b9e1de88329b0b1f643eb86611b094b9655492e38ffa2aaa96dd2db22c54b863be8777049e07ea96fc7770ef61bc496ec24d03f54b6e324864b209a391a8b1d163103d4b6607282c0a5af215c78052d588e23f3c38687111a861454969c2290045139e00584e703f94b4627180230c8202bc30e52cf81160bba966c16f1d994b2e149800ca593002404852c78f92211a93ac10724e94b160ad822ca587037409652c18222042430e52bf816a0d7295ec4950b6d4aee3d689f2a5730c144f052b787e24ad61f78032a5671b543ac52b1810642ba80cd01911154abe0ee822ca55b0f8c1f08032a557044436249478112003222ec10d00a9033e3148661128e170c2ad87fd137626e44df893b128a2fa44af8d331a4a168c6dc881122661174067848b0f16403a954c9b915dd4a9e1e3827b05ad4a9605c8dfd0019358e3fe8d62a547044417452a18336334294fcdbd0d414a762fa924aa537361c64091c8a53306640eb5297811202e402a52958be616da949cba51b0d4a462e18e2ea10f051c8438186a51f089c1ab528d93c64a2e8e4928999023b4a943c27b24f94a164f1827b13c14a0e28384eca5030bcc683527f8ab649f6830880ca4f704341f952798c46186c06d80bea4ef007432d5275809602fa939c843238a20fa938c9e513c2278c937c2fd07622b3a936c73b14a149ae39e89d8898312f42608516a4d307cc1ab5267a4ca188c30d80db0a1a196a932c52d0a06154a931c3a90c46186c06d85110cb549860cd82e6a217018c184910aa4bf038c1d6525d864a0d7c0a781aaa4b7156c2e18dc30fc2122c24488f7169d49661f79252a4af1a3492ac7c3107d494e3e28840a4a309543e7524f85e6170c139807f00c6048459e8d0301412cbe5978b3c88f71334267850b08f5493612381d8a38b04345b8519384a600ca4bfc08d0b710a8e151897e895f1f6c25743d186ee0f42000c1b3000125f6413897c807f0a6401f50c38dde430a697c2fd2389344e1398d2e8f9b0a4468947cb8f9600c43e651558fba45521e8c37f07a100064138000984b173c6124dbd8b9236f24bec29912f93ca64008f28807f209c01f4f1b90063c6a75cc8051d71430e26c9192929f0c5c4a7502f85e640ba697c2f71a5d3e9e6218fa6995711146554ee986723ba2700c8051c013b4e4028ed2a0af0c24861437190020dc2290c5d520ad10de21b85209d8f14fc7634edf8fc63b7a90fc801243d3b2e3768eca9d6320147584e03900a380a8c0c6f1230141fe3de8e6ea04f0c8483f4ffb8bd63fea105c28d204d050e10581429e1f1b947874df9849637e2925c53523dd468e38291a2869705541a55139829244e27ffc04b1ffd4926266852f09a132be6578032a243012c89052478716208a7e5c6db1f9549162388598a48709ec8095241878e3b9a91fc057058148f63148de0a477001c0ba8dde9ab70bcc6ad523980ae160a91bc2930fd148d62b287e8a4670a341f482e6a46316a45c78c48a45f001c037522d850a377c8dc8007230d48ae00480bea14718a48518db8a4531ff463f508190024202913c80106da42e2912c06305ee0a9a911c66518b948863018590a43f0db4407521d82f6486e19382bea4330a543f45217877a454290ac1510351167e2cf8d36a42705240c0521183f21de25d1c56d1745483e0cb82e6a41b012c30e520b880a102c119825ca4130c5c03091df0fae3382903c007028e377a902c3af05a9480e13982d2973f2e7c169520184e626b447982d2a3ff0a4c1ab4e6784e6399a8fec00900dd47ee6b2882ea3f318a46dc51f78fe20ba2717c6610ab618a42d18e2f1b7147d610882170815083e107825ca20f0c24883501f850a407a8f9c28d1c1919b62e1866ca3e3) (ReplayFast.packedGroup 6 0x29daa75cd6f13e953a613a9094a9cf039407382c4a99300bca6454e5863a523aa71c07f143953865bc93f6a9bf095441f4413882610543635431850a50c2a6ec1590019536e50d8a6912fa27a2a6cc84d1985429614590a4a9af19846b15489850a5222a6ac36d06ce2792a69c055001953467768e97147d533e51088cf146d52fe288847d1fde11dc2b386470c460024a5f54cd96f20b02a65c17716f20b1aa64c03107f9531ea608622a98b00bc08489410c45530e13d909aa983036ca5fc109017d52f68be82c4a977283c4ec8a3d036a27d2a5cc109001a15d430e54b7967e524430d54b5806614dc8d3c575234d52ce5bc8d578516355aa58d499155552be0428810a79309d49e454ad9ffe16fa2e8c5d10b8e2912850c415214152ae282844108e952a693a861ea94f28a4557897d13ed3ebe5028faf139d52960358069074e08b401154a394562ac44be89f8a94328744be89eaa93f295c2e28a78a93b3dcc4fc549b84ea0d8c1a0549993ea25f451354979b1628b2a4aca3b221e28e24a7c275129d524e01883f2a9231104006548f850a0b0aa40c5672902187a95dd2bb13e152365518a1313f229dc54d87ad1cce353441a548b942a0be44fd54898636263aa43c7831351521619287f6a907289c91389f4a90351242ca547f887e128aa3ec04b012151ee0c1822ca8f32e9463b88310fae2a044018a4f152a4bac53854778bae29aa563cac714220bcc51f4ac7957a2b1aa3ac68928e72c9c30d5471a8e220144018a24a8e328b44038aa4a8930114a24546f9d8628ac4038aa2a8db3acc407546b9526295c39d8a9ca8d3293c2ee8a60935711e423e80091355519e00f8021075540ee81d8a92a8cb0ddc4d450bb952e27645288a0f217629caa31c5ad0945518652a873f1535517e0888109136951767598aa8a8b70a4c128945983e60562a2bc3ed0065513e52e8a5f0e7a2732a09d413289d515675388051455514ea0d8830a8a309541268778a89f50a4558544d8222042430f544b9b16289aa24c0d7017d2b065608a5314ea172c541544784ea31baa22c73702a21fa2a21ca7d144628e47b289f0a883289c51e89f51ee62a02a1fca63287b156c539543b94c21b5452f5439955a341668289dca86f298c5fd89f4a86b0f7c9bb543397722092a18cb79285f0c6c15f542d943a156c50d5407a80e2972a15c6890c3d50a63fe88031545509e4ca89a1174a22044188803150228ec73d89f2a84b0cac9a8542386560afaa10ca9115361cf44ee541f956229dc3308a84a8135024536541d94fa1984537541b955629cc3308a80a8332a5c2438a50a82f06bc0ac4dc79b8e2a2c36a8a88a82b2a1c53485c314f15046a088a78a8271ff43ff8aa4a8232a1c91e8a68a81f29d43308a82a81b27645468747154d2ade55b8a8e8a872a1c2a18aaea817209440f838b10c550263308a7aa80f18a453d5405a80a17242e78a5aa80b29ac2ed8a58a80718a451a5401872a008a262c4c50a1611d29ffc2871eed4afe8be92bea7fb0434083835ea7f709441fd53f98c8e372a8e1c57323854fde0bd8327058d4fd613283db0855437e14390de8b3f250c478859ea7e7159c8a789410c4124962cc859100ae170449253f18c8a159c7db881f0f222fc49f7c0d901c64fb68a7862112821662230c4610996140c228529982da4a629f5c51116f14fa62fb93caa7cf0a0c45153e58f7a211a9f1d36f0fd14f86145800ca7bf1f9416153dd80c627829edc571011216fa9ecc6e127af05bc5b953d582ee0b1a9e9c6e10e614f461d484caa79f4c9c39b53cd8dc232ba9e5c6e125a94ef619b82e6a72f042c146835f1c9608740fe53758d0a4e5c9ba93caa72f4e949cb83ef07e2313a9cbd3a50522211c39692cea6eb4e5c42392c7277637f47f2937500194e5e1f783f110724e5c627800d0dd64ef41728736a797311c95b8842a7930db490f88ff91fe0d029e3c35f04960bba95ec5ed25794f160cd82eea7870fc401953c18b2e350c037468f8d5a1a3a9dfc49315e11a3e35485908d1b4e94347868ca77b00cc24d9374a6631f1c99853bb811a4dea346d3a50d1a00ca9dcc37708094ede0908a86a76b464c3994ad18dc22b429d9c3dd07b6313a9d8c49f0e6d4ebe1909364a75b0f4c1ac53ab972a4ea60459326a74f47148e94b698a7e04445b453a5811615c42df53a387ba4e861ed8032a73f1f043df8032a73b231c4474ad98d1e02341f8802d1bfa1cb49ba8ad90b7d4e6e27592e0a7330a1418e8e04a72f069437680330f8e39d29cac0df02594e4e0d38c4f0b7d4e4646783411f2f18947cb538f81ca01c29c6c1d903ae0884135538b850a0c749305389804611cc2c85387803e03742a886c0a70b377c0389383803a06029c0c22104d14dfe0ba82c2a6fb069c1f782e6a6f71f1c9bcc7c900654dde432883ea6eb3b942b785bea6e70fa442352d18cee4b429b8c151029607529b7c28b26db0a24006536b848a09a29b4c51510ae4da421480e10046087c1ad863f1c154da628a8225004645141218268a6cf0cb4212842704ce038401150b58f6642d29b2c19f05d5410e6e5916701c6410a391c7230c393dee2b389b50e47186c05a8b1481a31ff41de87230dae0342108c3770ffa243c4d689bb219210147448cdd0422456c0668f7aa6c71f8c3bf89671bf1)) (q (ReplayFast.packedGroup 6 0x59ee2b99679806602ec311562ba81258aab3bca3f06ee27dab3acebd1f3d59ce3f3860f206559c633d86b52a0d59be8be8287238d59b6408966b93ea0ddc51e5669939a062c501566782ee0b0ab18d4bd050e086cb185665aa2e1844b2a8b1d2065598e1b38a2cacc329ac49e89ecacbf27645548a8d144e27d40b2830d124d59769a4835aacb7215c65f5659849e092c39b4b5b87262d6ab2bc285238d595614981ed06bd594e05f94492276007489a5651ac165742b27c6830d0e00ca90dc1772435593629f87d0ac9719ccb24c6770065591e52a89dd0e922a42b22ca070c52280aaffd5ff14fd590e5318a731a26283ab20c287070a0ca41ab8243084958fe41687ad2c4d58f65518a3b14fe27cc6ee952d1cf5552e89d954aac770cdc1745639948a178c52d563799ea280ab1ac62925115706ae0882ca8d30ef44f04a4fa8d2293ab19c34d0fd158c68be8356ab4f0e1cad3562fac1e20c2ad3c1e92b4d58b650883bd147d58ae51b8c7d141158a62ee8a48a8d3298454a8a7128d2338e2ad8ce2958b2b1417f83031391589e51d8c7d141943f62b9834721fa55d4019562593ea2a045398a632c16417c50754179b2e505ab11c3550ef936863f286171b41385e1498e16ac430d3c3be56078526581ab0fd5251059587650683bd1475586e05d835eac331bb491b561785261bb4a2c81a3006558560f68158ac2709cc5075611953a277c3a18a56ac1f4c44507560d94720ef4505560babc6298ab00c7e70fc65802b04c1ed0045581e0fc835eac0b11cca5e5603850e1bb40b6819928b15806019819528b157fe3148a60abfb18541af55fb817619dc30f5459a8b200caafcc287070a471aafbd181001957d63bb95750fa50f161e28a10abe756ac0484ead80623ab28f4c27b23d107ee0fd877aabe3069c17355efaaa2461a85dca5114e627d42e990baabdb159caa093f3128257ae0179448a3d30c048f454818aa200bc29894809acf55d487e8d66abd3376c3a688cea8ef0a1418f948f0fd205344c74f279e4e291ca3b8a58abcf55e452f55e5ab0a29daaf1caa90c522a02abcd579153557863f38621068e367a842c84f2109573e1d095ceabbf52cc9b68b7aa5134a2446755dd9d4e2042aedc8cf1902361aaeccea71022535451689e320e6285a6edc18b1bb5575e40894d513c6337450b55d5aa0e383c29e84a4aba75354ac789e2a13b427449b55d1944e233c51e55cf850a36642ba91c6ab9b15b4338861aab973b4c51e55c99b0e2792ae3c07f1d9154be53e8a1f2a5e28d2ae2ca25154629fc51d8ff913ad570e5de85d5148d5706418952d0f5a56caadfc53b0949486e5bc921aab7b4b0c36155bb8aea5632adcc97d13e956de025800c9f3f3e7c5164bc98ada2f22adaca2b143e18a450d55b394460edc51c55ab821e56aaad8c3bd142d56bea078aaeab5b041c2df55ab820e187a7d0cfa114d156a633b861f01fe1b1287ec4e921f9569e131822ca9bb4d3ca6e55a5943e198450e55a3850a0c7415f55a181b2367aacfc4e92b3b19cc30d54dd8ef2464ca6e43c38fae0d041e183b10ac228caacdc61d0c421a244a055999a6e29baacbcd3714e15636019958d0019565652d8a6b17f627b2ac9ce0914ea17245324e098bc238220f3c345068208e40f35591806602cc0f58022ab1f0ddc50b43c594021cfc50543c386820d141e183c503c62b927d7ca1d140a28cc1d88faeab1b1f9c0d082eeab07560c50d558b8fce3b3459355899a723e0aac3c06716f55616535862914b1560e1b689e8ab0328f41d88a0eaafb55f4501557f80663b2c006557d876228c2abdc335131d558e33b9562aaf318a453e5577864e0b0aabac777049e1df2ab9ca0f1d62289aab8ca231d62282aab7d54f001955b653b8a6717f627e2ab5c02d0fa555a64088801144d07ae3e281eb0ef1559e05c800caacb099c0aa816b02a208b420d81d0aac7187c36080ff017d51f6019819b28fa0bbaab0c8472aae186aaafc177057d55763388bb0aab709942125559a43e27b2aabc5391281555650b83bd13f9554e2dd955180860032aa7c6f1269e1de2aa6c6f103de1df2582c5bb0fd2022c58255418c365504310554ba8920b12942cdcd250955265388a7f2a5a3122aa3c2e7001a06840195545878e280aaa1d3f31abe55060859448aa7f069c177553d9506176c532553b94560f1c50955398c3e1b0407f9480aa6f17ac617553594420edc51b55339fde11dc288861aaa6328ac1db8a40aa5f1eb46c3552d944a0edc51d552b8c8a3322a94c02f1281549ea6788111b763772938d27113d9549654b87ad153d548e19482c0aa4319cc2a04c6d98da0032a8fcf4b26bd54761268247045950dea1b8a72aa370fac598551994120be44f7551783e21df2a8aca710cc229faa89cf4b1afd54461fd94c582225312a87cb1f0fd13e667cc8a6caa1b443ca0e550b8fca1bc4a69550994ee27e47338a129cd71a243e18e6aaa0f1a1473454bd850e52f2a82d45103e2540e3bc877d2a0313a43e954ff964653f61c98fb69c63287c4fe89c7145a278c50c8a23143a062c33085cb1c615286a508a78a9f718243bb853f0fa553e615f82c7051601c2a63c573298d53de3f48eab27c1531e00484eb298d53d642b8cc2a9e7277c47489faa9e3190401154efa9d6289aa76ca670ab6) (ReplayFast.packedGroup 6 0x4f22bf0c01f0a2a34b2befca6714ee40e44fc57dd87da5f6e006970f8aea5c3abecca5f2af25c9a07fc0ff00655f5e0be932f24415f562838622afa7286cb348ee714055f4652f96692c6d5b5e40096d6af9f26d4855810928915f3637194510ef244e438957cb852a5a3abb8c4e92ee13cfe1b3880117d223ec8e4833f0f023cfabacc8072eb15f2613d8912af8f09cc492568f8c165a3abe2c00909d95f0e93b968aabff57fc55157c1946e29ec53697b514115efe5208a8514265ed453b57b7af6e29c2bdec0090016113c6c857bb946e472451057b9a8de549cada94072bfe1e0c8e48a31260628d2bdbca3b14fe2834bdac12122495ece1b1830b04ea2492bd8c3eb2f5f3b7400650eda9aa43b2bd6c5670c3a51242cc57ab83e25e9a87ec6ef09d643f2bd4cb8124e136b63f180bd1b5a46cabd3c7790fca0d7ab56c01d2d595e961588ea4af471a1441f57a187c61a2c42249818ae62602bcfca772bca28cc4678a1caf3b28d44678a1ea67320ec99c8622af3701745805799a48e3d62bcbc6450ace208c40f8391209a144c284910faa8242aa488c911221d5e5657b864b2f272c844114f198ab63c62bc8c5952f1e5cca444c88912392d3e17f83bb169d5e3e7bb93f2af1b179c2f08a5aaf17218c40f57898bce27b2bc3c1f123655e16591881704ce1092bc1c24b029e06c278cc8051e323bfe4028efeaf03192440f577f8cc24b9abbec4e326895dee51c830b13e15de62b690e0aeef0e6c15f82c705120e6c412879715ee1e6472d80672a825dd6275800c9cb702d472d92bea9f30c9c1cd86451646192c0bb94f8aee7136c26f84aaaee3259c7bd52098c664822bb7d731265d5db65bc8422aed739a42489744a1c315cc2ba90e0aed30be4679576783f20562bb2c0dd01be0b02708ce1126dd5d8e19083d305d95d869f996f0a7cf3d249f38868aebf06040a681492e4558561499614876b0cfc1a283b501555d76149835c9ef304447bc575b849a0d62bacc27511455d5e13a90be9a5b186c696861eaeab23dc16a5753a7e642aaba8c55b14055d3e0038070991332244cb574d9a8a4862ba5c8d1046d38664018e18ae932c8c304860b072607c4a8b87e506b95d1e054949aae8b0c84ba1d20f2e831f34006573f86c60c2c201573d943e09d44f6520f851e483ab9dc9e31da62792b9cc28d07a65cde9a49702ae131e2cb8457358c5a1e246dc57338ace1642b98c38d02ee0a1c15f572f93e60db4512478b8f160dbc716572d901a487cada539b80161bbc9cd572b82d607bc11657298dde13ac4b357279446233c51c57259432233c51756d1816a53c4b6880df0d895a8e271918088bb0a54b51845d00655c8e95f972189c61df295fc287257e008ab8fc7e30c1a545ab8ec17704593ee61898fb8ae3707c4591571981765c5e81996c8ae2b15b405e82952d46260c1af97138d0e07dc0194edd8de20a4c76e5711a302385c2719348ae1f0a54b5151018ffa26b41088d23877e440249ac01b161a24d457185471a453dee9978f7aad571bbc27596aaae1b0a1c8be9702a8035c0c7229400ae174134412570986e23c22b81c35906ae02d4b8157078f160de4716570586360a1424a849127461f34aa349818dde2602b81c1f10045479e31e851686f72684440899717d20dec8f38810ae032c8c39156ff89c6145a8eec37f23b95a662b385f72d31484e10d9212a203477c880508b8c66422c40851ab8c8a42ac412805723555bf607f96fb81aa04b2b7ccf7721555a964ba8be91b765a945b556f78116124400656f58bc217a452256f3a7460ba25a8cb5119d55bc603590aaaddf5bbc0be8b2308a95bbe11387910dc605d482696ed89c64b82b75cb2310495726ae489e2add3289c5778a0eadcf00bc33b844cadb325e44de552fab82361ca9786611465540e31180db20a55406a808778a19f433cb6c81a12a055b96b64932f1fd95b8e4f382f914015b862b68d98adbf15d46c456ad8ace5ab2b6ecb271b120032b56c06d2d595b6e059861cadb3053c86756d786da09d419f56d58ada5a446cc56d386da220a9d6d34927595b46391861f0fce1db41ae56cfa5ca58bab66d525105d5b2e1c3821f06ad4eb614693acac5b58b455756c9a65e26d2b63c01d20660e3405e91c6ad8b1ffc6d556c389da469ab60c0b507595afeb469474ad7b0d442728622accb1b8c11395052cca1152a7fd4ff103d5aee1c98b22aa2b0f9c1f28032a8f32e94a3c941d221e5452b5cc29306be095c5ae51b3852a46cab5bcc652d6b05f459156b38ae65ac627584510eee14f4afa56afa30207e40ac84e90ef2094c3e94c83990620bab56d32f0b315a2e14380bd2d162cfab55c49108a15aa62b9861d0c3602d426f8022ad4f065401956a58c4a134c30d56a3817a2cfc81983590c464cbca7880e70a0e196a8a3c567265e451a574cae900195a861c38e232c295a7e3f3835ead3b451432d54f18c7a53c2947d28f02fd5a6e92585bead3318ec2c856978f0e2c0ab4ac2870ace001c05e8b3f00d65a2c321969382fa52f2b48d3a526455a3e819932ead1b1394006563989ca00ca93bc02124ed58a6b1c85d92c515a2e311850722fa5a26609835d2d0f09340fe568584222a8ab41d1f3011d5a0611383acacff15b431180bd03da07a4006849b2cf559f60bb8b790459))) (q (q (ReplayFast.packedGroup 6 0x3aac17495b70c393fde7fb8d14b21b0a148a692773146289c5558a631d4e29cc33080cf28a6587c1d7987f1d564e6c174955125f2141ca6658eb85e2579cc75590b8bea3ffc2dc55e98c52642c5218a152bd2277ac85c6293216392646789b311023922c85ca370e7a2722c84c8c10421641e108990591e64a02c81c30900c6317e62f8210b20309ec48988f11a5d63fe51c98f113e163f6521905713f563ee2ad8ed331ef3bfc4dc5829b1ee2a42a33d8f905820b0ca339828a29b0a142ba8573229a62046ef58f9808a035c03858f3863e1fe42fa98f2b1ef1cec52a45458a8a2c3a5a5c2710fbe2d2c16058f58e7628bac79c285058203940388009274a022c3e684a5170a094401783f8b1df63bc5588a4313f663c613a9056b1df5154c72827531da63bac72c9eb13f263944f24c5198a2441a6caca2f00c63652c77ca77283e21e452058edabae26b4460855b20ae28cac75ca2315362a7453e8a392b665c9c8778aceb1d3299c534957d139a28c4be98c271ff1639e3308878b1cb198494458e390925e047db884315f637dc40f85730f222fc4c26925101b250aac70ca1d14b229ac7b98a32b1bf27c44f7873b13cd6376c548a96b1b7212457d881f0ece187ac50c9d9144e27d451e8f97060e09d4c5058d99aaa6352a20d44114c5635e6648573305963560048575309a188ac5ec8491086207c6fd98bcb1a71924591904d04522082c68c0d901be113430f852d0d89633e0459186b19b3edcbc0904cb197347431f8cc117722d8428795a91a596326531960f2881631e21694c9020630f2c62ca570e92277ac61cb230c961924192965b1772099cbc2842d07ba04bac60cefd0af962fe42a863f1a3a207c82685090a1e56a4bf058bda89a34b2c5dd65b10ae0ca4660839b18c22c8cc5bc229260a62dc15f58b994f654e639e89d0a9035204a9c58b7808e01c2c5ac16d1bbd476e1d791da92c7258c8a858b3908620fc92c83f1162162c64f195b913f562be39d8a18b15b298c5468a512c162a044fa94ef08b6175c03189ad1276160ac55c56d0c3a186c92594acb15349b454658a784a206c2ab5c02f2ad562965158a6715622a1452089f92a623dcac51c5150f5142fe53490bf14f1628653990bf14c5627e4ec874314a13aa63738ea8b13b05f49ef93050e25599eb78828b00d6599c997589b930260b42545899908620fca4992509b630ca46d85897850a1fa4c16844f256e4be45fc58958ace18ec2fc8590b127036c6cf5755890e156c0c59754b123140c2a8588f851248eac46c09500a9622eaa8898eb11329cc53189611501376e4ec8a0f2f9228f44788ddab10b2144659587fb10a620cc3e987eb10761e418f9882b10b6214546987d904e29cc5318a81283661f4507588586526212c43c5ef30e15d566f8807f06025d544a448c3922a230ac42d879310715d42b9922d229a62060a3800cb0ff501c51b9409251131ee2438c7ab0fb033c758587b8e862742c38c56d30e216e2c3cc31f1d560a14a3b87e9230e1bbcaa858778242029ac3ac009011d5516aa28a1ab0e717cc2b68c2f30e316dc92592f8b0df29e43d68a70a5774aec4fd586d94c21eb4534586b94aa1d0c4ee58698f864ab2c33c5c714c561962b386451bed618e41f986310855e063cd9780af43606cbd042f585ea27dac31d2fd24a14be630d92f90c4561860bc822cb0bf1da40ac585d91e62cf2aa6cb230c1a1e64aa6585ba3866166ab3861caf370194bcd50358102017481a58578fc6183459b89a4a4ff18a493f48ff84f620041b391c9076223fac2ad2b5108d614e3ce81730e256146591881702fa1c4ac08ca97287e2a7cc0889f4b09f28c46a789e4b09b14e42764c03a1565ab45f88c031049612e54b9849947a283c6ed89d8b08f2a5451d8a0d1bb6275ac22cbf1104a1c4c11383a4b087007c2765841824229fac1fc17b29c960f632297acb077212c31f908f303660f42ba8d1d108644ecc1d9250b07b18fc4258df6b07714e430f58399502298c51e910b13e960de51d82ff141960d650f8a1713fa5ed450e5833943650b42bf58319bf62092a49c02f292560be1f78846b05b00bc00484e5017e188ac15c4550c3a60a611380d9004544c63b3913091af100c202823101da235ac13ca0714063d1c4f04f01909a3c02c12d70b09c61ddac11c9ef0d9a27c2c10c7e3164618344b352af84ea33ac1b1973f02b60cfc12c92aeb03f2c8c40d81772b453e5e51e836313e9253e4a789f498df09d45f488fb29de3e5c637581d8a7a14e4228800cb03700bc01687ceb033214c659581784560b12c0ac85322c1604e82987670c82604a739c7c31ce5604e057861eb0231b54bac580f97d2582ca7752fd8a7a4bf268cc04b1a32188c283861cb01b49dc30e580b8dc61fa44ea9809a38649dca81580784362c22c02c78120a61d9c40680af0c4a187aa81c4eb2386540c9cd580382f23dc2c00c4952a0d5646aa7959100195ffe0ba800caffb191c99790531ee2086c3bc57fb89d2259abfcd435108d035606a8d2cafef13a44d257f59ffe1872bf9c8112fe3289c1b38a3cafdf0c9c0b682c6a99b0c9ca6657ed872e557abe4d43f2f92283a59bc4e3166d5fae3e78846afd30c844ea82e6afcf0f8c01957e5944e472451e57e39456299c53b8a130ab609ec45153c99002) (ReplayFast.packedGroup 6 0x38844f9523ba4760842807ca6913d2280cabe807f315d3786371900e9a57156c2e1812100fe0bf468488f111ea2ebc45789151bc202942d38453001e34aa27bcaa909ee579c51c9727135a23cc5378a23082657a4c8a8d0914154b66a55870c89ef13dc96c97a9063e63be2ff87f8b08f15d42b997ff16e55ea6bd48a26b067018c184893d193a489a96cc4f725b217fc5d6989ea5b34b64513580591e6230436a9846a5b36014531513382ea2dca807c17b262a2ff45b987e70f2a540a7a6d4ab182b55d44e3d1390ef913de25689c71d4e3d3460a98ef143e56d451692d9143a19842e18a17285a37fc4dd89b9137e24ec4a28be912be60cc6f085a3102244cc27b848b06f2403ac77cf4d31de4b6618f8285229a519c96c861cb1df271c7538aab2c163af4a2989b931cf2fa4ae84c1594d229647538a5b143628c41db8c49137e257c330940513360c7c142914d0242519c60a86a09e9b271c75398e71b162184791918b250a3d3431495d931de26b44d987db127622047a39270b1cf286c50f95b5143a285c51698e713c548ee36a88c0a40b5cf47a6d4d5146a27b49d08a869e47296c52c8a3114d227a41db8f671e4631224e3cf4d3246104cc8a991f13fa287450f8a1b0b86285ca1695b505fa01fcc8787e30fce15d42b9800d02ea48ec388832b22ea114c4e3991d0afa062c3f8893710862bf4902590f88263aa4c8b8413322a647cc4c990f0fe245d4c8e59239e9a286c50b95b5143e278c883905712761f644d695d69e9b104c7a699152f535ea453150ffa80a29cc87f9594af5359444d6893b11ce582c4fa94d504ea5ea2c8ac31f050a48eca33914d322a64863718d989e9b104c4cd8f4d0ff2647cc8e917530093ea60ad8fa8b23f499c3f18cd70aa614ccc8d591d899e134481f853d3237524c4234f4d8826266c7a687f1300a64643f385750ae648ec00659199d52643cc8bc6e330125b72c87cea930be6454a3387e50516367c00f801d01b61e94c87861ab22b187431192770a0e196c98387a501ca0b043f2828b321f5244386585f805e606c4238109298a187431192770a0e1e9427686e50e196016a6a9804b01f1f140195805a50a5944c0789ad121a24ec47392712c165ea681c8e211465452e0a5870e933755f45018a3105fa266a7a6c4130fe61fd4421883f3132170417883af04aa1b8c4cd83f3020604247a6832b035e452c3f385750ae600340ba985f0e1d452e371980929ed3d3637182f110020e9c19797a90ab215d42b9914b001a05bc387871120a6601422980e9135a18947a657a98dc6200430e86230c4a1d9caeb870f135a26cc0ad88e711025ea2c83d24f13c5266e52d8a591462280c567873b984e3422209caa90e76104c5f38a2713362a32c58c56d0be616e494a884f24e555a69368a9693372a5c209873b0be6266c4278a63321e2aac51e95812ad162be13d82f3320d55a6c8889f5175a49aa4cdc4132ad21cea209ca8d144e2a5c39d98af10b62e7493686cd10021cecc57885b0bfa1fec1788329065a4a14209943f31621f84476899b13b1104e42d85fd0ff64214c0a83e10826153401958afb15e2a32c89c8f304f6380c460833f007a050c0c792a6b15f289c54b926d315e2a5ac88c36704ea640a684c27b05fa3422c57c73b0bfa62bc3f9884f321f1fe4192831f296162be53986cd0e7617f44008a630fe6213cc578bad1bb563fe2fe87f8b15f2aac51e8a0f23ae27d2ab4c5f30fe554e64e3874914314e861db990295c33ca457083408e772aa49d0873b310a55a4194832d14c662bcaf394070c5254e2c57d76b144d55a69d08bdd0e772aa454b873b151936564d989a3910249ba39dca810e76365418f832b14c645d4ab4856d24c6499c7c398af0c522004bf989b31102268ababca0124de28ba4d1ca3d06ce268aab4ca270d9a20046ed4d95951a2a0454b8d95144d4b6631192770a0e4c1c96c865a9b2b36546a8926c9b2b298c31488012fe626b449d873b0ff217046ca82710fbe2d2c13d94670afe015c1618227260e283c8a6861c9b2b298c31488012fe626b4366943f11811cee6ca95690ada498c93395e92ad2298c540873b0bea13449b089f5250a18a4bb59057142d55a65408a630c520bc4ab48a1713ca28cca6a9756aad327d4314837718a255a2b92c93b220d36566ca95e99446297cc7f8a7c9b2b57a46a88a6315021cee39d8a21146e63c44f7473b8c5236544d6873b2e493656314893b13ea441c6ca55e9950257a43ec88011436285cc74d05713c557a653195e90fba608cb4dd057147957a653195e9144e09d44fa55e98c52575c4d688c10ab663b44f555318ada17d40198109021a5a6c3114d0b942e28dc51d94d51a154e869d098ad31d662b454095e91456299c5588a412a6252741959420abd362b45408a272bd252c419298c8abd30bc418f832b2bd263a29d0ca812742643643087f49ed73dac4dd58ad86520cb4a2553a1952e4e845544f19956229dca0f8f18a7436434c878a2714c618a49d0976ba50a27d450794ef06da0bdc0318756a743512cc56856d0bea16e42db976b011a12549d0590f9556298c3148a27280a29cc33089f529de3fa46de89acb21b643cc868aa8b21f1fe42fa98a8b21b289c7538aab14c62a34539987d321a19848a68285019e514cb0f83af2386)) (q (ReplayFast.packedGroup 6 0x60ec92885ff0a66132cae498e32bd31894c5055c995f614e4c5e864b31ad333e16e884915f6210c12a83af199e4b5c1f9810931b618fca205531b1c227aaa4acf65184e399a667c2dd10921fcc6f087f510862becc1d989924a2606c661965b065a333c20685330a725f8400a85ff1046132cc6c94c12a5648162b986229f035d64471492b947263d451b44f7940627847c08a06882701fc52c42dd882613dc2b6892b0be662c45f387f90b720bc403b82dd063e481437198731c221fa2902caab2a4a289c7008ebd937623cc7648a0e85bb13dc209892b0be61fe42b685b91d7a0b74045911ba6461fa275ec4f70ada24ac2f985b900ee104c3fc8be731623af437187e9009a0a5c0a5870f0f2a53c4bfa4ebd85e24a145558a272a4a3af470089f513766414507492b89ee446c4958329065a52c44288de10fe524ae88d84f70ada104c495831f22ea48143f885b90b6e2184c8f987125f23e1c708849518e2250275ecebd13fe525492bcd4d1d91481649584f70fe617d46f0911b0656627cc754de1907e618c42192570f8a54c2678d86b153524ae88d84f72b922aa449587f130e124ae6f084f708261fcc2e095c922360bc42b68cf11255378627b84132b92618cc598de092574814af4892b1436296c5188a6129aa0edc488c1211221572688d82f109ee15b420985f50fe616e42db8077092a124443092f92b921b8c3f4827105ba0134006814b0e1e1e043b38847075e2aa451390ed135a23cc1688a0eab9334644a084ed2646648a902d8f114d1386e3868e1b08a1446e54b84f708261fd4902911b1aa2005cae4989f2ca305ecad1963d883a076aae4cd51002e5724c4f55d98e862762ae4d17b02f6076c0eb826503614816c86911b09ee104c3fa856d10a2646288dcaa909ee104cb288bdd1aa2446c3fc85c114c62a04441c883144d446e27b84131aa215b4678c6e330121fa45b9814b001a15b4028804d1306446a441c6291d4e005c55589f52a4a53bc1b68275135a269c441893b11ce2e9450780630556160c0ad845312fa20bc0eb8711075e065c3729740925757a44959205143d24aec78946f0c5257644d689af134e26c44d9893b12f22e944af88811f1a5704b1e86670daa1eb4ae4892b220e285a495cba51b4a5d641e4855d15c624ac7d681e319e163c652189fb156228b4c788a86aca32aa45318a2713ea5354b288275135a64a4473980ab25327d413a969ab017388451a4de18ada1b8cc0487e916e6052c14b8051009a260c2528ba289ef13dc6f0980b324f216c5ec59238a121c32c05caa914e6104c27b8de13016648cc92c3290ff217045318bdd229a6484a928ff79502582ca0d8ff6b247602c20984f71bc2298c1948bdd2b3164560bd95a2b0df2964a028d369a1b158c686517b82ea45eaaccca27280a156cc378a7d14165074acc8b8f192961be2ad8ea71502283ca0d984904f63c6c3718a9eb01713dc6f0832917ba2aaaaf3c71108ca4dbaadcc5110e1937865548a7313ea289c27b84131bc22e744288ea710b60c8c37a8d8b21c2298caf3980b04ea5494540960b2836146c68a4de189ee56e46f04637aada13f431b55b9944e5b4c555885b17de56e2c34c32d22115b4e42d9085302a20fc3f98bef07c217f46634b2f80c60bdc5974de19552104c37a96d31d4e378437198691436287c50e9849145961a653984130dea5b4c6f086e31d4e579c5318a813093170c2ad86290cc24734ab955e7950e29a44fd93a18c5244566b789ad127640e26f0cea7250a378488a8a229bc34e846f08a6ea743612452f95e7274229f2c24ca630ab62aaca92984913722fa480995ff29d5612668a8aef140d5b4e27b8851108620fc3f987f517de333c1f085ff30d20054942946f0f9e27d429984cb08a629ccb6997d186da289ab69c2f1127a296cbe8874d295d4e864f88a9d1416198428d8c94a22b287c50e942d145a403e51286611e353786af28a0513d629e4c3796d289ef2aa427b900f1bc20c7c1428bff229a1fe4a3391149bc3289c51e841309ee403c9d08ea7322a37845558a971d7a1b8cc9299231b0e26ec4799848b24b1f746ed59238f563cfc47898489bc30cac6f099178bfa2eb2c8ad43f32232a5c7538aab2a4a361c94d89bb0f02283c13d88c1300a1b2c5fe5755947228c451989ff145e5d544e453a1909e2ffcc8b500fa01e289a5fdc0630b9224ec4738bfb1f520ab2807ca3d29aa648c20984f7201e64449d089f50dc63d3cc19897d064a43843fc87f50fd21ad414791c3001960ce13a983314d14e86a6a8a6313ea09d455595251b0e48ee4dd88e71c41403ec918ea708264a1480793a1144650b450b8a2d13c627f41de923aa74328f453989f514c653543719285306548ee179821111e623040689150a01f4a14c918ea7201e288ca168a17145a278c4fe8a25077a0bcc91d500f947a648c53993a1322a403ac91c4f708264214427883f0fea1fcc12a85fd322e0fc41928cc6b23b1b14b7d861eb22f213c3f985fd210a20fc12a989907e61b8cc09870d0e1e52ac4e3591593e25ea454e591194b2287451989eb2f5229e2c87d4ab1fcd62be9428a59143a281451989eb14f253541d89902af530edcc8853a1a50a4e8450d8a2d13c6475e8eb89fca743535480797a9142a4e844f057a98ab6342447888e52026) (ReplayFast.packedGroup 6 0x561aaf6c58f2bd952e608894b8aa171f8ca8555bb8ae656eaa2cc29328b14f6600593d8a217176c88552f380164bca97dc68525f5489e13a92269b0b173c6c2528184e64a02020c55f00813e6e0d38f9a9c231f9c7084ce38b8a338abd8c7c52f6160563409814ad5715ccb55555d8bd65572a5ad4b5167d531ea6391c2a88f2004a23551b8222546aa12c2892849410e11590429a431bb469058538aca4af29fac32127e94c6e28a931aa59b1b9c96652e98ace4ba28c8c2852321330e42c8cc2ae67069c6275675867259d2ae1c6e730a5423e33a908eab431914b994ac785322b1aac5c7e32b15518e3f595c2a6ff14eca3144f185124dfa273c03109cd10ce2788432a30b163c8c25455869a56828a9c82728a916ce2d99152a2cb08ac8b258eb84ea18a440090611add638e07a8aa6b1c301943158f9cb1b7483c0cb83ef2719046633181190d41631e1df87b71065602639c8a36aa5f2a7439c8a92a53b198470c4933a0c2575a16ec06319c103d616e80f5253a24cca97900f31ba15b42fa85b90ff24be48ba926507521342a97c2dd01ea4a7496b966131b554b60268e0ca53b4b5c42a863f317e347440f8de515ee036406f87f30c3e1b142fe8c7b89d21542499c2dd01ea4b5cc6d89331e4e289c54b880518f53d3637187910e1a37a67a6870e999f0c9465c493385ba03d494e900f095a636c66792d7280a2a045138a9714c650fc5398a3d28362a3440286cd02423b4c4dd89bf12762514460895f1de6168c14082830d4637a4244886b1265510e1b18d5aa53b636c16e80f521c34b5cb30500f8dc61e44b77870e98f72a04513943f14e628f452883b718f53d5e1db8d871eae526a7c2cdc712253bfe6f0861b29561c4438a87e50f3645e26f0c7e30ae62dca07acf8505ba03d442a8857199e378477f856d0c3a186cc638f2300964c8c6cc98729e4716e494e85be9dff37847c282dd01ea21548078f231dfe289a791c31f050a45343fc861d0c363664c7c9265291e0b040bd8709209a5dcc8b84effb1b60b7407a885510ae3bfc51983b72a613bfe07a82dd10ae2154c6d8ccf28e23c8c80794051bc23e1477f86cb1e9e362c19290e10ff2187430d87e90bfe0a3ca48870d308a2ba43cd80af09da0244b1c819b05da0ebca2989c11102510c36a8a3b13e63d9453f4effaa4a156ca38952d28a626e44e0888113763bfca21552daa5a0edca9798f713c93bfe77f83251b153bfe2ad894500fa25d44a2855b28e2362c4608eff21c25cf4140828313e6186c33084d30b4660243b158db999e2aaa807ca27199e0b7407a885510ae51c4b3a900f28a6635e4dd98d1928a3c52727c8191c9e41328f7d8f90c393c56a02943f14e6506c78a500f94f22a745528a431f42285436a900e9bc33e146f091ef0ada187430d98f9318e0c7c1429477291e38340b698cb889e1bcac63c56d321662aa8f7cde11f0a47bc18f8285229a187430d87e931f2113c379814d058547be16e80f5199e371c42b947123de54945138e01318b5f244dc58b994b228c46848a02984b2a04a1f8a73147a506c6128a0ea3df29e45168a431f422854807c27b1ed741246844de19f0a0b7407a88571bc215b430e861b1aaa3dac00e9275017e16e42df802f0bea47ba6f0cccf05ba03d442a88571b8e3e14a38944b155654946f0832521c2187430d8d551ed6007493a80bf02120ba413897411446287c50e942d201d3daec58882501b20e926f0caab250a378479196751ed63802c58c5090f453e16c5880f505ba205c40d8b230c9221547c2817d0e1e1c543f187e50dca508c15f82c508ea00543f898f90c4649944a08535099d3e16c5880f505ba206c312885510ae333cc5c98f3144e2aaca3896752a4a38044df895f137623cc4dc8dc715022a5c5318a3d153e283c2ed812104f60bf47c290e30d420b3c03d8665169962e6312885510ae2aac5139525280a62e2c5ec31f050a45343f482c11a8a01c2c5cca81147a506c8d48d86adef17d42dc96f70b6d62cec60855b146562c666782dd01ea215442b987395565986b308a26ae8359845554f6b9ed654c2b30ca3d076e510207acccf05ba3e4407a8bff0fea0c94a584f918c7e62fc68e881f0456632c6f298d1074903d666782dd1f22207c6fb88230fc615643f3856d06c21fd43f985c12e8253d4bc098cd17e203642268031164e4d6409a928505e251c41978de102de59d4791871102b254c422981892cc25fd4a928e010cc226ec4dc89c111e6251447d8881059e19b42d18341067e510c506807901ea60260f0904eafeb27ec7b98a42a17f42fc4fd574185ba37dc3f987f5103e208c11585730ada37ec3d18b610a26143c696802f09565d046f2832b22e15d0619691709f23333ca3882dd0c4a19243258b231f2253d47db98cd17e2089c82587150d961b943f98ccd0bea5d027c8c2dd199e5fd469398bb1f222a5c5138dc728e2376abfacccf05ba5fd4c0494b0b0d7631454958099646596c11282290c922ee41969785318e074abfacccf31915d0694294051bc23c8cb3a95310ab6244c45189b9126e514c2bf806313f55726c5c8a7c9bc3286c50f8a1d285a285c51689fd0cc2339a667c2dd10921fd466792db06520c7cc4c4ccf85ba212466798b305ba21244218afb199e0fc45b887f526c20c946c087f31bc2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ec8dc499b94ce21845ff899a95c3266c533457ba29a648220ccaa707fb638c1fe84190af6289a2e2c63f10aa1e4440f457b8cea19cc33b865d0af62a5c2e2885b17de25f23fdc32d0ff5171614c993314c61b54366885b0fba29e4558803315262a941b68f3d14ae338c4a188e50b8a414c09594f31a264fd450a45c590b63cf436592d92ae915ee3ee86750cba15ec31f88551a3a207c1b085c514be2a7451c923b2b95171636a88e90f222a7a2bdc7dd0faa19d433986770d261974570857b00662a7451c8a9b045e56cc944928b106218c431989b917d223ec79496d70287224c46c81428af71974349867515c21b2c3ea86730d9a1b542bd8aab2b9617144dd894517ee29dc6718a5497ef572c4dc8be9053243b43c0870d295657d454f45c5aa6a29b45258831171e338a2bdc6cd0cba1a4c33a8ae105320e9c3ee86cb0af6572c4be89bb1372239c5f485c50d661aa44748bf71482305e1b18e2097ef0a641b690ed0f021c34387846f08ca056c0bc816f0556008c0068057016603a2474c6cd1519171647385fd05321fec17883250b8a23a4c578a7691d323a41b68bfa8b8b2a441b68c168af729e45218ab115260d8cc1940d181a241d220cca97144e638c1fe86750cba15ec31f8855103e208c2e294f51772143cc5485fd0831171642a863f10460d8413a8a63223e29cc2e2880514ae64ac7c0457bb1c60ff455486770ce619d432e857b17ee298a2e2d3a10b8a29425fbc85b17ee0cb43fd86af0bfa005c0198265085630f40ec53a184ea156ca0c8dc297ef20041b68275053225f47d08bf729e515ee13a869315c24e8453c8a3314ee201494483b706c618c43198ed3137626e447388c117d223ec2af855d0af63ca419f82ab111e04e443753a18ab609d4c7d836d1002228c47197411f0338845214c179c4228da570c275146229a45338363100a4a241db928b1da614044dc8be911f62b821fed8e307fa2a5c7c09933144e29cc60b8f810d9a1b545318eaf1d5a1b2c14c8d8b065a64d49d08a87150a29fcacc8f4f2ef21fa414797751d894e869d08aa8b26b2a44a039114b1431e447d192ada2721de27c0cc17053261ca60bc6d50d121a2c60b885131423e049569933a9ea4b5c6e34f819f022892c50cf8114e14ab642892ad0daa00cc1f088410f8a2a8caff9114a55b50ec7c0cf050065305e34586890daa1b34365865d14c6305c4248f811442289477c80329f0321247c04ef98f221f14a288840982f298c5548a810fba5a6a474ca4114260d8c68943fd952e638c60b8a73144e298c4748ead0cba628413a855b280a4ab496b885728e2244c4a18f8300ee3be45ce83fcb143298c4748ead0222043c77cc2750ab64ab496b885728e2244c4a18f150646462c77c52ad9552628454048e9944e23a45314f0587c2494a474c8510d161a2432e829911d2330476880332cb64b5ca7a885107c22104124842b08520cb45dc839d22ca061c284958b163718846aa913a91d3501413a885111d229ac53b95e500660db41f080631ade3fa442089ad022a09244738f05085523a613a88510ab623a401992ad1082464c3e2946f1546244c49c894314263e0c1918b1a91d3156c13a836d1002244c3f0894311da3e0c03b98a1006634dc4748a07204e2742c50c55b31d5602e69b8a14982f305c5134f81853228f47cb964323166284c9a4c17982e3e02ba0d8f72b953e0614c9740982f638cc05868b0d12298c32e8aa9109264cc7db836114e6212413a855b326e28d40198c1713fe462c92c89c914763e044745937b2662124b21918b314309d414c98a11c421894471881f0f226042c99d9331479305e6898c1720bd64ce4249933231664d69358a8cb2670d8cb2159318bfe1fdac7dca4114ee63ec558592b91c631dc671580bb016287450d88093255602ec058a62b25f00240058296b25b143c2a9592b942e56d450f99298cba21e2c76c8092bca29e49448a32b017200413a88090532602caf298ed14d5602e14c94d5100209d42ad88a331d6238cc05591f8ac212246e15919844e1c52c2dd1c3001a15d4c2d59138c82414ac85c88b111e21a4463805d054e0aac1838168b207536455d5901878e644aa46c377320522363d9888ca82f0a4ca0b4ec3a8525232685cec31a15633e4029900a8a7209ca2958c38c7e630a843d08703092cbe1398b2ea29b15b48a65851800e633a601d851180551163229444a70f04449c3481d903a38a2ac3c28b2b0d542e377950a808309e40205043a2ca410a967c291259d46461c79190b20b1ef4bd158f58f7a213c442c675107d14a6184888486d714a41b54d238ffa348aa0bcb55282d0f0e3ef83c29c371b9470d55cf803a573a72dce5b00455f5e2b397d6b1e7209cb17445d817a1172ab1d5fb2ac548262f09208aca30c6cb2858c390ae630a4b1c2f312c55b4600e96d0ab2b5014aca55279d86549a843ce25210d63c62fc90168967122c25958e18b8663827abc8051ead633e14898ceaf0b1914b7c56a1a2ca5e12b44c2872d11550e14996a0a88b550cad053978dda5112673c55b19cd4cfe0fc933ea70f00b49cb536981ca4e1a40ec81d26d131ae3158c6aa0630a1c818400185320002c09c67730255ff637197fcb0a36144c6657e987ba5fa2b20c3d52c812ba65938ae8ac630084b185587803e) (ReplayFast.packedGroup 6 0x4a26275877ea04b1a2487d84e90f862db459394750c4649dcc5183530ef503e65408aab14c62a3431480f914de507443c8a3881f303e453948a5a4ee628a07cc5c30c521ff481280cf1892229407c94f312b9497614a8e4b2066497c02a5253851a0ba492e82eea04b156c3fe85c3204a12cc0678c491a2a09048538906a47720c441683af23b71eac76e51d98ffa09cc1de82f33211429e330855b0b861c6c85350258cc2170c314855b0ffa33744d689a7136224ec4a29025174a257c60498c72741465e37791d8a2235e6c15250e1a82629a45438fa11562285475d86291fef09cc93e4ef9ad4a26e269ec02d0176187431185071cf249dc32d835d01ca117458d84ed001607f258dc4eb03f2003254ec0f50cee19cc4cd86750cba2c6c52f8a6f153a282c2ad957119c726ec4a290dc96372aac5398a0f14c6156c4748ef693370ca442d8369050a4e8c17386af222200ca0a1c143144d20d618f98fe8af743744fe414393ea20d42bd8143152d15ee42a98cc828703d432e8ef913361b54ae589bb128a050c18f98ff14c62944671857b14e1050e4cd80f50cba3be433a95cb137223ec5f489bb11e61f7462b86730cee59d4c5c8b1b146629dc01988cf23920d9c8ef8f29045e18c40a1833e9637197433a95cb137623cc36a87db18ae19cc58d8d3d14823dae6848a129a7b59d432e95cb137228f447d8be90fba3ca436588cf23920d9c8ef8f3f0c620cfc3e9822f02852c6e51d99111545266e77c80f50cba572c4dd894513360c7cc7f8a6314a2338c539499b81ea197477c95cb137623ccc5c8a730ab63bdc5074835952e27d407a86750cba266c31f885522c6371ca388aab2a4a20d442a863f104641345b0916301ea19dc18f914d163520d6b3a98c51069266e53980f50cea315c53186730cee19742ad899b0d961f7436686d70db2371c51b8a9115260d9c944928b076e3b4c31286310c661e044dd89b921fa2fa447d8f29067e223c44581dd10de22cc468877d006a6404309800d141261e4144816d29b9315e40088051561266e53180f50cea19cc33b865d1a7a3be455495cb13722fa44dd8945147a0a1418f803306ce4a24945946d0c4a1e044cd90fd04a209545c2954f00ee622c62b8f829df303d433a8aaa9def201413d8ef69deb18a45d78be9232e48f2751c17b22f62f6a295c52b154d339e591861c993b2a844038f6a97b7076c0eb82450361268e09082fd1a12340c892499ba7160a141748fcd31162c9c751452b883203d432e852b13361f5436587db0fba64cc4fa8329134629f452f8a6f2af22a6c2e18bdd153a2f6c5d78be90df648f48fc8c9d15112f6e4a189b90cda55c48ed8830934714ac20c899b32662aa420c852b133627d45ed86cd1dea268c50e8a2d19ce288277acbdb0d961f544748a7314c63bd4acc8a869deb61245554ddba4a600ca4cdca9713ea289cc5d8bdb13362aa44d1ca7313462aac673d8bb3249268e53198bb1502170c5558801050a03d47578ead065245345468ff7019e5494a29987f1d560ebc3f48bf90dde043c0199551224246e429b94cd0c4244e428a877a933762ec5548a7317b603d432e89a314c656642ad8801282a266a4d1c80115022aacc3e8a631412156c13d8ef51929266e4618a148a572a5c513852b0daa1b343ee87db0faa03d432e841913463ab46f18ef913362a34807943b14e229fc55295c113762514336807717f2376cc02499b81ea3abc36686cb0faa1974430899b2c6a500c5ff8ce7146a290cc248a4099cf1b543ee86cb2cea339c5438a7f150a3b4c79f89b899cf1f7401b8ab119ce284a77cc9fb13d248ec87089f2934703d432e86890d163be44d1884925b663346e349a381ea1a2c34486cb0cba551c5358a3314ee5e7c95a89b313462812aa3c6cb14c64ad4ba08a3ca56b0c7c1428d991e9e15cc95a9546ae831b543ee86cb2e82281c53f8033150a0ec43e297799e7e23c468457418fb6170c01b8933142500de2e186d90dae1b343ea83670c5220444d689b1127625144af923d1a4a338c7c1869f006e13e40024ef98daa1b2c4f589e913da2794c1189f3006608bcba089f910923be2ba0c5c30db21f6c3ea83670c5220444d689b1127625144af8d251f06168c08c8037209d58d6c768a76a8072a445498a372c6a29ea295ca97144e1064531940314e614ac07a8ead1bc627d451e8a8115562fe440283b7189201dc4dd94f3928a19b2a01c41901ea298c295865d1a79376e19580f51d5a05ec8bd81b103a644fc13582bf044a1f945fe4d3d95562014c62962e8a5703d469e852a9a8f0fbc9c54d3d8cba212469e89f510922ffa69eca73150234f496d8d27153e201c6ed4d3d8b86156c4f289e1126734dc6a38d088a572aa407a865d0a5629cc07a868b0d1219744998d3d15014fd6c9098789a7b0c7c2ad88010c52170c01983ef17f201dc2d2894316972ebc5f489131a7a2d2a499c55b100227b44f2803329aa18a42e1822f102224cc4d689b105060a044a2895f2743168c08c904e9b2b20ec019819b05da0b9c14880908a572aa44008ddb0a5629ac5198a051b2a5e7a295c8010ab64e845d685c127ea27fc5039645119e048429553f58ab6200446153a193da4a143148932918709ec4618d36a47727ec4f689f90c5263927c0c8012392500c4064bf78356)) (q (ReplayFast.packedGroup 6 0x507442492da92c331443f5852b00f20a1c4b087e30dde1bc472d8a8110c2003453180bd0b86349cc41942125c618a49ef95111b5a304c7568e4b07f5544605e828722fa0ae427180551d7e188a9efc55b0fc64f7c8bf805709c6349431189370cba2e9463b96cf30154b8e9098181044e46ca72dc3911cb65e1c0064e5b964631943cb8e5a92c331443f5852b00f20a1ca8881f92e4a5d04b57815912c2620c0d7825104a61e824b0ca630f021fac295828728460cac1b082c300ae2a0455492e312c15d063f5852b00f23144a88972510c207e40b6817131065d7c95f98a30a122db4757861f0176433470b82b70fe95c960fc8007050e0e448c4942506ba02d457b91c72a0a5d7aa88c7eb0a56544403c56eb89c645f2b52c7a931462d8a760cec10d2153ee2b984eb1ace5ac4aba94fb24c5544614395110fd13e7634597dc98a331443f5852b00f25a947ce96eb2e4a1b9c37287e30fd614ac03c87bb26465d04bd89437004249dc8d38b3f0a6e13b2bd8c6e70dca1f8c3f5852b050e0afc8bf87f9071a17fcb45846f1d6a1c542879170ae8302f4143942306561fd41c6968b0d121a2c41d803306be090c12581d2ae4b5bac37387e31f3a1fac295807918a25a94991817d0fd614ac14380bd2d165a2434582bd31195bae3f5852b00f23144b5287bb050e1fa42ba96bb964e05d4b5b50b1803e42c2b5bc70f0e22144cb3790b1803a1e927cec7eb0a5601e462896a5050e0c7c1f4923317f23e7437286e72646554405e963121620d7a7cec0790fd63e7429556a58f764b9ab32c6e3050e05d4bb34935850e24d2a88c575232e00327cec31f22f63e72a1bc2872d1602f475f96890572015299cd17d004602d4b4452d9850e45f48bf82c102fa45dec7c96889f3b365c7a78b2498a331443f5852b00f21eec4308bff15562a04a09866131ae63ca628c0790fd614ac143887912692616371879309c655d4afa8d6729f6430c31180bd2bed258e1959314926b2c9c63848798dc60a1c0ba81f92d5e1e543c992be8f770a1cc6683912a8e1c843dd8879102e192c59196b7238e15d405e91b3180e07a448dd5110e2921e61c88c6517e21e6c3ce80b5257e301c81881f307f60444017844c8f771c841c88287063e45ec15f96b717e202d481847218dc61e44b5b870e8547314483940f98dc61e4407c94ff10362c8c0f895172a0a08fe308835a81f31e4422a90fd126a4d1203cca73152e2a0451e87eb0a5603e403c891b0f56298c2ad8879104e2aa431489f506ee4b64139823f0546197c3318877130a1eec36a87ff20c243aa11fc235048208fc4b142a384e60ddc31485c305e63e74413855b2672239c47989451ab6431c2d1872111821ffc8bb82a312b54ce6413895d135a04648759176a5b318a4c949373141d45de34f851f22ee1eea43cca6325b22aac4fa86610c5221e296cc7eb0a5603e403c8aa912371eacaa38aab2a4a1b8c3c8891b25b21dda03cc07914794b9e371897316b21a243e197fb09d220fc5b691078efe2c9c99c4973a19643eca01803292371e4437195471f461c34232846f2cca4d14b75407980f22a0248bd03303f901e64fa87eb0a5603e448d954700f226b453189171551246e03c89bb01f21fac295891b13f6198468a929d10665dfc4fc89f3075e27843718791051a3d3ca0091972d46003248dca6300f2246c4dd89ad12e6245c55849739a2a2aa248dc07913761fac48d852a927f1fe41928a0e92372aaca0d929d106624fc54f49178c52415c3ec8cdc8b43048418480630b86156c03f91251eea22a457e8c770b42169a444c6e50019168638f85a124051d3e14682e6837f2ac4a0f92e680f306fc51e4005a072400c03c8004860f335c2a940138026222422f41bf93ea441c54080f914c61d3c3a189450b8624ec18388e7115a1bd4a1b98392836018c090903900f206dc313845f014e245c0df886904ee353a3a7ca810b86251449d855b0dea1faca1b941b20724bac0db86270e9e117c48d8972a20f298c07c87eb0a56551c5548a811276441c4fa40058c4e0012b34c0b506bd034613982f301a24762b1ac68b07da210aaccc9cd060e280cb34827320e955c65f4912eaa8f2124a79cfb72f024d1207cc9f5151a03e451e4f838c56047435040f981f229ca7bac5c322163dd47c140f9952e03e4935493f875e583c1468e452802465c5918797126b138cb5188b1a34e003207cc8b114c62a04a0d8c6b0b862a5c555893f121e25744dd929d153e49b4458941b152e2aacc638a8101f21fac29584ad29e620cc3da81211cf63eac1b98934a9e70ebcb07828d064a3914a0082e905ce2c8c27195ab0122066ca5a493f8366170c2ad894525d624fa458ca8d13ea03e44588a3ca22735147a748b1950222c4539493f927622b447385289163298c4248a9711621894411836124d6462c5079643249e197488948b1a4d640e48c5893f141e22c403f910aa607207cb5d882081f327d43f5852b06724c0c07c8aa8a6074c0c55454dd87da500a981d3031519507681292b596b2500c01990cba56a0a5405e90caa607298c3f593030a555056016868b27425f72981ca81147a578c1bb9725135a4c0c40a8a9f0f0240945ac940300661f140fb92b5017a5e9aa01c02d0d1602ecb879607001a4e86275967aa56b1f140fb97b10dde) (ReplayFast.packedGroup 6 0x5a6e2b687e9052a0a4c6cb87f3001a01cca2786870262023c2dd843f0e1a2fc440c881722e5513e2b685b70b72111c583cfff0c4503e6002856d01f20a1c7558c710fd2465c72d800d2e2a02f4a8889830d0e545401990cd03ee46cc8be838d09c65a943bd40f994c600145838809150218a407c86ef0de20034b8a80bd13065454555944f1b5a39e459f544f817a260c32e86871d8200cc1b081f7236550761138186a19f07e486791810ef21d3c27482550fa54f7e1148186a5d715b42db924b0c353b0640487fd1aca5b3a07ccb0701f200142b68ec1246e4baa99ac24903b14bae2b690a7a4320032760c809150215b427594fb0f0222948e186210cba593c05a81f70efe095477e835704e20a3476098fc9dfb08ac1d64ec1901247e44d38ba52d9d2c1e07c80051d82508477e91710fca2c1c05e90a713060d74b898dac9dfb3bf48b84ec195523b048b8d79526053b060028ec11dfa1f9437786f1001a02f485391b31b5a0d640fb868707f5429e40d934509c6469a77ec56d1b7a1fa2760c28d23e60c948cb86f1001a1f3405e808b07ce260c61e82ea9b7b15b41498295001a13ac6de8af7102e41026ded0fd2e9235da07cca63000a1b8c8f9856d18e209c407c8dbd13da28d45438a07077a5232742c32f0fe936f607c80050ada31c4138969b13e903e607c8aa89acf1b8c6b391770c41256611f95168f1310b41eb9136800b001453943d18eae2042067cefd1e8d01e67429212800b01e4067832917ba001403c80cf3176298c54085c306521fac2958287070a0b0402b829907fe0ce41e886291a4a24ec4d68a8d25ca20343c4941b135a18a4408880d0b86032c99a43d180f2033cc5d8aa8819f01e43f5852b019e0f4442883d910865e84420868923263b044ac885107b2210c660c65d2c4925661ec88510716491c324936710390f4600280cf22e2001403c87eb0a56215cb2d838b248e3304591822507a2572419696a1085a0f5c09743d194c601e43f5852b10ae491cb2d8b23044a033c5558857248e18944ac832d103a0ebc33085c330460f446de89ba92b3170c42b92470c4a0e2c212842d075e04541e8c66112b2608a067c00500f21fac29592d7283a001403c92d71502298c55487eb0a560f445558a970ffa283c54689f5019e429c68a43d195020ffc19c82c907a60a341918c052e6e01dc2778aab0c52170c3fe86610cda250c4a28be912ba26ec06591f910221a8468a8c49266a03cc12083d0800b01e4002832917ba298c03c94f50fd614ac0028e1302ea05f41948287070a0b049758aa92826015c54085c30c52349449b8ba515561984b0f52eb870a0a1c4c2970300462acc1eb83d501ca49ac0194b2b8ffa18a4330883116563492935c4e9165131462ff87f2800b01e4a7a8c51000a21443f5852b07b2210c32e88412f421a248c996251d830c8c9194005952e298c03c94f518a22a04a098aab0b86156c37a95250cc220b44dd89b9127625145f4866d25d6168c24480050c5252bc4fa8d25053e146a002c6610ab61bd44fc8aa31e3609dc0024c5180f21fac2958c5110a20f64865963521f600ca628cc51155526167608984a2ef02d48294c518fd614ac03c8c5129ea45dc5404985964e26128bbc6612c493b063c996a298a31b8c1e9828d0646465c7a782e7001a388cb88838920a501e6539807918a225865468233a4d62a5a08ccaa9153e1ffcc4440799d8201e43f5852b0656298c1199425023220561f4920e846701e419589610fd614ac7608287289e45dc08cca810fd614ac03c896118a2371c76093df28ba0d84af1855b0b862a5c51e8aa9153e283c40a87ff135a26c44d9927f128a257c440827f04fa0bf403f81210232169c20584050466413aa27c7eb0a560a1c1f4938b289e07f410d96c6a89f1fac29583e917f20a1c890835ea7bf0a1c1c888491042208c6fd8b2331a6087c8d991c69d8325846288ec122e32a04531941315565174a928661105a26e45f491f915513b0676087eb0a5601e4143839127be45c455553df800e192c5918171238d45c66288ec100f21fac2958391284a5abcae4866112c2513c2e1800b000e0a1c6328dfb238e05c40a492bf31624624289850f075e51341fd9823006226ec255894527be45c426356af9d8201e43f5852b07220c7c8a68e9a9d83258462880790fd614ac760945d1502298ca0997412f625084314880d134e2e94b578aaaaf630a1c18f9187131e46e489092132ebf0af41ae574190c2349ab57c6612d9d3b064b08c510fd614ac03c828707223b046a286f308965d04b5780bb016a471c90981812312008411483af18ca20843128a632ebe5ec41fd95c90062154cc02898f00ae349449b8ba51556608e3309724b00b45d43f88a97099e627abd8cc5112c25d043f5852b00f23b046a283912d5e02d4c5e575f8b862a02ba0c9610fd614ac03c8391050e0cac8bbd423058205dc8bb53df8ab650642d14ec18fd614ac03c828727be1fac29580790722258462882871d825abc05a91c7030208a4632860f23955c96a928832ad5f0a1cb44835d00420074909966e9d831fac2958391050e508c0bb8b2326725a2463285130a1202ec593861b1d820032a88c0bd0fc636b4b758622837f20b43fe81bea7bf15d43f441bf948206fc509496192c201e43f5852b18a2))) (q (q (ReplayFast.packedGroup 6 0xe2600297a11e4615b4c3d898518e20a547a583890d0615b463882870dc661ec79b964f295607dcafa8d67228a414a7a5c0050ada5a84c554f2387125e8407c80050ada4b5ca7a881d2e9a0f5c1ea87890bea3d2c8b94789ae220e2607c8005065a0e246e28d5131b90e2600280f90f120cb4bd0856d1aa23c8c3418687317663743fc987b0b5e16b400b8bdb02f263140068295017a00ccbad8055071201d2c61c9f9142609ccc6158c5ac9e0f542b6964f1c36099423481d92692008c12580b506b5630e4fc8a13317b0bdc6a758bb800a03e434386830cba1e24531856d30973f74540803307aa07dcb8a800d0dde13ac584877f0f021eac55486291ac62aaa791c00501f20cb46a897a130966374002832d1aa262ac3c4856d17de61ec00b8f2307aa105c0d881d89e4700142b6987b24ee5c3cc54808f1e4616fc311800d016a614421f865b315f145438658a9805e00b405d800d2cf607f4283965cb097001407c87892f420cb46a898ab24ee15b47ee98a9002e612ab59c0050ada498cbd080f931562294b59800d2e2a02f41eb83d5130600cab59d8512d6562a6002856d1fba03e43c4832d2f4231c46a8829531562614b50c65b016a5dd43114789865a215cb2d838b248e2c8cb5082670f115e8607c83d32f420c8c00280150e9e1f342b68d972646054c006844b31ba17d48a0481d90ae207492357a1800a03e41918c05011a0f4c3e6856d2f42442c9078033001a139424d86230c3602d4c61865b0a1a14442a089810f95627e0c589c8b11335346ff57d9afb22a6ac41d6870b5e1fe2c3dc6e7246d5d6ebad835cb0a3113c225986caebf61ec53e47bb8dce1eec99156ebadd61dea916c56d050e1fa418f9851245a053400686e528ee484cc7c975e854718a4151587f811a00ca70ac00d011e3852c3ec62905462782a03c8111c5a57fc3c19406b0db15b4a5686229fbb0a4c7ee584b830a2f6abd0c3252216593ab06d63f2c1a20c2777ceef0b05513e2b685b70b72513c24a97a0b09317942ed8a44ad8f15b42db85b924962c1aa46c273291956665098cdd13c103e655596c72b3203e407a865d2ae660ce4dd88f33009142e26784cd0a16154ac02d84b144d5b1eacc80f9000a60142fa96c6ab630b4476495b0b04728b47cf8a692fea2a1a60bca1f14b628d460b89ecb00b03e4acc98dd002e5e54c6457c394620bf4501579586563a8ab63cbad319159865188be313d1566607c80052b325b1c2fa8c672cc2525ab43d68717095b1eb889599800a56642fa8c58ab330c9400280f901ea1a1c3418c590b5e005cacc5687987a2fe2accc033033649341764e1d889e188207cc0052b3217d407c97108f7700142b697c3315503e607c87bb000a56642fa98dd2f2a21843fa832b1c3a197454096c7147938763dd8861000a03e4acc85f531ba1fd41959795315649dc73c8e1d000e5c3cb4391b29c3b62ac2b68e1d1e46188c05a80230a2a144438a870d02de222270ecfff2646023c3f4802d021a3872bd8c1fd06b55b1e55594132d9e26e45f496c715515e5614680052b321eec43080f90ada47cc37286e7001a02f404580552316461c18f979501ca01d2bd0cfff2507188c941861cad8f27d41bb94aeab331eec734c8610fe51eee07c80050ada1eecba68e69000a17d4c6e52618c36150432485569cd303e43dd80051cd245cc32e8961155606ccb8989bb127622b44738bad14c62a34ab484ad147a2a044fa85298bb614a28b9c56d0b72513c7ff808f1dbf188c30e802f250539a63dd80f90f9600142b6828d1b2e3164734964f07ca3b7c2da8005002a15b46cb914119713b7e76f815305dd4506266844508f539a62b68d97051a39a4225800d02a6055c8a084952a2a5ae41ab822304dd45062b685b9051a4bac3f987f910360b841ab510b851a0f9493049d7952a1cf44eb4cf385e60bec4e14be385e633ca488c3fb06ad1eee07c80050f7645cc3f286e50dce5e840068911017a297c52d8a3113d229a4530986d2d8e200c32e86830d0e20b401989bb138223cc4408be3221656625f1c0bd2d8e1a0c343803313d245043f98a0317c60ef48d38e7b09da0d843cd8824af4345cc37386e50fca1eec07c80050bea0034bca86490c962c8c666934517e246cc10d8714af2b02f42b68b3f234e1a0c2d784ed00aa007c03a57498c962c8c6668bf12e4b05e438a5141817a15b4192808b0f9a01541f283e700ea192ca5a4911a2e61b9c37287e50f7603e4002800d017a5b1c3418687006624446d7910b817a15b404583e500aa0d6461fc0e300e9244600280f922e61b942b686e7001a02f4b6386830d0e00cc32e87e50f761fe43f982f1064a2f8c8d3914112212f8e591881b03d246ca488c0bd234e20944a08361072a1c5403a815b00aa01dc48889fb14862a1c50a8d5b187e442a488d713137622b45f1930d04e627c44f689e513e60ef4488530d93c227fc8858a0697c74c345f15713ae4a5c4cb06530d91ce23cc986984eae275c9470c961c97c727845068a0b1c322f8c6a756c78ada16dc2dc8d190a6a188a8b9c00522e65b1c2fa9711b13e2a5ab63d173000a15b46cb87bb1b5d5a6e21f8f36a2e700142b687e9052a365c3dd969b0bea01cc58f96a531561a1c09896af17e20e548b956af8e1a20942349344ad4b192c5918bf11cad) (ReplayFast.packedGroup 6 0x58be77e870eac231f9c3f189632e21563630f903306be52ac0f98149006645ac26d87a4a7f74484ac64cf1b0f652dc59f800d0dca500cb544889b0f622246cb4879800a1e2437188790c8253c4829971f2a2e5414c3d84eb2fb521e659f91c32c5e21e405a861920a657da43cc0052c5e1f9c4c291c308ea2cfc37186b70f121a4c30f84e92d4e5b141d793fb219a0fec0fb9451164e5d6c0ac878106c205bcb08975519e221e43fe8e2d1d2e269c4d98ba511025e9e0798404ad8b1b8c1af876d0e195a9ea8a96c4ac5f470c59f987b0019500e38882290e191ade002878924e602ec35b8a0f3052500c75994131b8e51aca9294fb28da36e41b08625167e57ec30e96e709be15643f3801f001a0d641ae8149075e471c41789bb1182577613989f4a9f7269c5d28c8f947a549464754038d6e00bc01687d3000a1e2496f97a12806615c31e864129e23f740f8800d236611748be8074a8074b7c05d8b3f289a1874a5c8b1b0fce4cfc1ae4e41947a298c72089ad127627d4a01949f84e60bcc1e854038fae1ff4a4f857e9c834b9440846b7800a1e24939802f1c825774a0986b7075e53ecb0897552a4a20bc4dc8be915525a9ca0154fb817600bca01863d29e205e46f094fa8d6f02ecb87809302261adcafd861d2dce52ac26f87e70a1200341af814922d55776002878924e600bc01687d3017603ac349898525be11d4aee81af2f420ebc43c800d0aea2fee14a8c7090f35d5474b96110dc60a4c0fc88790ef20d740ac878106c2056c67887fd1c5a26b44d389b311ce2e94440962f105e306420189f5046a356c4398bfb14055e8696f80bb2e1e5b16b03800cabbb4b7c3718b73300605bca789303967e003296fc02d005e4e82720c0050f1249cc05d802f25be504caee96112a4a39041d781032eaa20bc4dc8be915525a9c981944cad4f189431e864129e233744088d7d00e227d41b0828702fa0b12720c78924e602ecb8793230126044c09396a70fce15cc1af9033001a53c401181492bf6142472056a78c3a1aec3f955dd817600bc3f994030d7618f4a788d7d02f2024c6f0811329f7188ca6284ed0dca1c42a01c0bb2bf61874b7394ab0fc6648a96fc02f005a1f4c05d898525be049c08190532f56008a981c6c10a065b9a96fc02f005a1f4c05d86e3130a1544360864129e2414c0f895052f4d49ce05d802d051a0f9c929835f20665c3c1ac94f12d5257cc0068b1b029e5b9c80f8f87803e0eb23c4c8550c7e34749819247072a4d142878b610d8a57ec0964005800a15b41c4868501ea1e242fa95070b72125424892731092499c3e6803307d65c3c006987b24c6023c2fa8c59002a3e1a3c4c00507121a1407a90650f1146b61ec8842910728c45308a672d8a27a23e6c02f168e0fb4a01981a8f7700bc69e4789b1ba00141c4868501ea15b4aa3987b0f1262ac93b87cd11061eec70a8f4ba82a00ca3ddc00507121a1407a9547315649dc4418f2303fa3d2c99187bb1cf246ca70ac56d18e243ec1a889829107551c34283eb21965c3c79193231e951f3600283890d0a03d43c4856d30f6551cb6380170f9a220c01881b1271a1fc4bd185390a7a61b2441c68500660fac7078843232609248d647cdb0f600bca0a985e8f1315b4c3d95470d0a0fa46cb970f11110e2607c80050f120e243e64789b1ba0e243c4800501ea1a1c341865d01f253d45558e152e2255cc19687f91376170447380172f2a298c441815b03ae5a9c5ed4883a50a630c4fa8a0f1106287c1b692249c2b03e4002838901ea1a1c34183231c2a620ca254e1586461fe42d7902700651e26002838901f21e243e6cd5106520cb4a58478981f24b5c3e68789000a0e2407a86870d0615b45318033315a5e847558e1525be5c4270ac7e50516385400652df84ca3aac540865d232e0034c148ea70c5253ecaee880d06c21e0416082bf00ce05dc76880230846138c12a92deb05360a454d57a181f24b5c3c4838901ea19744fa8a8114c62aa431494fb1ade289aa7dc9a7174a55cc55547cd800a03e41c480f50f1215b437187e90f9a52c41458eab06521a0c3fc85ad001a13ac4c095f508d21c2c5bc82c7230a55023e6c0f925ae09c4371838901ea1974002832d002e5e54b27826503b2076c125825302b61de43c08aa90f9a49a6513836d13e91f36753880f135a269c4738ba52ae629a47bf89fa8f1303e496b8005071203d4343868306461e2401983db0f9a3f3400691970dde385627594fb114a578400f801d0f511e263c480050ada1b8c3f4828f01f26484191838901ea1fe479b85af2956593c1ed82ed0496094c3bf4789800a03e4191838901ea1fe42d790272c9d0e26002984b0d0e1a0c3c485f507125e8407c856d318a5d3401983d50fe61fe420d8e15052649a2c62c5f50ada3544c3d8e150fe60a5405e80333177106cbad584b800a1e242fa83892f42513ab59c295017a00ccb50c055187e5d6a7a5c56d30f61fa4143817f0e1d3c8e28a87a48713001407c8f23071245cc7a586870bea5e842b68fdd1c2945ce2fa856d0b6e16e424a84911fba15b400695512e2a0f5422e4f4b8d0e1a0cb8a83d500650e2679180f9000a15b453183890cba1a0c343984a87130e2479180050ada3f74b5943899e465e8407c80050ada31c4c3d8985052a3d2c1c483d52c9d)) (q (ReplayFast.packedGroup 6 0x156c86e4d6783ee62ac5938d672d63318c0064d678dc613ac23296b13226359ac55c293259a3b72b0ac137000a17f462c97552fb6617c01986732e1e4c8cc418dd302de42c477e87111c4611bcb0a80229ba7374cc414efda1623bf2c41d84b15d1617ebaa85fd0cee02ecb87809302261fcc35d86bd2dce57ec2379773aee6131abedd669006619ccbed56698cee5e82b17d32330ae0a4c0f9835706be59a405a962e98c70a5463158579e6e612e232800caeab18fcbaa57db89d245dc3208dad29e15d4699197db309647fc232846f0e165d4400651ff8e223cdc4b291feb0971c34387846512ca2c7c1ab57dbafb61c4438690b12d015f6e232846f163e0034b34870f2ea358543d2566992ca59a4b404e63a2fa0d248b28e62ad4f0a1c6098357016a02f490991c6ad3f0d84b21c7fd106232066408e2cac8302d477e555b845259ba8fdc7fd23f551f654e969f0c394e760168031049e464c1af835703aa02d4b4052d994ee299c59789f8a36b002c79b4f8794d229e450a8d1313f53b0e5208a13077a3b0a54ecb3f03e607a4b54800c93370a346cb88890dca02f47c391a690175c3c44480912b7504de00287eb026e0ff407a81430ce619dc4fa899b10162a74513480b8fd60ff44fa854b802e615a09bc005026e216c2a586730cee16cc32e964b2c820f5442d880b2e223b06196955a987319cc019480b86c2181eb2189f48b67216c1b483d306461abc215874f048a00ca09bc0050a9619dc339865d0b661894305863f29e204dc01998291556181c760880b06c20a1cbad4607851a54548194137800a16cc31f94f10a961aa4320863d0c12182c30386a70cee19cc32e86f5187236b45558137050e45f4bad80329b5b1b8c0f890530ef930e61468c390fee40cc03a82e100aa22222d9c54b0cba16cc6d68aab14c6283c539971319c7156c6714dad8a9619742d98005036a298c5558a730ab6283c474cce32d9d202e5078a632d9e29cc3fe89bb0ab627d413988c111d22a5a2d9d751000a152c33b86730cba202c55585b300665454a09945d30524b649c597108b67152c00288551046207c9a28509051a001433b86730b6618841a4947d2e21202e14680050a9619cc8cb95152d4e368437888b0836b21548b841379552504cb678dad25b226ec4e08a0f0a0227d440588e711e6220451e83bd036a45441798d5b026e10148da8169019a4e72ba8c0052eaa152c33b865d002e5f6cba8984b30af5e54b88584ba8262aac5548dad25b227d44059642a5b3587c4dc8be925b116ce2d995152b755f6e002854b2fb65c427c3c4ed20663e1abedc32523161ab43fc575590aa4d0aba8d75118e23f746b382952ee95d462b985750c2a184c0068b6d219a581ab53c0050a9619cc1468d971e9e465c30a96a6ae3f216c5f756c5865a099c0bc801703b52c66a018b190e1953eeba88a048a9700142a5885b17de5c42a2dc7fd190548961399224a2ef470c59f95f722ee187a96cd6c5147939060be966e9b5b504cb08960f2d9921e6a7887228d6f13ac8e194f122ca545a2a5c6b7000a1e2443c98290a96283c6d6941328ba51aca7d946d101a0d84312960f2e3e390459394252e2139061438b3f0c3a186c05a91c70fd20534c654dad941e60a46d687e30fce15cc2ba800d03f2390486683fb0efe4cfc30c975a9c8315d42b996071dba385c30c87ab06c257dc3c0946b0ffa38b44d38ba52c1e20ba6d6d8291fba4b6414a80bd2e1e2cfc3f483af0c4a36b4a8883611c82015c02a807728d61ff440889ad11e627d45f18a3ca5b3003437784eb238618f423e89a513026074254454b800a1e2443c86b728b6504c3e5945d28d65d542b98575001a152c1d792d92e3d152e2ba97db0c32183c2a557db851a0d7c0f9809124a5152e2b984a70aea1f8c146861f016a4feca90854b004607b41ab82272c2a065cb885755a8b600143c4887928d65494a2e941330521adc6cb9755075e0f94b8f882f063e26e45f4946d101a0d843128e9b0c3658e437957559b2e516c43c974d051a5d5400697ab82ae054c1af912105dd5d5622786232e220c9489082e8a8b70a34002878910f260a48cb8cf10fc615d400681f928b60ebca8a84e92bee1dfc3c087ab28d64b64ac6c7fd105e26e45f489f515da28f2a2dc575001a581c70b80b50c3257dc77e92d9863e4532678c28d232e3f7400680bd2e1e188c274951490f31adc0028cf129e2563496c83fb10f21f8c593817328b521e60028cf10c7a21e435b958d25b20fec0188d7d29e261ec00686e50fd20d4431194ab28054b660028cf129e20a3496c87e30c1e2c9c0f6817306ba459438752d9ab1a0ebc0028cf10c7a18943c48879282661ec96c96112d9a2aaab08c9b917d228f45548cdd13e94b6618f92d8ab1b001467894f110f21e24b87967330f6222400686e50fd20a1cb8881790e1e1e0455594132c1e5c7a678c8790d6e33c43f1958d164e58441fd945b02de5c42b08c005164e15cc25387e70fc61f2ca8a9611016a1864a90854b08ea500c011571faa4a20bc4dc8be9147a2aa4b62ce8913e9584659f87890c3e52ac26d9611003a07b40b9835d0e1e59bc77e56118f4a1c32ac6ccf10ae6129c3f38b3f10f21f2c35b80050f120034ac680b50c3258441ab81ed03e6008c019854b2a4158463f196112d02) (ReplayFast.packedGroup 6 0x3bf41ae48358c4602f41a8911a8d6f14e4c3d8623017a4c8cc0e43fd864a442a1b4c535098d04de010863d0e4501f6002807d0ce217cc07a8789026e0da4b639173289d04de002807d0ce203d42b685f30b724a543c48137050e1fa422583fd092a2eb491686b7141e508441a941315562a34a928c8f1df2275a41ac2870fd23aaca88800c8d6f1fa46388d1926450ff6002867101ea0a1c2b692950be64bac925863d0c8253c4311917d017a471c0a1c171001904de002807d0ce203d43c4856d0be616e494a813714c627d40a1849509220ff43e5974d001a0a4c3f4815702a64ff401986b707ca023a35bc2932d720d5c1af82232d810ff603b856d1fba33c40069551141e5c5414a80bd08ba0bdc13983af2eb60b441b088f111ca48920a1c00500fa19c407a8789026e17cc97586250286504c1fe83af3052359ca3543fd80fa001433880f50f1215b494a81370be64bac31281430d6e492c31180bd07fa5c4235bd413305251acb078d6687fb47cc192920f089600320a1c00500fa19c407a856d252a492c31180bd0be64baca78967f0f1204dc7ee8cf1001a6144584877f0f021eacc14946b2c1e563209bc56d0ce24a542f9987b026e1244b7b944f17f6003209bc56d30f619c494a85f325d6492ca788623017a0034991843f280501f600287eb026e01f41fe814313ea216c194910880fb001403e885b1e7a04da03ecec300fa25820dac391104501f603e88350d6e06d409b80052eaa246c858898522fa1e94720821f23652616002813700fa20d435b81b5123618f428491a72075246e14391950fc61b9c99198ff017a50dc1c6817d2eb6246a0dac005036a261458d8da922fa1ea400e97872ab536a631e84e32bf6469c86683fb16da093400686ef0efd2c6e1438b1b0de21bbc00680bd2a2219cc33b8033219a0934b75975a930b1b8c4c28b1b0f2a53c495f81f70eda57ec1fd4b1ba8a254146d4972307f653c42ba8b1b2bf51ade41a8ec300fa00147fb96a706c20e448be838d141e508435b941328da269c5d28c8f15551ade31e942109c6469c867878115561ff4b0786b7101e19744d396a9174a00348ed882ea19f138c8d396a321fa00327fbc83500fa04dc7fb90cea32b1c3c386817502fa11bc99c5177952e2a7c871c6d50eb5433e143800531fe40ec0038575017a40cca1b503b800a5d5414393232d761fa27fbc9852e1920d603e8005106a04da761c07d000a645c09b4da9a8a254141fd94f10cee1c8a35ec4df0a2d1adeb07964280fb1adc03e83af026e00143498ec30c6e59ac35e4d8394d229e45218a1513f60ddc5974d67ad9a26e45f4966c98735d6c8d992ca91d300b40188b2702de580231bca7714ce2ac45208a1313f240a473385c906ea0dcc4788baf0c6e5f7a35bc07d075e001409b85fd07ce0f9462c8ec3187200cc33986b711d22aaa35bc3e707ca00cc14683af232e33c427486b70fc615d459382df2bee07e49ef81589873001409b8ec30bfa316403e83e507ce0ebc61c941315560054b6689bb127627d4019854d09a2114c531900314e530e614686e3232e3d3c61c879529e200cc33984e922ed30e6371870f2bee2594a8048e9a8ba5494ac694208d6f33c427487e3164e2db486787ab0f025084ac6903a8b4f0ddc4fa407d9ace30e400281371d86283c53186b7045e2aac539855b11d250a46e3960f00fe1724b6689bb1372251446090e300fa44b42d3827d152e2b8c244886a91d3359c00281371d86298c5078aab14e6156c6c1865d11d1360e00281371d865c3c35b81f71ace283c2fe8a730d7a0d8470b8357001a09c48e18d770ff218943c082f11b522904bef8d831a5d1af65398a0f14c6583c59789f48d771eac64146b7800a04dc7618d67187217f435b87cb0d7600cc339854d2e1e1af400682931fee0d641ab96fd03da53c43604ff7a82651746e38a0f06c24e543608625232a3e845588ff713f5465650795252052583c8fd502994820ef496c46bd8a9a123cb1c95208d773b0c2fe802f0cee02ecb87809302261fcc35d86bd0c3e5b9c4a097728d6f001409b8ec32cd200cc33984e92e1e1adc0068e172c0e59048c046b789d2001433981371d86359c2fe86ef23861adc312863d29e25c0ca8b82710f021fe41788aa91b52290c4fd8377217d36a65078a732c1e36a46dc4d679872001409b85fd18b2359c0168015205246548898090a32b00b401880050bfa56ec6cb91b7228140a60168031051a07dc8cb835f017a4fec7ee800c9d8717f442a863f10460e549a2854f2051359e2fe8c59051a359c93980330ce61534b87809124a60bbc05a96fd0356388c0a3814f075a1b040a99673282d359eb2587889873001409b85fd2eaa359c00a87f3187200c48ca86b90d622cfcb174c399ace0014baa81371d8630e40d7985f006619ccb87975098735d54939945918725c3aa2cd75524e617f4444809124a656ecb7e860f0c2a153436052738cee49ca761c0052eaa5f6a6b3c0052eaa04dc2fe8c592c2a00b404a8d671d8615d414a80bd2d413b0e991802d00623b0c006819502de5162761c69308ca1c34a01878129e25aa43d2865d09de3b0c5218ab11f0f27ec1bb8f869d87504cb678ec3137626e44a28be91c5a203406998c714620de443e58c7b18a3a244f090dd13d5631651989ff21bb)))) (q (q (q (ReplayFast.packedGroup 6 0x2fee3f48d9705263f94a56451b80fa146c3f286eb0dda003405e970f167e40cc591451b99ae00c401780f500fa4bac24b8caf0a664d0428d970f17f6002c7458cc922dd2fee593926315d1146e9a0862500fa335c018802f25d632bc3df87ab130a062424b80f516462fecb398e7f1d161fa41388295050e2ba4a0284530a3629a453c8a43142a34cc17e807f2139146ea0293df1006146c3678a0f19f662cc5184cfb85fa33ea28dca5d14da29eca0489ef0a3658aa9efca6114fe29c451d961d141a493c4f9534199ae01f49758985092e2cfc9ca800d257e388c1b08aab141e28f41de8c24a5d7335c07a807d268218949ef92612e1e504ca2e8aab155236e44d38ba527f612740068b1f16aa183c1ac835f1cf2053c80f92eaa7f703d4930807d2e1e00c401793fb0ae658e49318450a7f74ed4006526180fa00c40178649164611f4b3987e905260a5458f981d093a58e493053df9ce22564452534199ae4e549a053b59d1632e29cac031005e15ccb1c861aa68301f466b8b3f01ea003496cc985033232e295fcd211bfa14e4af9522d967e1efc8e197ae99af01f466b970f264e335cb8780f500fa48b445292bf24a649cc2498b1f001a43063f490f50c1e43043e852bf81ea335c91688a50c4a4afca09945d15562aa46dc89a7174a4b6425185731b2e4baea0d98f2a5b349cc03e52bf80fa494ebd09079006548b666b970f10c201f491692530fea49cc2498b1f001a1fa487a87d12b1651f454e80b506ae0adcb4052738e661cbc12987d0a4a7494c25184470ae6186a929c55519ae03d4916879f2e1e01f464885731b2e1fa430e80bb00664bcc761c19d0e65324603e8b1f001a11e43f48ec30fa251f454e958b016a18641ab8517192148b6b87807d2f42470c00691dba3b63b728ffd3b52afd476e3e0803299af01f466b91958dd236a432491099afa4c9a6d4c07d167e4c9a66bcda900fa335c59196731b2e1fa458f910922e7124c979510981ea36a465c4cd79b5203d403e8b3f16be335c3f38573001a43d43e88a9d2b160d5c1c99189030d43d639881a3029e586c0194e419c82455a761c7372afe053cb0d4e419bfa43d43e84da980fa39046d4807d22122c8cb3987e912b22c7c2498ec30e660674b3d49598c924d14591864b15ee07c44ac510980fa39fc59f8b5f19ae1f9c2b9800d03321cc43e8802d153a580c63cc35706c2181a5dacbb504e627ec63c89ea976b42fc63c8bb513d5433e5188a33146a290c4f289ff0cc2344a81dca5914b629a463c8a028c0f506c3034ff7950e29ac4f68a07077a2cba63cc66118f13be63fc84c303b1335e3f4861b0c3a335c58f4b5f96be1f9ca00879709c62094b10861e96bf1fa4b808b5f0f32209273fc3251cfd36a603e8da91c831ba49938d7d0c922cfa6d4c07d01ea36a43258649164611f4b398d970fd20a4c14a800d1aee3904761cb23088e18443978b5b0fa1390603e967b08a2067423f87310f5628f47938a73287e2a04a0d8aab141e31e663c977e9aef2bdc6bb4da9967e202c2b9861b0c3a335e22380bb12371ccc8c9872e9017128c745800c81eb01f437080f50ada47ccc3d87e9052a00347f287330e5e61b4979819d0a7213ac3e840f580fa1b8407a88612e1e1fd4405802f006226146288497310632bc74581a5028e1efcb5b832e901701f407a88610fea5c3c3708c511236202c19782870fd215cc6b3970d19ae11bcc574d678dc25ffcb5b4cd7ae1a11bc3c98cd72dfd202eb8786e11016455c01697a10fa1246e07a886100fa5c3c62886e11a4e246c93b8e791ace3c8c387870d02de612a6b3d70f1c2e0034678c49308ca260248dd70f00fa1b8448d8883017600cc474819d30f6186c3998ce5888e003248dd70f2f42470c01998ab001904b637084a312362dca07ac07d0dc204b40178031130a323c07a8497279a14cc6728bfb22de2cfc2379883268a388a672c6e12d4a0664a3940f580621b8407a8bfb1635323e29c85350e5d2fee3248b23268a59cc5a4cd9716912c6e59f861b0ae662046f049858e6214f4399423fa3fe4d04386412d80fa1b84096898516361c8411f4b1b8dc224ac59194032ce61194a87492b910602d45f8870d0d8e209211fd1710f223e8c495881b12ca08fc3be49858dc25a944958883017602d40198bf111d21c34c3d94b692571e4422a870d0d8f11bc9a2412d80fa1b84096898512561c84363498580fa1b843248b232ce6365c3f4940308ea51fc979492b8dc22cfc44180b517e21c3c38696af28fe246ec4087329107187c226850532451b1e3c88fa3321e1c32096c07d01eb1b849ec96a5167e0034b54879d2d5d01f603e8005109e3cf4002807d0cea03d43c4891b109e20fc84283ed20ca2f3c0968b590f8614e4299991d0c7a1904a7898d92cde05dc65b412d87d219d441f83ed075e2d643e185390a6651743cf991d125660a4312864129e2637c09683770d8e44bc2e089ad136624ec47388810612220c4c286230ab233924c2c3af06a60d244c248839406104c441498588060964116815b23a9246e48d807d000a19d407a908507da0fac832884f107e00cc29c8533323a20d431e864129e215d4720491b800a01f433a80f50f1242141f69065109e20fc5ac87c30a7214ccc8e94f1106a1f9c2b98b270c1e33340b981ed22d6) (ReplayFast.packedGroup 6 0x517403e873104921eaca7881e90c4a2c9c8e594130d2618341ab822d04e20a340ad8183002e07641788e290c6e20344d688e70b4e613a31bcab1142629041de86369c5342fc714881123f626b447382a528d2613a714d02914251836016860c9b07092400b939c8f7707a401691cb048a067479b879f030608b4306d4550fd104de03e80f50f1204dc71481f905261eec2b68c9107ce0f5c05d835d06c242743d5860d1b06398cb51917c9b0701f41d7800b000e1a4c86785fd0ff20bc46c18aa921822aaa6c1c19902b218dc0ad8d830ffa20bc4dd88e713ea584c15250cf875e01f440596471b0643063fe94bb105d183603e87891c523244081856d0016001c09698130bfa4604387870d0c1a051c36084b90e6542760fc82930f1238a464880bb06ba040c2b6800b16da1cbc398933f0c1a128c0a38cc50bfa39de25c86c09c535e848ed47bba07604de07a878900fa2c9c09b88790f763244b879253001a1e5427580330f8226923ddcb2725be429a303c0bd0f762cfa226ce79089a141e00f8e76898327ec5528a930d9e438207ac07d098200c430387e30dd61bb4374800d017a2cfc311850701ea34f693b865b03fa039c8d940f58982181c3f1807d0dda1bac00680bd0c4614d429c92650dc22cfc66485070dd200c401780f5268a46cc7218e29176b0fec39a819f22de32e2303c4c101ea0ebc3038bb51a7a0f4c84e807d1afa504c2b68559006200bc4c28199028e384c8678cb9092e32bc3d5853322de114c86050cfa82615b42ac807d1bc233149e684530f564306555940514e620bc4dd893b128a55b491b959521fe1984c374d7d89d235f284ec60720770a4c5aa807c9fef20344d6893b0afa36a622d8a509afb1efc5b64bb58c0e0a4c3f48d3d0a36183c5da4d3d81ea181c03e84c1006200bc1fd8d13834a2612612c5390a6a34825dac2930c922c8c9a281ed06b9181e07a860709812c5e24e84508c0f2c9c67287e92d7a0032260c07d0c0e1f8c37484c11b5202f43ddd7d51af9181e07a87bb2a2a0a4c30383af00fa32441eb80bb162e15b45da8e7f0e62053c1ae836118492ed603e8c9101760f5c016951505260ebc0fc835d227e2ed4a2691650ef92ed61b081f910c201f43fa82f10fe617042b685590526138c8be8d3d267e1eac84e847f0e5a0564867815b2076344c7fb8d830c522ed4c3e509d8e66062455592e5105e26ec4dc88f317d24274aee82cea13b27fc50996452b3134f63fa87f30016001c096832f1d1606640b784c303a92c5e8e58d3c8f7703d403e87bb07ae32423ddc60701ea01f46488b1724e62c9c05d91cb0f76188c2238b1e962f02ec96f800d0aea2c5a648c91b187a2dc43984b17a39618743118e790a0e13ac32d800d01ca0a5422ed75b08b9181e03e919501ea01f4648829316aa2c5c73f8731187a02ec3034e7f84aa1f42303c07d01ea32441498e0d2a2a053c1ae83610722181a6bbc8030eb25b646d24b1785264bfcaa681f9104a2c5c1ae4c91992233962ba9218992300342b987e9030e0d4432586231aee39fa5fdd01f1637024c286c1330225061e30d861d0176339448d40f580fa03d440e970f0982061c2b6850d005e1284b4185be8a1b01f40c3856d2c3201f407a881d030e5c3c260850d163615b4931909d17f6187258dc56d2e1e01f492988a50c36470c3b397ae8a1b15b440e970f30f62fec7f2861d163649ca0c3c07d01ea2074b8784c1030e32448609109130a002c6648e2303324d242868cb9233f125c8b75109898201f4593800d24c62b9e24e8ae6a18300c493b898521823c8c387870d028e14440fe969ca1831efc76e8f13093a0032648c1871922442414990c100f94426648807d01ea2074b87818724ee3c8c719800d315215cc01991cb24e6124c0c28cb91c830cb40ce826503a538ce387870d24e610fc2888b1f001a4d247194c91830e01f407a881d163622949294b1b903a494c3c990532e6e02d48a287e70eda188a40ec81d0e47215c5f7418781ea01f459f851b1b52061c0178031245a4e54a09800d0e46323c30d85591636125c6578985257e1eacc408e231c260d84555945d18f22aa454694070d9e26b4460961313e931e653f8a71154657fca6b4b1b8a361e7c23c8899930a388c9a485170a662262391d395167e01f44c28c8f3102388c58d871108de4d22260d32700f9061e07a851b167e01f439187e70ae644240068c790f3e324493990f50e5a1f44124958b049e51f41ab8619070a4d241c384c1233e061a648c0f50a36442463c879f0e4615cc59f85550946324263cc07d0e4615cc59f9109001a03d428d87e7025a359c87a8e410fa2093c63c5237ac8a609a689d41f14ee284c68989f89c5f38bc53051098e4603d428d8b3f00fa5e848ed8b248e472cfc03e861b0e4639fc58f8b55001938be53f8a711c5e2a8a73fc44724e51c8e07a8b3f23861c8c1c38d939c2e003228dc857248d03d603e80f50a3615b473f8d932e1e22949319327246e39c4884523780fa146c2b68d932e1e4c9c07a92631cfe22949299109a46e427693b800d1fca1144283865b228a59640fe4d9380fa146c73f856d01ea19249a2909d094216dc2df85f51b264c9c930509d8c9242743749108a13b19244ac8e0d1afa0a4c7f292729cff15b459f861d264e2fea66bc6ed0019)) (q (ReplayFast.packedGroup 6 0x2ec607960715e60414343867700fa20746388295001a13ac1a38cf119ca10fc388870d1e6e414c8b2832d228a108c3b48e5499cb4bcc19698ee903b03d435786870c1a303c088881d0cee00bc32e8ce51c6611fc2518447068e49dcc5187770f5634ea719c0f50d5e339430681110176303cb03807d103a197439787ab1c66003414a8c631c961dcc1b083470c4a2aa46b28aaa9c6713ac228847d068d339607a86af0c1a044405d8c0f2c0e2bcc0878ce5001a0a5402a8c3f1c9535963fe8d65105934ee7938aab15521ff4731882c88fb144423e4ce5981e13ac07a86af0cee01f43068111103a0d1c05d8af30d0e197424984510a224eb4b124c0f81ea1abc08880bb005a01f467289170fce303a672c02d005e1f4414990f4981f03d4357868700fa00b408880bb122e2c7c14a860d103a504c017867724e6124c2238f27068e298c31292771e4638cca2e8aa9151a50fc7fb4b258c2e137cb2e46af81ea01f40e7803319222d2435787e72bf91abe03e961900fa03d40e78c9100662d246318d67123618340068cc1088e216c59284290d5e1fca592c60d269218f4b1986208f1329041de8a128c6f2814a7d85a28c1b03d403e860d0c6e0a4c5aa86151a7518de6728b250c6e339430680f50f1202ec088800d1f0e25646074f878c6e365c07a860d0f121a1c33b807d19ca003432e927308fe124c5558f8710062a7a7c3cf2731e6398e4dd89451c5329cca1f85a28f1301f43f48ce501ea0034660891b10aa18fc2238d1d28aa188231bc60d01ea01f431b87e70c2a1e2469dcd3b005a04441af9607029e388e3e887309a7700cc0f98c9106bd1e26593863780fa586430680f500fa18dc43087890fd20a540068cc10d0e31442498465130249ca660c6911fca246a3c4c6370c1a03d403e878919821a4448d8c912e2a3f92660c7890c6e472c07a80bb022234ec00684eb068e39e41ac828d1981360e24985fe9a77043c088925c99831a1c66047898c6e183407a807d24e61e240168ead169232446318fe48f13504c8e5860d01ea1974019868701764e1c08884c131e626e45f4878912d72c7c48bc91706bd1e26a2e8447155243a41a3463780fa472c30680f50d2619c433b891b1922592469d8b49282625ac6318889001a1fa421f82710e221c340ad87810c6e19746c186ad0f121fd26c1c7f90f130bc43c44d3b8f8207dc3bf8c632ee925ae03e860d01ea19dc648891b239600cc5a48c63001a10fc2238d6712d6060c6cb879f28ba504c07a865d1a762aa4406946d0c4a0d84310822d016a008c355851692d703d433b860d00660ff44b54d678492091439846ab8d561ac43f94d3b934e2e94c798aaa9693092c127873092d703d4338879f28ba01f433b860d0066504c648891b0d26472c32e819d0e6209241278c63001a10fc24984471b0609c43538621016a0d345a487f505e2005c31b896b03a92d2633894130d26197435686b10ff2479c17880230c6e08b44b5c15b0f131e247c38a428f1363cc4dd89b911ce25145f4984f318e3a244f446a78d4e34ea306c0f500fa073e29d853f0e5d04de0fe91b281eb03d403e81370dd21b8437686eb0fca1f8c0e7885b17de10343c4807d005e1fec00680bd2e1e2cfc97183d30c82384c03a988c839f01f409b86e90dda1bac3f181cf081b181c00641cf81ea1e2403e81370dda1bac3f1802f0062003405e970f167e188c1fd85390a6a1cd416f87f50d6a1fe209bc07d01ea04dc0e787890c1a25ac2068b4898eb27bc5368e671411226653c89fb1cce2852208d67329e1103642d8293001601f44c287f50fe6051c0a785fd1bc211e43cf8899081a1044116835d29e202d463a8022913326140a38c8f2a8653c444c4c7589b631d25a4c60d0016001c03e80f5026e073c018802f0f1226140cc81a5028e0fec7118b491ace3bf43874b49997217f424b801508f525ae81d860c8ff7128494a460d81ea04dc3068b27006201f44c28c8f0c36188c31e94f1017a4d24006849d08a21cbc29987fb08fa20d4b628b488ff7216c2fe84cf0ff60052306c0f50f1201f409b8b272396073c0188985191e186c311863d29e202f4006860d093a1144397853312d6365c0d4496b8e5e1eac22986250312504c349819f0fd209c431b87bb002e11f40bc870f0f02089440681db135a0bc449d88f312d638a453c8a0519f628ca714c5c91a6525aeb1b8a588f7717f426781cb0ff10a864b58703054223022d3ca69207229e20e7cd7d09d21efcbfd8b2729e2186a09bc0f500fa04dc2d3800b0f7615b40e7885b24e61fcc2fe84a2839f169c149813700fa073c7149617005a02ec3e8835d029e1cc2714c293028e05243988e7f06ad073e3dd807d01ea15b42d3800b026e49cc25185fd0ff2001c3c48e29039e45f41c782b722ea18f42a796172ac6250426841cfa8ba0d84005927309460a4c0039413039e5074b0b802d0fa243d43989157075e0624554880f13ea26b44798a0f22a228f20e7c29303321cc43e882491d9a39fc0e7939c9c5303d42fe800b000e1e2403e8d671dfa1c3c38681732d0212e4a7880df0d811eee81d85a68c1b3f9494a45a7826e03d43c4807d164e49cc8e586071fca00340c3843f088e124c31e94f12cf6188c0168c910f76500c3cf85a710b6569c9a493670305169e07a87890f3e) (ReplayFast.packedGroup 6 0xd241a9945d0f3e1fa426490ff147a2aa44fa8377061244bc4d689b311ce220450784031ab6096496250ff86565cc2264d8650f3e09b4116814d0de60054b8885fb09914116476868917ba62643f987f50bf625b2476c8ed0f9e4c7c41f4f0585a2309c9dc4acf967a309c5674db187e620f408486232f7a4a0a476cdb111d9204e48789ad24e2342c1bb88129c3b159c2cc954100de113cc214db18ace18ecc4a86751282186a476c02d11da210461e824707de0fac1d785671c3a1fa45c88f051b625c4270ec3af07d60fbc1238f0519fe2e4470e97109e0b33fc5ee8567208a1fa45a28f04a08b35145c88aa9144e5c4400b87f52f2a075417889f529aa056c5c088e5121a28f4760ce7b15012fce82295a091db2e44760802d04aa464c124824f17e6210c3428ea1095223b4176896d864a5c42476c5670fd209c4850884317ba2aa4b888db1050e0a4c4fa800d21fe2a34850945d1b8e005c2b387f503aa0bc40ad8185265a00741ad806f0c161664229870312da23b451e910986ee0a9287fc46b2806386a6d8d0a1002e4194a2e8d271b614196bca9371052d3fc68a4835a9d832e440168255232609241278bf321422f7442186850fca3fc483280171c3a349c124825527393876991801728ba1f9401685671b620cac0e8814d02ee0034b29932f1c3936c65138aa917ba27d47608625147a283c17988ff244e02a402b8db0a0cb46dc00a9064a143159c3229797104641148a4859897e72f742b38c6319fe2fcc3f48b451e9e3c1602380511b621894760d46f144e2aa4a6a89f52bae26cc4408a3d141e33b4a4f83b1012e36aa6d8c5672b3642aa5f9cbdd19fe35145c880171e0a462c3fa81d52f2a289c55482f102b627d45c088e5141e28f4540890d24dd2f764288bdd17e6331e3448c4497e721445ee915d21d200ca5eed0e910a22fcc0188689107e2f743f9832d0bf6331a5f9cbf31b6243a4428803307c23b0442180150d0a46dc832d7110bf6142a6d8c63b0bf219d484290a122092fce87488510ace1fa45f98007052636c40198689107e14e493c4db190a20f84842906497e7159c3f490e910a236c40288bf321fe1a248a7883f0c86635287fc56710a243a46d887e900a22fcc0048033250619d4832cec11e0b1fcc2fd971097e73c14019868917e536c687485671b621a2400684e520ca49e26d8d0e91b620cb488280331d830cb442883e11d820994421842b01be3b426d8c567001a36c4b8850f588d63cda6d8c4630bf636c49e050e990a21a2c8b049058f822412870c7bf2fed433e251891aa183067c19290bfa38a38123ddc985092e15343dd509d93c6286c8eb8a169f2321547c8503b991e111c48d4d3b833e0c94398800d164e1ccc5b8844705da34ec97c5029a70a263a2bdca1d143650b42bd4e33b18a28c269ec7810e1a517269dc7f90d5a1fd25fdc7c10efd18365138ee7141d141e311861b01b660b2226c07d026e141c017868b07da02ecb1a906527ca4214424970f0c1a0a4c5aa835906be15b4226814f071e2fea306c0bb07da1a2c016802f1f3a245c2b982870c3a113493b97b08a0f04dc03e90290c1a38cc14683e9207634ec00480bd1a7a318c1ac8689267600cc424937d21960c7c283503b8dda06949bd87309a7740a4719813700fa34ec34480330f9200340d386eb0e6140a609b807d10a20f648328ecf16613956005803309461f247654e33826e395434486850c1a01f47fb8e33052a02f4019975b07d6432c767836118c621245a486e128ba02f414a8575012a015402b81189fef1bb4149803316b21f2487a4f87833a3cda719c60d026e39543428f870d1201f401987c9164e00343758731239606747194f87826e3954344807d006639e63e4800d09263a7272ac60d026e01f47318e551a7b01f409b8e63000e15d405e8b3f0066188c3e384e909b62bec69e4e6387d64b1a72ac07d1a761bb409b80330f8e26146478847195e051c72a8de11069395669d803300fa1bb409b87c7195e4b62719c5ff1b5d34ee09b807d264a2d5e006881d19224b1c019481d8f8e1274397460d826e01f44278675210a31145ab413780fa03d430686eb0dda1ba409b80bb02221aba283c5071cf25b0a15cc6e1093217d400a9140826f01f430686e90dda1bac3f282b9026e0f4c19185b3abe2003405e8916826f0ae403e860d0dd21bb437587e501ea04dc341881d001a16b462780bd0fe662ec3fc41378b660ae403e860d0dd21bb437587e501ea1a44756800d0a7614fc05e94b50e6a245c0d4832d17de2f042079277026d16ce30680f50ce60ae42d9885b0ce201f437686eb0fc62f6404a96b3001933964798be299935b643b14c3f964639e25dac3fb122d1a9e5b091a6857301f430686ed0dd61f943f180f50d4e2ed429d800d00661a4405e85b50b5a5d6c02a87f9057230fa607d613054d2ed603e860d0dc21ba437686eb0fca03d440e80310a6214fc00680bd296a245c6648bb48d4f01f430686e90dda1bac07a86710ce61a9c251881d903a30f473f8734903b20740198735001a25ae1258c62903b593412796b08d4f01f407a860d0d561a9c33986e90dda1bac3f285fd0fe61fe442a800d006602f48d3975b1eb613b426891750a0d1abe016896a8c1b03d435780bb0222303cb038b2701ea18343578d970222))) (q (q (ReplayFast.packedGroup 6 0x1652379c3e91b2e0a34bd586f28eeb3044253419b8542444c25385fb0ace066c9e044a78262212455482a112da129c00b82a10f9a1b8c7a7856732423f7cb8882a102620d4c47a846b0019129e150896d094d1dbe4e98bdd0ace04c442482a111120e9c2cb93c11eee3d3c311876f0ed61dd4423822d07de09b2253c7cd0ace0a847ef8131109222243fc84a70d1220dc1a984a930f224547f785891956188400691210522461a48ac981001a0a448c380432156155e312965e894f04c4150856710921f3444487f91fbe213c619891530f222ac010801d0aae626c2538e6b001a0a447a7918725f2021c3b79854922b0a842b387f918663f7c48a82852cce31be752800c9867159ca998589238524565ee82a10262159c4248889002e636c42788ab004200742ab989b094e39ac95b906513aa3e3c006488987d2432c7ee90fb1e951f36150813110922f742b398dd0f9a2d4c4448285063e3664372800d00d6523c160817d0e125ab41d5488982620a8448a88890fe20d4cb88499b9e9e003248acbdd0262213c51e89f506ee159c15098dd16a61f3400b88890fe2245445588f50042500c3f286e5230e0034890861d31aa189442394ef075e26cc4408ec0922b2f74098884f054263743e6884928de22244fa8a3d0ace1624ab083af1502289c637890d1ec923d6455817903b6089438a48ab8ace5b92444c96d0ff11f36150813110922f742b383e9051a222405e970f18961a24b47976113350d4e344868b1b29066e1508567050a0c7c3f48d4506a6054c006844f0f9a066c22296ad1666625cbb7861a8f9b06ac12990f3230e3a844234353863e0a145c2902305cd0a86098884915520d4c098884905421a142f787cd1156513c15086850bde5b1a3abca0f153e1d5c4fa48ab8ace432c7ee8dc68eaf1ffc1bb949e8c2f0ddc897827305e61d5a241c43f2a650a861a98131109e159c15084830bf611c496a8b310d124c8c1b4c0bd0c4649941b4448386a60a84098884925ce2a5c098884f0542185c4fa8bdd147a283c13982f3150229cc5289419153e172c3ff812100fe3c141dc83bb18661e143c3848311e223d45f488e5122a3db47e88ed8890701fc2e58273240606348a588ab1286449402c8482a2972fa447290131eda3434445448380fe172c2414c3380fe0bcc13981211e0a0eec2e5837715da42e44d6805911e62514241c48300fe40f45a692028c2f159c1a9987b0262212414387e90dca3e74991809518650a865ee8a3d31ba0d4c0988849109e159c15090cb1fba185c6e3c0331623159c58842a18ace5d342fd914b2782118c3fc82f128ba4f042298dc7152e283c5408a73151a2a7c4fa800d024201fc3ff837704e604d47828aed21720ee41dd89ad00b223cc4a282a1209e480c2b0903d1699452e3b9896096231a243e184e92ee2188c3778b128c2f00bca0a4353962204c4424884f17ba159c30b8b77310e3ffc30e8625155228f454083530ee653bc4d988810e76289a30bc1311092185c55449d38ace5b2499789d28c2f2f7451e8131109e185a884c6e3015e02e4829914b052d41964238e8521f614e43118d5524f13a1601991932669376ea4983f3187a49326adc5672a8216522cfc9ad17d225142cf8ed89663159c2fd84d508e24b5432191b70aa6131a588cbdd0262213c424868510792636515898794260ec44c6483d9552185c51e47738bf62eb239dd26f141d185e5078a8114e6289c39d926e86a7283c5408a27300a309c9374131930e0d4c8c5813086a70d4c8b889731ab60d4a098cb9106a62f742b38cff1ad62c440988843107e0ebc3e287f30fea0fcc2fc82f10212188c30e96c9131a1d9c3b9876f0c4a191c2c48b19147a0e9c30b8259045a056ca77877ba50a26b44d988e71102442493846178c2e24345f48a9724da533a30bd0c924e104c61a986890d16376c33a8bdd130e1a2c0988cff16220e9c5c8801706a6159c41e83f30ef6093412386e30fd2264c3bc877f20ca414c30b804701d11dee1d78cff17ba19d45888d6b17221dec4c6ca2b14822a1450989f9292a29da3bdcbdd147a0d4c41e8bdd0d160fcc6b58ebf130e524c61e824d048e005c5988b110cea263474285c10ace45843c08a2728a22c243bd87e5001a185c02a8057141e2a044d18a72a2c31fd400b8b11250a261c1a9856705e207540c2822900422c2423b859900ae520a742c5670c16264c2c587e50dde534a4c6ccff0ace1fdc4c682f10ef61e0426485910b2e189402b88ed1456290452a8a85142629dc2e589a291db23b450b922713c923b64769285135a26cc4738881235e49c2598c5670de24dc43f44b119a4e261e1a9898724b22c4442190fb263d2c4692c83f116622c4441f4b3187e22cc24c3c353130e45c44b98d5b9ab6546c41f4d5b8f862d624c3cbdd1d0a35ac1a989871086210487d868b301d261e5c88bdd2926159c1a98eab0952356c371898722a32d140064d5b86a62f742b387f31ab620fca6387c52a660fcc93d97cf29ee04242c5950a9ab7159c7558bdd0d1620f41f9824d1ab645447f784c90ef545464c09045ade200326add32f0c12264c2c5877b0fca08a4c0b48eda1da44bc4f144c99fde468c3bf435397ba159c476802f00621a24421883f30ca0ebc5b885330a72186c3118625265e41141f4883506a2) (ReplayFast.packedGroup 6 0x2cb439882db107901660e58131030630445ee875700b21f1c598933105be211a02cc757030604c42b385fb27961fcc424945d0396213c6088bdd0542118c9418059017200cc9ab883c80b317ec2b38c112796517415095ed0b2a4cbc3128463250602a43cf946f05e20fdc3768b5502aa1bcc0a5815104e20a2439983a708fe08b412c898d142e28d45198a4113fe28dc51d89e51a16535447688130d9e01644d3927d128a23e481e83c2931b2a044c694ef1366220493883770242102a3abc1830262159c2fd93cb0fe62124a2e81cb109e30445ee86890d1620dc15084630eae00343768b5511eb054439847578bf6159c60893cb28ba0a84af685950c1618943ab935d18ce597a3abcc110eae1f9475f80548eaf00cc3988b45033a0cba150c2f10bf6159c2c885970c4a190c02b855309a245d49b088ed131a29020e5c1830bf604c43f9884f1822159cb0c87570542398c47a802f0f8e125c9988caf26e63a740d487e5260600340e580bd012a13342c7805491eb159c30383f787ee118c00643f78ace1644321800d0aa6124c26342a18eae159c0989619030617ec3f986890d1620ec0198e79052a02f4b4793f30b21060e098856703061a145bb935f0942127c150840d0dd24f941fb8c90881b4be42769283003e49d2150c1310d0a4d7c24f84a10ace58643ab840c830704c45ee818305421ba43de875716221a2434588f5006651fcb2c8f1309921de2588c7bd0dd24f9459894c7233523d615087570262159c59687bd0dd21a2434589931caa1664aa080472ee91d5e09882af8ace2cb47ee90cb052a2c440068b3327410a860c1813117ba159c3ab82a10dc21fa447a82af08d63d2c598928328fe433c0288733005a202c90a4f4b8d121a2c86742af8ace500c388932f055e052c2cc8d45808e0a5a47ac56702621b843f496192a8e472c14a800d08d6500c386932f0b3242c403742a19a8a0a843ab81830262159c47a84832a66002400586eb0fd24bcc195829691eb1d5c1508d451fde060c0988bdd0d121a2ca3f8cab1ab61fc401987c911e935161508fef0262159c6a28e632a663c16375881d2cf535161508567026258647f786890d1651fc65591a7264a246a655c643234a246a52ad37919550a862b38a550b2e0a843ab818302622f746a28b311e0a4f047bb800925053c162b382b11d8301ac729c7e916aa4c926a2c56714aa1d5c09886890d1632e419587f3278220dc00480330946436252ac2a1312a1d5c0c18bdd0fe233fc41e48f5998e20fc420868b07e6094447a8c908543159cc4a8d451ca616442cb80570c4a2f74ad0875705e2060c65c832b27825c3c1d782a1150a284c53b8a5513f2172c7338d032f7d39ae08f84049ca704c473187570fe237466638dc7ac6a00ca6a2c757030635142b385910c164cbc2cb8bdd1b8e0cac3f993c110765f2a6e3c32f05620e346cad75b16653516345868902621fc465587c9166532ae6e88032922b0a1ca5e838d04360d723abc1310ace1d5c48a86e10ff211ac3f4858927e601440068151130a51fc39949158eae04c42b38fef0ff216241a3861b0d1224523abc757220a060c5ee87f5109220f2619c84702124a0c3118b57888e3a72598c7c73235274e37584a293031bac3f447578262159cb0c87570dc21fa48e594030fea0a5479b932f115620dc9e996bf0d16067401947578eae04c4344868b122b32e43fc87f5106e00cc0ce873111eb1cd4375937e8eaf060c00b87f9197204c4731910517ba159c3fa8849271a0664444800d0eae1bac40e8647030d22262b38009052a02f4bee8095167e162c02a4757801a1bac5ab83ed06a702ec58d42a18eae28f20c1c1310ace1bcc0c186e90f7a2cb47a78d97001a13ac762896724b24cbc4248cab221d060e2b381310de60a84192831f03061b847a790f50019060e15081310ace060c7f7835311121a24345947f11ea190c6ad80330fe21dd247ad1a516661f2461a4889890654cc37590670fd10d4e7f7856702621bcc6cb86eb234a190c4584183863e0c94098835303061fc46638775263e04c43ba876f998e4f0c42141838ace04c437981832b4216442cb93c10c863ddc14880430ede1a2434580330f9b0fbca9f476f80122f742b3928300620804136879f29490d4e18f813107d20a341a987f1198e58d43ba803286a7159cad0859127825a3cb8742a18ace04c4379801705421b846a08f4f001a1fd42358f3706a623d2150c56702621bcc1508fef0ff216249f9861b068e51d4890947f0fea246c41d8f068543159c09882a1002e1dbc344868b0fea20ec41b8033034e394caf8477587de3b3a3b7c56702621bcc5ee93570fea21243cf84a704da1dbcb568991312e00323b7c3a70aae22aa379c28f16a9155e100947a8337066c93c44a7833e4e32150c3e91b2e0a3437682e926fa448448b419bac72309400641318ace0a84098868503365bdc9ae8b5312c1066e098868526be17bc1508567310e0fa46cb844b2ba904c615081311092213c2b384a70bf64d74379819b111261e43ba93610ede1f342ab8af48f9b40fc285476f85421dd49b08131109e129c379935d0ace066cc3c8fdf030617ec9e0876f099a002475a46f38bf61fe4238936124922cc20cdc2a1094e4d742fd81311092159c3ba831f0336118c37995ed0aae)) (q (ReplayFast.packedGroup 6 0x441636b991ea1eb213478150f3a1962cca07fc0ff21cf01645534e6190ca618a6ddc2671cc12a566ab800c95132a546dd8a889f27159c87942af950a29dc52082af1f263a32525c739149503fe07f8eb6a14f2fc40118825044e1c3a1a7c34f16ce2092833c28d1bce082a832c84d30c940fe1f58846a02b0fac4214a4b8e7e292a7b6d3230e19365605a80e31b293d66149803303e62d641ab4eb7952e355639f8a50968f016455d4a55903e208cbcb88ed9bf6405240ecd55227660c475b475d845662c21fbc84d1eb10b6e823882285433bac8739336830f2a145158a411eca27e207fc0ff030e1a14150863b0b250a869f286e90ace2bd430e81091921061e0c386e101fe1a142b382a105b60fdc99786450906500c97c85890b710fde37085670fd2186c30e955720ca0144bd68fe52b590b6e37085670fd21a14c3d8295001a11ac1fb42a1830e1b8407f82a10d0a016470797a305b61d74322903d10ca0f8c627872e8ebb383c37085670fd21a1430d861d207e042402888ec85b70a8416d419b8d0a00c42508b31274a066a0c3c0ff0d0a159c3ae87c70f922074321803314aa061c3759327162302e49414a5582120434c6a92831792002c7f24187830e2074322805901fe0a842b3875d0f921a143e3864300664cbc312884310ca29542df85b7277617042c5910519720c9ca654a558c8a18942b3849f2506103405c85b9001a17046fe87e90512441240ec75d030e03fc34285670c3618747f797ad22d2041c9938bc9093e0034c2680210ace1fa414488aa8ebb061c07f82a10d0a159c707914b0eba12840c185b72a661704be7983d0c4a444c997475d8ace1a148a582a100b200cc81e8645207d061e07f82a10d0a01642b38e6314aa2c4416d87c70c0e4c9c0c3932f0c861914553875d2c6a0fb405d8865206659549a4965d04e23f9410c85bf0b6e1ccc03b81010b82062421182f10fde265457e82d3141d1d763e38d0b16de47fa0c3c61d030e02ec7fb42db8d0a398c02c8567168e3704019864510390a8634285672a6e2efcaae81070942127c5b7840d16b2383a098c7d50eb903fe2b380ff026218ec33a8bbf15ea470c9f28109094630f483f413181fe0a8416d859301fe04c416d93e5298e1ef4374856715ea466a150c0ff0262159c15093e5298e54cc9f297cf0b271ef441f93e50dd2016499786452ff640f4bf38864854303fc3de86e90262016434589930b263d2a07fc5671eda03fc150863b1f1e120c30d42a1854203fc37085670fd23db40988059207a120c30d86230c8e4cbc0288d9f280600bc235947f13aa202c90a873289071b8464789410e1a42c458c42a181fe1b847b680590ace191430d82a1191e250207fcf6d026201642b384830c762efc7c7861b0152134c7f797cf10864b1c42388530f561f1ca2e8fd12f5a03fc4cb80b920ce1704c4886c0a0cf32e4993880b088e1ccc0cf8507155a28a451f88ff1421141e9ad87ee89073db409880590ace2b0487a8625265e190c32291611fde120ca9994bf234a188c399800b0a0e210c96380ff040221945538cb90f3e067c8338b79214d458602c90f50c8a04c4321932f0c4a2b047b6856722c21eac3e387c9154e00cc8d783e319721e7c13391d7309a002c375844704021ccc0cf967d214d475e97c862301fe02e4993880b08a21cb489390a7064e5db28d7c059154e159c432884302120fc431184d31fa22aa44cb95270fde26bcc1b8979232b2dac5465161a1ea1914997862500b22b047b681312225452e0178c32a25f211c89783ef033e00cc29a8734a25f0fcc5988f04a227211c41f80590ace1e7c81e8865286a0f8c2078415082e342c0199113225e49e400686ed191d44be00389910aad444e8898c8f0fca557c88251138ace49e4b339105954e429e55494ef135a308c85387eea1eb3db402c85670c363fbc91050f3adf21872853d6e30e8a5462833c2670846071411650658016052cc2685090e2540fe2b3861b006200b44a097aca07b1f249639023907e0f844324fd1a8ba51bc5f48975155251b46ee8b6b2f753e3e42598648b27159c375903b1d3a550421f86030b253db634482db19722ccc782c7c9033a1cc44e9c9d30e690b6e344868b1caa1b8416d846b1e9537665038dd91469371eaac8a1e855f28aca4d8a4082630abc0984d0b8dd62b9c0194cab87d65f2c006498da65e190c322860b03d2597443241318ace04c45ee898d16212f76370846b30f6429a588ce632a663fbc782498d82621a243458f5b1fee51fc48d86eb0dc232ac458481d8c362cfc3ab41838dd62072098c131131a060a52ace6326e60fa414687c72e3200ca4c6ce630ace18ec5df861b167e02ec476c75700650fde2b386e130f61c34a0187e926365aa458e418380b2060c1fb4757991e1bb4b5f43f780b204c47318dc10f8e0fdc1ec875716ba2bca3abc567026201646e087c70c0e180c9e043f780b237043e38e6310ca371a16fcaa1151e1e0c55642db8cea1a2c34480590dc2500c388891b2fae05fc5998b6f039706749e941318262072c02c86750543159c91041cb87b24cbc321860b2cba07a459941318cea016409881838c065682098c0590d121a2c33a886514a90166098818300b21a146bf4059830617ec09887f31092213c2b38c1117ba072c02c86e90f7a) (ReplayFast.packedGroup 6 0x1fbc1b4c31113e90a8626f800c83e7003c0f982a12d2a2b0c00782a103e603fc23896950ace186c30e90ab129a2acc2848369107705d48b54369ad524c0a150c00f00b20da45cc80ff06d211b4231800f00b2159c322861b296e13b429c82a088372a7486d436980b2003c0f98abb050e01642b38e630fd21bb437583691b823e7465643698c8a41120f9c00f01fe20ec238841b0c8a07cc2b3828d07d21fa4b87932283e7003c41d80ff08e2106c9978567111207cc1b4894c9113003c41d80ff08e2106c322932f129a03fc2f68007111107ce07f800f107611c420d932f0ace181c0f9483b9076439a20dc5670c3a2cfc05a841a9b2b0fb405d903297332aec02c85671cc63704aab87c72cf120ee02c8abb10761914a2e8625001e03fc02c8d7f18162e644fa83110fde265c5f4880d181b1ffc54f4b9990761914554483b8ace003c30e80b50c362cfc02c841b296e2504aab82a18a6a2e62007c059001e2a9a131c12105fa4492007c0ff054211c4007932f04c605f4a0193231d22355a131c00f265e191431280ff054211c434586890d0a0164606883b181644dc01983e104c633d43f782f108464594c8c4cf5932e2fa4a778aa89077303402c800f0c8a182c997862501fe0a84238868b0d121a1432e8567181620ec6ca8abf0a0e33d44cb899f00ae2fa445794ef2f7d365601983a710ca51bc1f78291267621048c9824905ce4ef417881790fde08b44cb878117d220345408c3b148133d675f80550fca500a606c00f265e0a84345868900660fac0f48c6315874cbc4a6c0ff107711c40f9d3232805003e07f82a108e2159c855800f2d5a5bc40f9954126462c620f9c2a10ace003c07f84712de20a1c88d400f854203fc23890ab0ace1a143448f770c42499400784831d6a2ccc0f9883b129a010c561902722dd2b0e5618b0ba4d22aa24a6c471083638748588c5483e70a842b380ff08e242ac7bb862116661a1400784831d6a1a2c34483eb129a07cc14a80432eb60d845618c0d26392b0e4fa8a0f06225f1a0f9c47107ee07cc0f485671c3600324a6c05910ca03fc23883eb129a0fda007c567054203fc23894d9001e20ee4fa8a3d2f66289a007c68b0d12003c019475f950229cc4fa8a3d16160c44090899f115e44940508a0f00ee36d2007c0ff05424fc441d847107ee090c12586850ace42ac7bb86210d1620dcc3d8cf51d6a53649328ac300b2003c14a804300d20bbc5f883310a0e45bc0e9815b157e11c44cb88e5235627d2007c56705421a1456180ff08e242ac7bb93f130f620ec1fb82430496536402b8059083645249918d95189609c41989857001e141a098c1310ebd003e4cf88af132e239455f81d303b2056c00791fb055227ac03f80a287ef318c1fb4cf58dc24f4c7c393cc854301641508aa695f35c2c6fd87a31b3e479a150c68b0d1200cc02c8af905410fde8558f771fe10a86345868900660fdc02c82a10c8a182c342856719ea001c145806b00aa3c4475f4ab7956e2a042e68f0a9e230fbc9c588412912219267ac05901fe33d415083f700b2182407f8567157630f69938c3d19574db43f443f78542191434486250d161a1402c83f7000e00240198cab181651bca2e8c53955227d4788880c87ef1a2c34480330542191434280ff00b20fdc6294cf588c6003455d8cd3a64e334a629c62528de51746058abb264e46bc39881a7131930f69938b24931b3bac3f7899717d2203499b43f780b20fac4c6884085431a2c344803305421a2c344868501fe01642b383f723b60a2cb78806b228e114c23693f30b2a02cc02584bb0046479c6298abb28ba302c39a8189187a06747678ed710ca1fbc5138b7b132e26540ad896915fa1c0c5398a0904f633d28f3d70b209a4c82629c3ef18a6219498e51db80b20fdc55d80ff0ace4c9c3f482891cf13ad62238eb4a35f067473c86ed0e61421e5518a2b2eb227e2548caa30d9e2a42592c49308a10fde15080ff0ace2c941fb95ed0b2a12ec84351478d961fa2843c05915761cd40ce940c87ef01643428c0b00121a242b390ab2a8213b428483f71b2351bc55489f506222eec5f497d128d90fde1fb8c0f9bca2092592c2a101fe01642b38b2508c657b4006859509762e669cb8aba964b1a2407f8b25054201642b390ab2a823874276844700162aec61a8d90964b007c236841a85431a2c34480330d161a241f582a1050e2c948be8f5906ae07a499c4b2580b2159c07f828708da5bc47298aba854301641508aba883701bc85542a197320fac34586890d0a03fc02c884110ca2c9415084ed2692476a150c86528ba159c010846d210e585c0068295017a318cbad824b04860d8420d8de703a6303c4f989b70541303e775945d266e164449285c10fb226a2592c56708c6124c375873708a2092c5924b99a3ce0fac34280ff0ace2e64632882506c24d141c9839508da451c8d78591215a001c14a8c630b82015caa8824b05de4d6c2838997133e23944578c0f13da27ac4f297b513c1479e1f580590ace1e7c6fd91e7050e462460381f3017a00343f486eb157547ee503987713fd479e1f5868b0d1203fc8d791d709da4d148edd1a71eb200328ebc56708da1424bc28620a35f002423191472f0a2d6a8b0c3e10f8a21128a5ce0f107e0f8c432513b8dc6500a889cd0d1225)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a04a1f8a73153e28f45468a271d1a1b3cbac899487672a9c1f587c90766003c3428ab50d161a2432e89f51fee39e4631824b0e6a11fc5408a73147a38a469c8e8c878b11fc39a43b3801e1a141d983c51d6e14aa476ca510e8a2a3241bc82311da207a1e2c7c90d121a143458e551e0a0f14370872f28fe3cda1e2c6850d123c1465c43b38d161a24342865d001e0fac1d988370f92464c1e28b5b149d0f1655a89f514c62a9c51e83c506160a341778a730fde01dcac44a4fa6862aea1e2cab513ea298c5538a3d078a09cca308acb14e6265c4ca855b18ee2a5c8098a4e87670ecc5b2ceb7154d2d6e591860b16b518563f3861516c90ece1f586890d0a0ecc0048c630946092c39a43b38d121a143458e551e0a0fac4208865001a4c9c74e947f047e32e204fcb0d0766027a5a3d285132e26545f48afd05a2284c4f08d6f13f9271e016803127ca1ba46484993833e4cc23abcab70c45164e1f688468a9b3bb43f740ff87de03fa157c3ef03420a3c17740ff8a9a58ea05fc1d31c4a095a02cc309244d003e157867501fe2efc2fb800f008a3f1a007c00f055e19d45df80ff20023e3c2b3863b15ea470c05f803328be4f9415780ff00b2400455d40bf805a1f1405f800d0de21d5a157c059055e03fc23889930b2526963a389d89327003c4d280ff055e11c402c8abb0d121a2c01987c501fe159c3748b2d1326011c2ca84bb0e5d269602c80ff055e11c44d285939576003c2b3859327ca1ba457a945f1921269602c80ff055e11c4007846315761ef45998cd300190e5e8b29320855f003c1cb932f22760e5c00782af00b2164c55d4991805e13a493c498da046211a1cbc2af001e159c8e183972de23aac00640bf805a432c05f43979f260abe344868b055e0e5c019800f0c1226343e289930dd22d1a4c6d32f0c8e1b8cbfe90531ee21f144e348f5958e2afc4fb4757803e00744d287a909d655ba1cbc00f055e159c855954109d60e5c37187e9008e00340a587108e532a6c4f8908114450e5e1cb8b468a9b0fbc9e244cf86224ae21cbc2af001e1ef4374856721562cb4aa0804709d623d400642afa1e6003a0f9c0470019003e07f8567001e18ec33a85f7177e186c0f98941005e153435f86c110a65bea0f9c00f2d3203fa007c059154e016407f839708e2003c0f982af157603fc238846d131a159c26782850e521fa2267c05901fe11c4236898d207a57b423185670eae191c2c4899124ca1844aab89411b6a2adc4238b312662524426790a515f3071c0d449918ace188c4c880b9264e32aa4c8c5670c4603fc93c80331b3e001c5989331299a06a23abc61b2ac2555c4a094c507e620fc3ab8b79082a0a2c160498dabda159c322861d0c3654a457c4397855e07cc0078567131a26441cb82850fd22d1c394c0592ff2159c81e87c70dd61ca4941840d05de0424019499181fe159c4c885671d5230f4997817d28061c543729165152930f62b3861d129a5eb24c8c4830dc23aa45929150872f016455d8059131a1e7c0f9946f055e03fc0078567207a35fc6058cf50c4a4cbc32189910f8e00cc682839707c6210c61e86111b6a2e64c6a8201132e024c3f781131dae1084b8e4c3d8c4602e461e4d058ace01644c6800f207a07cc15789910f8e00cc3d580ff1afe302c43285071086265c0848fd109a6188a4c8c059207a159c41f884710ca0f8c20a840f1a163a6c0069667132133d64c681f3055e03fc00780590ace186c30e96f12f9e42ac705932710861fa4432828905620acc150800d08462acc249826725e5263615781f3001e159c322861d307a25342b386450c36134c856805700b203fc74c8c0b2f9e5bc48329327108e300c3f487ab050a0acc9ad88250f021fbc4cb899f12ea22bcbe098352f6e1b3c4038758855f016455380ff055e11c402c8abb00b203fc1578471131a07cc0078d7f181636424c6c0ff055e11c402c8abb055e159c00786450c362504aab80ff03e657b46af84bb20ca11c402c87351662067ca0642af80b22a9c00780ff131a3e4c321932f03e62b0ca0186e70ace1b9400687e500b219143128cf52ff2606cc2698d528924be405485970bda0abc1778d0521e10abe2e0946f075e0f7c15794ef135a399661187ef1c3b27d41858a3c855f0abc4fc4d05908646c44324cf5801e03fc4c68f93265e07cca0186e70ace1b9400687e50c8a016467a8623156e4a0c93284c7005e4af42c5988c99eb500c3738ac30c4a01142cb85c11c1634140bc871522ca089470e8cf505e22afc2168839084533d667a87ee9c3b20fc4238865082a0f840d881d29a0b3bac3f7899717d253bc6824c5382f2074a561c6e12805263602c8aa700b2263455d4ab78a6a111c941498d801e159c55b862324ca03fc6bf80591586191481e81f328de1e7c321932f0c4a36d41008c5300126354276883f2ff2211c29a8865131a105c20793311cca08b26dac00b09da613429a939698a7003c2b38ab70c4649940f980ff001a1bac24987e9052e4efc8b74b99a8ba2fa44068aa8956f2b0c32281f328de51743128567156e01142cb85c118a52ade561861101fe003c6bf81f30c8a51bc3cf932f0c4a01642b3932729821fa4592884313aa0a5c4328151131a559439984c327812636a2e8ab713192b0e0078f92929b606c08488469113) (ReplayFast.packedGroup 6 0xb4403b82fb0aea4f4c0ef8a7f0d0b1ba43bc9301102e5b6a17dc03705f5170e2b9844724f10bee96380ff805a00c49938c90813b1b8448d403796661a1404e803709f20bec07f8a810b8629ca17dc00f00fa1ba43e2843a81ff1a14539889f001e1974344868b013a432c01b807d0dd203fc8918851109213e451388010ab60bec51a89ff0c5209ec48d847f1f82250c37d8ef5146d0bee400800f00fa12bc3e295e3141e2764ac088cf04f60bec3f089ac913f13e404e8037001e01f425780ff2246212442886e90f8a432c342865d14ee29045158a1313ba09ec1d882fb113e11fc7e0894911ee238244fc00f00fa1ba43458689123512be374890481ff003c03e86e90d161a2464840378d0a29cc01b809d113e13e48658685001e03fc29583e1156a19742ad8a81127218a40d387ef15760bc437a8fcd164e64844fa8a271ade63ac12d89ad127625142578fc09273027401b8f011551227e3428a7309f202748658685001e03fc29580371e022ad432e8a811552069c34ec7ef0a9b0c1450741a78c52265c4ca899f175e31dc4af8d25113e1a7207fcaa70d0a29cc04e86e90f8a10ec04e86e9001e1a1455a87c501fe1fbc4828b491dd61dfc30984eb27c503fe27c809d0dd2003c3428ab50d161a2432e899518ee069a01bc00f0d0a0274865865d01fe14ac2a6803691af28ccbcf90c5140922cebec88a7a18a282a30aca591462299c50d8a0306ce2004abe82ff159609ec1bd8997132a26845f488fb15fa31dc4408f29067e0d04773813d1f8a235a01bc86524b22a5c5318a8114e628f45138a0f2b022aa401b82ff04f6200492d45a194265914467454d813a03fc6d1809d21961a1400780ff0a562ad43e2868b0d122aec3c8900f1f46553c0f5939b13ea056c5938b23001a1fa422a8f4f04e20d8455f8bc481ff2a9c04e86e9001e1a1455a87c501fe24145a487310a9a1dfc0d184eb2db903fe04e86e9001e1a1455a87c5219619744ca8afd18ee28f45138e2908fe41fc61a81892b02283c17f860c817f0bfc773409d801e03fc04e807d10a2457204ecaa70d0a29cc34280bf001e2ad407f865d09f216845408a9f2c162aa454b8abb0e82276414f894312b6265c34e86a1013a42a214fc55b175e2fa48098d2521d6015c1b0829f27ee27d22d0c0ff017e640a121ca27100e5f2205fc68514e602fc55341a7914e246a05fc4f90486003c07f87c90d0a2ad41f0861521520bc42d080bf27a6069c0ce8eea817f5034132819d017d18562ad80ff22be51bc3e4868b0d1219744cb899518ee3f0423f87351236069c36589130b424a12121caa709f203fc1f086150f921a2c3448685116642a41788ff7127239e46318295017a092c121937d15e64f4c05f8eea92731f247828cb90dc21cc40d38eeb050e34fa459c4f9001e03fc3e48685156a0f8434586890cba265463b8fc108fe3b2c4598e7912d61cd2459cab5132a31dc7e0847f12363c143708cb88b47352c51c43b5946a287c542979d1f020a048ef86312d2d078e1b38997132a308c5f488fb18ee032c8e487870f0a222c0f189130b460a0c140893883c722cc3ef85631a1a078c1da4a5d932e26545f497d914ba29fc51289f321ae2a8a52ed46f0daa421c52e86292bad2a2650b975913c929764f69759143d293eabc8a8892731224434477594fa1cfc524463795c2286a0afca6514c2297453387ff290d05165328a61146229744f48a6706161ffc3c1946481ff1a1432e800f01fe01f4226815f14c62a04a1f8a73153e2a3451385c30d9e051454f8a8d0d9e298c5138807150229cc2e18a3d287e1f2432e89f504ea293c4ec86371316283c4738775135a2124bdc8aa8828b051449c8a0e949f29cc3e4865d21b211fc6e1415f801e01f43e486890d0a1b84789815f0e62069c0ce81a31e6e51fc25d8dae8fc3156c479894511820b3c7e086cb1fb51f3650f85c3143918de1d88cf31b861f8423f88f7192e1cd20afc00f00fa1f24226868b0d121a14370815f1e2632447a5947f1d9e15cc81d870d280621243f490b11e4657820a2c31f050a4df207fc68b0d0a003c07f81450f9a14ac1f5861515760a1c3f4863726451f363428a730d0a051407f800f156a19745318a970e8227646a3855b141e2b7c4ca8c771a6d18de05e8c63180e219499d4145954e03fc0a2800f0d0a2ad453985a189f21f2434586890d0a19740078a9f144e1684546815f14a23c143a589d88b43201c3e486cf0e8e276486c847f1f82250cbe483ef273113e60078a628767376450f41df94f6287c3678807122609c413d87cd140d057e37093d30346246c593849327c505163e483eb050e210430a8865180e02f472940ff8766051454c8685001e14ac5328a3f14ea27dc541865d0b423dd45088077051a03fa0a2c6850766003c55a822f0cba2aec5318a81287e29cc54f8a3d13ea2a5c6358e8d0daa265c4ca899f175e2bf463b975912be3f0434e8a27091601dc1f586150c6e1c7c0af8a0f218e02040a2904f15c6077c27c463787d609cc507815f851a18dc3f4414589162ebc63590c70102413c571814502be13e67a98b0d09f21a7a31bd32312d60bba1d9caa707661f240078685156a1a2c344865d149e4f4c3708189034e067448d9285157e153423f899515fa31dc31b82cf0af60ec47194a4f93ea)) (q (ReplayFast.packedGroup 6 0x2edcc0f89c7272a05b40068b272419271e1428bb7063a46e247bc1df001e2ad45398aa7144e28f450782ff0fde265457e8d088ebf225c434808122591d6632f8fc083bf00dc0078ab501fe077c9b983e9051a1f1c01980bb180e0d7c48b814f14c62a9c4fa80630ebd077e07f800f03be0ebc1f6875929e61b8441c93cd11ee298c5408a73147a283c92789f491ef003cc2391ca8eb3077c1f680ff195a077c1f683c50eb250323e6d32515d11d6607f8037001e00cc6578183092e0d4c3f1875918d90d4e37681991309077e0ef85750fce00dc42380ff195a02ec1ac839506a508fe4d28a8c83bf00dc42387c70c0e1f3447b987b0dc2472c0ef800d08ca08fa47bc7cd006e211c00780ff195a02ec3118ab70eb11f3601b88470f8e210c07f83c530f61b8401980bb0d5e187431188f70882205c40d871304360d6a1e2c8ed154d03fe01b800f01fe01f44e380ff006e1f342b6800f00fa3d8401687c9089a4b1c12883c5107e0fbc1f083af0062103494185b928921fc464880170fca1b843768ddb131e51023e6c037001e03fc03e92c704a22a8c4e387cc9547003c03e87c90fc61cc23e6c031001e03fc03e87c9006e4b1c128802d089a0f149e98afb28ba51bc1f783e1250602a464887350d9611fc12e87cd0c6e2a6454dcaa911fe283a54cca4113fe09ec93f8a328f9b286ca168a1d145627f43e697b9135a251467b425d84ba287a527c86510850d96004836481ff03fc553496b84f625aa4c6c00f14ce286c5188a0310022b2c13d899711af2fa447d896a83d72ad446b40ff806e03fc3e281eb131925ae1b3939092b751bc5338a1b14c228c45018367159609ec17f8997132a0dec4d488fb15fa1e143c3834120320b424a1c40d17461a162dc84990c0909765428a0714fe28d453d878311fd03fe01b80310d0a03fc0f58a730ada00b481e898d1cc249448c9824904ba4b3c93c8941055e250c55d42af80621034157800c928715b400792670b8616dc30284cb002a0c846298e1a867b2aa43148b9884bb003c34281eb006e40f451380ff14e626341248031005a464c7308a6315022aa454b8a0f15763eec4fa8bab1e8107ae342803704ba0cf40f58aba9257003c30298708eb30ea49328601098d0cf601b89c704bb1a140168031006e003c495856d1286618c426825d305e0fbc8c992cf24f2134c4a08a631502289c51e8a9f100e0cf47c48abb06164c8cb7089f4867b2a5c36a83ef006200b4c179193259e1eac4cb89750eb21e047b68aba84bb00dc0188685125625244a19863109a15b4117802d001e298c5408a97144e28f454f8a0f2b021b54403827b05fe2b7c3a08997132a268447d891315fa220430682d1031a01dc7a48ba311b6256c94180a9067a09747f9495b8012170a4a4c56d001e1704b1495070b7212442064943925615b4342802d006200dc96387c904a20f142068ba309324f4c47649398e8a2942342c68507d603fc0168031006e29cc70788432326093c432906707d6003c07f90cb0d0a24e4539856d006e5c3c731802d00622a045318aa92bc62a7c5078abb2646472c4fa82f91f12265c5f490eb06c23d6400683651aa924e601b8e63152d1a1601b8e63219600c4495856d0c0e1a1401b8e63157524ae07f8a7291ef2c8cb5443658922366a07fc0ff154d0a7e5f488cf1476490c4ff403d807a0cf207fc03701fe24ac007803701fe0d9414f88f70b3a2ad45318a970ab600b4018898d232609245548a81144e2a7c44f86d50fde63ac3a082f113ea2ea44ec492b8f8a263237dc80104f61bea459c8b3147123de1b28aba91d30bfc34b48a7a8921872422c8f7114e28e214fc4f901fe432c2ce8365001e2ad455d8a970e822aa4af18a9f13b2211451e829f1b8a265c4fa87ef05f20bc48858a0e908b003c01b80ff06ca432c1f5970f09f22aec2ce8ab526462a5c3a089d911d22a7c55487ff2bc60ffc674886513ea21141438bfd02f6093c966835722ca52dc38848f7949e2a6a344c663213d0d9600780ff0b3a2ad401b92c71cc61f241f083ef04a24f4c4e3946f06ca141c5418a6514522a845478aad14220b7c2ad86cf0c524a1a1b2d46f132e26545f497b915225f8a0afca67143628c4501836705fe2b2c13d815f132e1ba479f40ff81fe0d94a6c8a3c81ff13e42ce80ff001e00dc344852b06ca07ac5138d4b113f2a7c4038a970daa00b4018800f132e2654be4889f302107ae01680310f8a1b8c3c88e4d2a9e07ac9cd9591164e339a44fd82f07de0a148c9889e91c30a1444fc7e105de15d468c47e1850a43da344caa707d6432c07f8031006e0d9481f824f18c61a169918a971aaa1d040ef89d886cb03fc55d42fba4ca4f420efd6a5125503fe8af8a3d0f9200dc96382511cc64f4c27c855b07de093441f822f03be0bec331865f06ca28a45088a8f15c609ec07f80351f6232742ba868486cb0fbc50782ff1f12265457e8d09144d0cf61b28403040a0cf21e2c0090dd6170c39b42fb83be13e42ce8037258e0fbc12887c9001e2ad417d83c5258e0fbc5088e63145209ec3e4825127a62a3c2ad8689138e2a82344c8070d9e370a17dc59d156a283c3e482ff1f12265463b83c51f81077e27c855b0b3a00dc96383ef049a09441d787c9107e398c0078ab51506281c50f827b05fe1fbc4cb899515fa) (ReplayFast.packedGroup 6 0x510a477c09f006e077c0078ab501fe23bc6c0895914ba1b8c3c8900f1f463d347a7870d02b6119452f8741001a05bc4ec4a5f9472288cbbd89f116a21fba52ec09f11de00dc07f8973957625669e193e491df027c0ef800f156a23bca6c86e30f22403c7d1870d250a2afc0ad84530fde265c5d788e514c634cc312845506c20a944fa48ef813e440c0ef809f01fe23bc55d86e3314123be4ac83af11de283a4add44d3042188a4acc037108d0cf61f490fb2f4200ca0efc1df013e00dc19e88a78f86370219ec33d07da198e07f80328b472cdc32d433d83be25cc04f41df806e027c19e81df29e61b8c41c895916bd0cf601b809f03be211c371879125fe1de4b8d845483bf00dc04f80ff15764f943de86e907da20fc01984e91afa5fec883409f954e027c00781df156a03fc01b833d0b460f7c42387cf0a7229cc3318a971576229c3f782f11aaa1d045d589d905d2483c59392f8914f003c513946f14c6156c4cb8995175e2fa455488a714fe57fca5794ef21220d8418d8285247d229ea3786d52bc6604418d8b4a8cc7027c2d1833d006e0f7c423981b03be5c3c33180ff0f9e2aec9918a971aaa1d04c41819713b1198e14683df21ed168e539833d0b46077c0078662836345ec0d84663a8de2ad45318a270ab62aa454b8a0f1576578c5408a9f0daa09ec4538a5d24fa63043c0895b1dad168e539800f006e2ad40ef809f067a298c1ec970f01fe2aa454083d9001e229c1c2828715e60d5c05a8abb2bf205d40be81fc8a43133c3f7433d813e003c0ef80ff006e13e4530866307be32ccbfc87c70b4651bc53995e31502289c88a89f506364e644ec914d0a42350419e89968b47168c019466394c213e400781df156a198ca378a0f14e6578ca1f8a81153e289c1828a5d84f61fbc84d8997132a1b6c36e8be915fa31dc875880d06e21a241b787850479198e53084f9006e027c00781df156a03fc6e087c714ba0e141438663006529765398a81114f2a7c26787ff0c52156c3f78ce1132e2fa44fa880d141e09cc7ca80650f0a1e1c84d888f0db640223afc6cf047f0be411f45a387be0a3405d8663122e06946f3427f83124f4a11ec88f111621bc3af80810479027e553800f03be2ea404f827f14665e7c1dac9ad0507308c6a5427f94c22ea401b8a5f013e09fc00781df156a03fc2ad8283076a00bc52e85a30e721d046a58a371392003c453817b24ee4c1cad14a5d8fde156cbbd8d4b146a28ec50b89e50daa63aa1dacab50fde0bc4a3783b514ba0a148bd93c305ce2fdc1744a5d8fde5dec52e8629146a0c2c4f64a5dabae269c6a58a3b0daa2a221dac5a31a966022141c09f0ab629845d4803714be077c13f800f156a265c4ce899514ba2fa44b88c77050a5f64bdc8283005e639c3128629114e1d044e8428397d2156ca3780ff006e003c61d95ff0c5256d480986d500660a0c1f883b5108e12243d591190e4930ee0078be92f7251bc07f80372f3a3bd43f186e50dce4a0c00680b9006529860ef8aa8914f0a1418e9315307e1f8c4534a5f83be30ec13f46978dda263a0f1c84707e2264c1a9912f28e9027e0ef8ba928de09fc0078ab514b629645338a611462286c61d8a5f287630f4316862f062e0d9c3f789a903c61e1c04f8696987b233c4d68c231a9130ee07f803710ca1dba5d4c27f03be00dc1f48a4e92b7114c32fc17b0e290a7e14f865e8d6f286cabe895a84ff1adc0078ab503be09fa331c0bb07da0d6232fc9970a0d0ee68468ba884ff298c5408a73147a2a7c5078a971552578c36a87ff15be0bfc61d909b132e26744ca865f0cc609fc13e8baf17d225c457e94af23be20341bc8fa50f0a223c0c783b90f5e1d6235bc00f03be1adca378a63150228f45078aa92bc6289c1d882ff06ce1a5c61d4c3591de27fa5dfc3532d7d2ea65f48baf0ab63bcc82a8457111e455459e4b3382ea2c9a35bc1df10ca00dc41f80ff2c6a32b20efc1df32061ada38dc84d23591ade5538a3d14e6077c38d8a97001e00dc54086b7144e2ccc3a08abb17522762599c9f53022265474646b78e36077c5df8a81005e2a5c00780ff14c62ad41f48b3313ea3a344cb8baf0e82355435b89d8977f00dc07f93c32fd52ea6c66981f319a0c745d44bab8fca0a3c1489882975305ec77f817b1c9e568a4e3c7e9138e188a599c3912312301c05a80bd0fc2595c0a78ae1843607f238dc71b154d271e05e93228b271f3c2c980328e372a7c53981df0e36271c5074add957e4a1484d49c789f22a5c56e86d50e3f003c8548243132d1c6e5078add03be2a5c36a800f156a13e454090a9132e26545d78afd18ee1d0439f8a5113b21c6c35b871f075e063c03f82d48e3f2a5c39f87412152265463b848b0ab61a244cb8baf15fa26744b88a5113b2226c35b83af0eb21c7c67b47598e4a0b3c24491548d6f2aec07f80370d6e5faa38dc55b0e3633da245c48b0eb11ade4238539138e18945918d332ce6114c35b49c7967e187c9918dd311ef02d45f8423f84e6426a0efc0ff006e077c4268843188a5f9a0efc037001e03fc0ef88f714c62a9c5138b3315c2271c11f4b339f2e2ba6a7489f4938f4e641f889c695c323dc3708f4f03be03fc6a08573001a0a14370800f034a05d40ac95cf03fd2a8e0cf93d2938f271c019428185024f9a4e3ccc7001e))) (q (q (ReplayFast.packedGroup 6 0xbc2b6819a86cb15b49b9828d0a72271a05fc17329b2027c01e8037030e385405f4187a5fa524c70740bf82e6536404f803d006e00bc2b680ff001e61ec2958ba30b6e01dc2e0818706ca366caa88fff19b62cfc48b8b230c920ebc48a8507132a267c57e88af017d061e01e8037013e05cc1dc81868a5715b429e8535106a383a1dcc4a10f8e3c4a0c7c4a1157505ce0b98aba830f003c30296c682e7027c01e80ff203a12843e38ba302e61a3417293ce82e700f401b856d013e12842db85c1174601dc663884d203a0ebc007802f1662023c7ff92f70a0e2cfc4ca899f1646192457e88af122a02fe05f930d2ed227d205fd6611405027e01e856d01fe00dc019809f017e53740c7817307e202344218a4f174616e455d892b092212ec4ea82e905de0c8420f81ab0226051c05790530e2905ce01b803d013e03fc2b68033017e53741dc84f902e64f6c97d8bc909d6041c006861d1d5218940c3450db18627e40ad80631ddd0f8e2298582830f14345134173807a00dc07f856d0066027c05f94dd031e0ee40c383e31c1e24ac27c86e309224f8c51381730c4a14320b9c4910ada45a430e8347001a041c05784e30ece16e401184bb02e61c520c3c09f07721b8c01b80ff007a15b401980bf29ba003c52783af298e043408485b90c3a4f8c2e08625250a2634283899713422ebc5f488e51102305c0c392712bae1f5c7a3450daed62aa2245d277087b628c9cd43b99576063e04f803701fe00f401980bf0f7a452a05fc09f006e03fc01e856d006602fc0c783b9298e04349608ba30b722c8c25284bb227610f21dcc03701fe00f404f80bf0ada00cc0078e0f10863c041dc843d0dc63e8c8078f4d0e1a3834232846f02962754c15800d2212192c044850c887b063c55d43dfaafa297a1dcc7671ed1063e01b80ff007a027c05f856d0066003c9f287bd0dd264144ac83af298e0f8c08692c1174616e43128b230c92206c40b84990b8211d4a7b97cd157e1fbc4cb89a1175e239447d888114c6289c51e8a5113ea2a3469a92ae813f00dc07f803d006607ac70787cf007a4dd401e856d006e003c07f803303d6063c9338e0f013e0ee437083df25f62f242db9557020e1034302861d001649dc791873309962be438a43df87721b8404f8037007a03fc2b6803303d6063c27c849f27c627d45138a8115523eec50743b9813e00dc01e894901fe15b401981eb031e003c527946f11da12649ed92fb17924c9c0808107081a187426f86250cb62e6407380e5132e1fbc44482f11dae0b1c21181c3171507ae2b6810d02121d5c5d1418f81fe00f40198e0f0f9e063c0efd3bb15b22e8c6fe92cf1fc9063e07f803d1c1e00dc3e7809f0ada003c4a180ff007a383c01b87cf1086213404f89490066127c3758bc900ee4d6c28389951c1a2bf41388a27141e560416840bf8ada5c043cc81f1072646cc58494571b25027e07f9457013e00f401b80ff0ada181ca2b800f149e00cc05d92830c3a002c93b98a8813f00f42b680ff006e00cc05d8623156e2f24046803701fe00f401980bb0ada188c55b85b70b822f2403b800f180e1c6c283899f115e60e201ec00f013e077c01e852b0f7a1ba405f84e914c102fe04f81df006e003c01e852b27ca0ebc3de86e9145229d45418ab501fe25640c78a11147e09ec05f9779155902fe374818f147e256450893e50066042408194c7075e1ef45148a75001e29944ad84d309c60ee40f580bf13ed07aea7b904d3042609457b80e900ae268a05fca1104f628fc3748a750ab62b1c1b198e103d640d405f43b9b1422a3a05fc36311ca0a941538baf0dd23bcc4c589db017e059c0b0979b0c4a222cc2d886920da066464d843c83d709ec4788c98817f2ebc47291110af900f604f803711de00f43e190fb107e02fc1ef8864817f29cc01b809f03be23bc01e80bf0f8603fc41f90fb082e10540f583af09d2003c55a8aa907721b8cbfd8e730efe1e0489c8df925ba074c8bd8eeb0fde1ca43888997132a114c5d78be915fa371c91e97d287732aec0f5c09f03be00f427487c3151102fea4990fa807b003c47781df013e02fc01e81eb14e6298c5548a81144e0ee4314911513e90ee6c90831b229907ae01b80ff007a23bc9e18a4e807b003c04f81df11de02fc01e8aa9006e03fc0c78a63152e2a045138a0f0dc63eec3a089f51aaa27645fe817b064e414c388917b2b0e612a0c7d7e727c900f604f80bf0dc6003c47781df0ea22ad401b81eb0772063c4598a4f298e122c5408a27100200f44ff8ef5132e2b7a01ec00f007a0bc455f917b2db9122e5428a411456284c17f803c831f027c47780370f7a4dda05fc09f01fe00dc4b980bf157500f62ad87ef132e26544d08baf17d223ec57e8c7711021684245868904f60ec46eb908d05a2063c0c68ae3010222d401e8fa48773296c53386151436280c518957d10020d9c47440bf801e23bc0ef809f156a03fc01b93e50f7a1ba401983af07c6057c0f58731186a06241dc8507132e26545f48afd017e16821dcca1f145656d44fe8a2115960bfc4cb899513422ebc57e8881077248f259bc14f035123be04f88ef166e1b8c3c88e72966f2cdc55d4b4baa9650aa59bc09f11de1f0c0ef84e915131ba4530d7fb0efe37e43984a5f94b628c47b289e891df23bc5394a5d82b6) (ReplayFast.packedGroup 6 0xf403e817300aa00dc24186e1089a03fc12e81df310a3d3c8ab87c704da078c1f887e7164e43046fe81a52b56407caf441df801e00f403e8173006e015412e80ff03be09b487482d7889a20f2136c6e1195e2dbc04e425d80aa00dc01e825d0307003c03e86e1030626140ef8b731e9e620212ec00f007a01f402a80ff0066078c2b985750259078e007803d00fa05cc02a84830dc200dc30d862324ee3c8c05795b90045077e007844d00fa331c4288b3080ab003c01e807d006e015412e856d03d6078c0ef800f007a01f401b805504ba15b40f181730f56283c874802f089a289c51e83b9076209ec05492830eae188cc288ba309a601dc7e8873311e2062416b425d807a01548748173001e113401b825d0a1a210a12ec03d00aa43a40b9800f089a01f4290883904ba1564593826d1a3e37f423f807714e62aa4a0297b9096226b2136c00f007a11340b9805521d220f212ec52110721eac1368173007a517402a90e9001e113403e803724c6499c20684130a56189430e83470152134c12e8fd111e256d4af286370c523daa206c02f0a82155c20692a52505155e24986eb218245ba2a0c9d5277e124c8b7452b807a00dc007817324c61484136805521d200bc226807d0a824a0c05480b9001a2d54a2e841304e20a242954413882628c2295d45d04ba51bc31b852b130e204c47f893b29f648da2a0c7ab28ba51bc24986eb08a2134c7e887e90c6e24341388413150214ac39d8aa88a5728745108a2b123e49fa290c03d001e01548748173089a00dc423850d87e220f2209d46f146a28ec50b8a370d9e2a621f9c27b0d9e49f2136c03d00aa00bc007807d04da15cc2ba8365901632e2176d4e7238d09b61b2883907e6003c0b9803724c600f402a90e9005e113403e80ff05da09b494186eb0e660a860cf8cb884db1e7c08380b9015e2fe46fe9327074e003422882a1004609b457890c085db00f402a800f00fa00dc3968757020e333c17643b9877228f21f9c00f007a05cc1b287ab141e20e402a90e9005e113403e8037144e28f41dc80a90eae188c30e84d31fa223c494184df089e09ec1d8865b0e6603840c4811300ee0b5a1dcd45d15350d9601e8055005e003c03e803703c61f8c2b9919a83c700bc0078c3300f90156007803d089a01f407f81e310a201540cd803283c700f4007807d01fe00dc622803280ab0d940b9803d001e113403e80ff006e214441c83f300aa32bc01987e31326498c933919e80ab003c01e844d01fe0d9442883f300fa01543f185730aea00cc689800c80ab003c01e807d01fe05cc01b92631a16499c226836510a20fcc41c83b91a42078c01989d50a82003426d86110cb6039402a82e50e69078e3cf800f089a187430d94490066003426d80b30046078ca3b83a704d9078e007844d03c601f2136c26d0aad0ee6007803d089a05cc03e80ff006e498c685836510a20fcc251853513aa49e497c8ccf007a003c03e82eb0e563d3a1b2c03d001e01f407f8037195a211a0b9c00f007a01f401b884915f6210c62287bd077204241b281eb02e50d963708fb72f02220c8b2904a82e70ee40b9800f007a01f401b8afb0f7a21246228843082615cc2ba800d1d160d94324952b0aa645bc007803d00fa104c2ba8573001a05cc9da4413806e00f44248843077204241f890e902e6003c03e8afb0f7a311422680ff298a36c4311926518a2349c8b743b9801e00f403e8037109231143314173801e00f403e803715f61ef44248c4510861c9c5b781eb02121fcc3ab8573094612ec0b98ac31646220a0b9c00f007a113423f803721262124421807d15f61ef45b781eb07e21fcc2e081090eae15646228573094602fc25f83af144e053450781730c4a0d9640f88230eba51320b9c173100e29c46958a3a82e72a3413d87f505e205146958a72828b28cc51d8145167905365358a0714fe28d453d827b100e34240a2c6cf209102fe52c8a1b1406104c87298b8807b00f4553409f81764a0a01ec03d006e027c05f814525fa5fe401b809f007a051497e80bf0ada003c0a6817313062bd437189910166168a0b9c14d006e00f404f814525fa20fc0c38e0f081e105400780bf005e15b40b98ba30b6e17047ff92f719b6187431292771e46298c1608521132e2ebc5f488e529de14320c7d769142505ce0a28037007a027c24a84a11255053604f803d028a00dc97e883f030e05342b685b70b822e8c03b8e0f081e10541d780bf005e3ffc97b8cdb0c3a18941608889132e2d1c5f4831129de27e20a6c09f031e00f20a2c09f007a00dc0a283e9203a0d9455d4145817e027c01b88a7077200f42b6809f005e00dc05f814d007a00dc0a280bf013e293c2b68037106a61ec2728172877302fc04f80370a7a37020a2c0bf013e003c8128144829b0f64b878d9a828b00f42b681451746027c01783b92e9a023a0a2c3b9001e02fc04f803d0ada00dc24a853d0a6a126c707862307b202d405e8351069205ccb1487e9029a471c0a28a4b10890ee6007803d0ada02fc01b9263013e00bc07f901d09421f1c68583d9272e05ce07f8037001e003459f927703fa5a2c61f91b2817f00dc01e809f02e602fc1b2856d16a600bc07f83b9196a1a34b4643b9806e00f404f8173017e0d94a6c819b0ada003c24a85350936186cba497108337)) (q (ReplayFast.packedGroup 6 0x10418b8037001e298c2e38a2706ce50fc404946f10a61a4c41390a91352265c4ca878128ba1e143c38be911ca31dc46791df0c4a222c4a8824307d6146407d820b152e1b5480984890501082e01b800f14c6289c42987c704162a8c4fa83ed13b10fae1b3800f287e298c01b86752786211c3e786e107d627641f689f51a823d3c2b9800d1bfa05d4af989410e250fb613a9759054e01747e543eba732253a121c8fb144e283c121958104f60c563aa833e841700bc01b86750dc22cc46cc82851e9e2c9c0ba8c25169500ee54f841114e600dc4298a3d07da00dc0b988090cea00ec178830b05fe0c544fa8a0f13b20fa440a970f164e003455d86e5239500ee1f68037152e1b54007869302e6214c1f5851914c6156c3ff802f008219d441387ef2136265c4ca8271175e2fa44ba8c7723be1034a5a96bf083204d41f88a0f0c624dcc39c87ab04161e1c447888b1232254407d8487091200ea07dce29215e03ec337420b935245dc1b081dd04151036312863d081a53c220cc037152e1b54007869302e6146453187ff213609cc4fa87ef132e2fa48ef82710ab600bc0208827296a5afc1f8863115764c8c0ba84191ae226a220cc7ef132a31dc4cb8baf04e2156c1b08379058a223c445805722aa25442c08489036e4ac433743f187e22aea1f6c3ed082329cc007986687db2a7c539817307d613e401b86750f8e4dcc429855b07da189431e94f126b610363ff88090fde33844cb805717d220348758a3d28ba0ddcb4989f487db00dc33a83eb0f8e4dcc42983ed158a010401794b5177d0fb602083eb005e52d4b5f86ed09f2156c3e380370cea211c1d793730fde265457e8a0f00fe0fb21f8c7ef132e2fa43ff8ce919c243ac4fa805706c247421f6d0af1fb60b521f5c037008219d42c9800f1c1201040b98033101200dc33a83ed2e1e4c9c05d83eb051a312c6cb835f122e0d84208814f110648cca2e82f1181a26a21f5c173008200cc54f803707da202433a970f264e211c3d583f107d6283a1f8c03710a628f21f5c7ff006e2b2c4cb8be912ea0fac31294f119ba365414389f487d702ec01b86752bf6220c269919482e705cc55480370cea0fc4c1d83eb008200cc01b8675108618fc847853928560d2468e43f187d60104663803287d700dc33a88430c7e0424a268b612dcd0b5e1f493730a7214f4b3895cc855f0d8c796990a82bf00dc33a908f04aa210a020c0370cea0104157818302be2a9a157c3ef1085060ea6f867a82bf010401b867504da003c0af818307c2210a136c7c9107d057e02080370cea4052020c041154d03fe2b680370cea18743ab86b50b6d0106020856d001e00dc4258853005a19d40af83ef305e4b1c12992cf01fe0abc2e18aa914c6289c51e8abb06ce5b5457440ff82be0fbc02080370cea60bc12992cf049e4b1c2b6800f1096214c146820b24660d841788aa914c62a7c51e87ff1a96178407f899715761e0c3c2878717d2239499192091b32223c4fa8337118e425403190f882bf010401b884b10a6057ca378aa904bb15b401b8a27147a283c13d82ff04ba23c44cb8d07159601dc2e08c2e84bb289cac08be911f600dc33a8a27147a25ac507423da9aa278a0efc6e127c5057e01b8853109619d4731804107d65c3c554856d141e2aec99191cb147a003c53189f506ee09cc84a4055811e2e8a020c00f006e214c02a815f0082077c11e841913ed08f601b8675001e298c5398a27147a27d42e3889f1951077e01b8675305e094c1f7802d00622382020c0370cea057cc178253049e0fbc02a884b10a600b4146970f041648cc177835f0fc20d841788077015202d41d68203154e2aa4539800f14c6171c2ad90a9215e265c4d089f5152e01042448a9f17d21ffc80990eb23ba09dc834415f954e0154007803710a6057c0c1ca7314c62a5c50785c7153e2b7c4cb86d50485057e5398a0f001e00dc429884b00aa298c0af867515760facb879323030605cc54f85c7157e1fbc4cb8a970ab657748094183a3962c9c0ba958a82e700dc4258aa882bf0fac01b8675108d009e2ad85c721361b5c36c823d004e2d3a07fc7ef132e2fa401b86751352203431283610835015600780371096214c33a8e630f924b1ca37982f075e09449e9945d00aa29945508a75142228a45568a3f151e156c13d91c90d9e418202ace0902be29cc2ad8a0f28ba51bc554805504f6289a02ad7f128da26a44d6983705fe23043678a36807b1a2c6e74037801e00dc07f803d00fa11340b9805527ca1ef437483af298e20fc42881df1e2639340c1895920b209742b68f611f4e4f8c30e847502b61894386878104da290450b89ff13ca0bdc493426da50a09b416b83b923923cfc3bd890d061249c21dcd8e9143d0b5e50d97c3124e27a2136ca67150a52745154183801e01f424b818284bb00f4007807d00aa1ef42268037107e21440b9883c83c718dca02857d126e24ec57e89ad2f3e472440691bb13f9077e01e8037001e01f402a87bd107e214437493e502e6113407f81df20b209742b6861d03c61cc212ec00f007a113407f803700fa01543de883f10a205cc0ef82d683c749dc4528df90ef1077e37493e512b20fc42748e712fc2438202ac037007a003c03e8173089a0154370848303be15b43f4861b0c46078cc4941df801e) (ReplayFast.packedGroup 6 0x27d414383271c962284348807902ee05b48d98b2326721f342898c64830731dca1f8a730b4a0b2c451403d804e159c3228a8d0e8a294401e8a0f151a1d1452883050e8e27640078aab153e200c540865d1d5a29cc0a285cd17410516322800f2ae620c4a0583af00aa0c9c45080792311015632291d70f46087cb6583f708c62c7a01ec687093217b4a898e9919aa357c2319552807737d43eb8688804f2a9c013803d0cba003c5558a97155228f4507971305fe26ec6118adf1aaa17040e08a630b8e00ea01ec65d001e009c3708aab154e2a7c5548a3d141e200c02a8c7d05fe00f4531403b9f1200ea083c683093249ca07fcc2301f738243f74055801e159c9f8864510c61ab4347944508e64fcc05a90a6804f1974007802715562a9c54f8a63147a283c4018c7d05fe00f64dd8c231f1242a401dca810ce229ca013c0271552003ca22803b0d5a218a01dc64514a9009e32e800f004e19c45558aa7153e28f45078a7305fe200c63e89bb184600de2ea87ee804f159c0078863154e2aa451e8a0f05fe1914bcb82db104627d41b097c6801f015401380370cea213c007807d198e09b401e803a80ab009c01b86752da500ee007802700fa00dc4278cc70cea09b422698f51f22421482c803b006e009c007884f00fa331c5e780550ae615d43f985fd06c903564ff8a3704f6051202ac037001e009c226867500fa63d4842884f04da416441f8cc725061d5c00586eb0e6606a46938db080771fcc3708483110617f4311863d29e215cc23a9402804f2a9c01d80370cea015492a803b00aa009c01b867522c203fa013c03b00aa03ec01380d481f7496401e4027806e19d46d980fb020e003c5318a3d14e62a5c5138a0f2b02171c400827b05fe009c56f40d58076015406a8aa882e70894115842882bf05f43874107806e19d42b6867b030600cc0868109185e2e8c31185f1249503ee95a80d5806e19d40af8843006600dc31f908f2262513202ac03b006e003c429884b00aa03545138aa914c628f41da91c9119e1e043128e730fc62bd206ac4e90f8600dc33a8b6d164e21e431197291625015600780371096214c01d867500aa03ec08380d514e6289c5548a63152e28f42e3880106ce0c5c4d481730f0209d44fa8187157505ce1b388010b8e42a44d4909b132e1e0436686d70db22fa44728a8d119e061c31889f5054a085415740d5806e19d40b9810730fe03520c3c6e3324215cc2ba97ff0e1d05ce3e2982e820f4f941f7895881f700dc33a90cb0679015600780371096214c01d92b500aa289c5548a63152e283c51e9581100209ec17f825d14e642a4013c997132a0dec5f488fb15fa31dc4678f290c62009a06ac0370cea30bc5d185f10d6a470c2524055807600dc429884b001e4ad433a93e50f7a1ba41d78a271552298c5078a3d100209ec17f825d1e7e29cc4cb90a8807700ec553404184ea388201dc0370cea00ec02a80fb00824bf441f4041953e29cc01b8675020e606450780410076015407d8107198e2a5c27c80370cea60640b982f105f227d406a81871dad035601b867501aa20fa0c3d4f11576099c0d88c5282e71b5401b867530321c7a083c055006e19d401d80fb198e05cc404946f001e20fc54b86d501aa1894a7895d1135a24ec611810705e2298c2ad85c70afa15fc4608abb08a6015c14d989d13e9041e8548a6281ab14cc29c802f006e19d4a1580d50d8903ee01d8041006e19d407d867b03d600ca07dca9f01f600dc0208a3d01ff605401940fb82e6015401d8041030e03ec01ec03d006503ee007880928de03ec52c8a1d14de281413d83b1020e404c2ac80fe820f265c6a540ff806e19d446b40fb806e19d4421800f10120ffc07d85c703361eaca3783af20b203fc4fe8a0b06ce1b5456e81070fc62c9c121935b1351090e3c091e51da9041e2e3855b07fe00dc33a861d0c4a0a7a07fc5c70ab60ffc17f8acb132e26744ca8be912e22bf408382430fc60a0436a80ff20250a065f480370cea2024a378a232e4e09ec31288831f09090e5f480370cea4a0c30e842f0c4a455480997268337221401b418794e601040b9800f007601540c380370cea210c1d793c30b8e283c404946f1596265c5138be911f65f241b3827b062a47220c3c0370cea0ffc404800f0ede03ee70486b680ab00ec02080370cea58d402a80fb0ada19ec41f803316e214e45838ba281f72a7c07d803b006e19d48d68a3c81f701040b9800f0076374401b867500aa58d43498827006614645318a73141e171c5658997133a26544b88afd18ee2fa4539943f152e283c2e390130daa0bfc0839155091203ec857895701060b2c43b87af01fd041e3ff91df020e26a440683790c62223a083c7850f0e223a07fc5c70ab645543ac8489059a42ba02ac3e9108500ee54f803b02e6010402a80ff006e214c33a8107129a00cc97e81871c1e066c2f886b5002e573429a8ba305c20b949c69710833700dc33a980130e1041e3ff80ff006e214c33a819b006607ac08380b917463f946fe825c80ab00dc4298a3d007600dc020856d01fe02ec01980bd0502015429a95cd0c4a126c0068495048605cc3ff800f14c629442ee8abb19d23aa44fa4281806e19d416b4243894240741f4805480772a7c539803710a600ec51e420b8632272201dc1730076)))) (q (q (q (ReplayFast.packedGroup 6 0x21161428bb72752430241cc4991aa631042999272906b1b847898815a5e21cca409cad1093e067c370898515464b3c006828f1bfa4b34c3f4807943a19d46c288f3137631222e4ca1514f229a45218a2d0b9224ca3f0c85b30d11f3e2b4846b0b32459438947cd864e5cc23e4c661001e28523e2c5f91f8d1e6650a8a2d04f61e623e1c00f14851cee2e7873a8f7b610451d47af946a281c6848a1e8e5329043948a128f331a245438a43142a2ac453c8a2d1d2e2b3a3bdcb5719ae323c8cd476f931e010c814475f850a0c7c7568de3203e2fe40d2988b00123a823aed3650c3a18842d7853706791d663f185730aea00340cc8f168eab5914509473b8e3e48a2394cab1283e361438f8c7c8e4f31fc6a68d088e3f26ec383c8f3128a1c1a38dc28916a91c1e7158d2e8dbb598c521414d829a287a36cca6b0ab6296a36bc66118922e3c7e046b7801e3e8234cc9ff231a284a346c35d06ae0424866468b875e0d5c344cf9f2cea555233dced5142519d677394e305a9198e75d8ab084c754e451041e383c6198c02b98f90cea098c32e861e84c706fc4dd89b9115a25145f48e3323f2280c1318a588ceb284c97a941f14ee5efc8de88a88cc70b14a5e83610c6e16944dc89c117d222048fc866283c7114c5588a43150e29a47d0844d1f3e18a40f1437b86f629da337d6751dcd198e4ee8a411f7228aa329d2272b1e42e230ad03324be0d622e1cc7d077a33944dd4593821e16da286c089099717bc3fc832d083321846b540898c8a02221f8c90b174a243c4798dff1e8a56c2044c3f10bde1fe4192808908322eb42b291671fde14321f8cd6b109217bc3fc832501122eb42e186e108e611ac2658dcb07e22ddc2c9817902de181e01185a380d200322c9c5651f463d6c28644cb9bda205c72b43f1aaa24bdc0b78353033200b47d187d127a502262f787f9064a0bc45d68d6b10aa215c42483f10b8611c423584f90112372c26592f681133ffc03b8ded1036205c0bc8feb0e1e3e8c00687e50112164cbad8bb48b2751c42c995250b4a26ec4e088f31102168a2e1cd6b22ce37b440b972487e317bcad085ef175a1fe41928d6b05e2170c1f88b7689634d1458f835887e31974258846d10aa215c42485ef0aca357c286868700ae3ddc7ad8607250a18545218a8713f628b47cf83631efa0fc230aca2713ea55cc4dd88e7250a148451e45a18b42281a2d1d2850b45181e6de934518425c0a2e1c5ef0ff20c945d68d5f0c8a120408792f68b4b3804aaa882e8b471504ad885a193c227fc7b389fc8b27290c54389fb142a28b47cf9281184e0fc2258c5ef083612c427c454193da28d42a08a068aaf583c51e89f517c6283a2a0c3bd17c514aeaaf80228a430c247a1450d9abe19147eb44f98bde159465e8b76896317bc2b284b1099700bc0878c6926bd12c697b808f0b2a002432b8476883715942cb93c1008600245bb95bf0b75106634c8b950086357a208c17d004510364998a1487ef051c78b43f19eca290a1f7c57700fe32ea1f6c6dd12250fae1bb8c5e87d3459409f43b58dd243021bdca05143a23fc5194365945a28744fe8a1f1c7a278a1a7cc8f09d90cf608782ae862b07640eb826703090b5e3708c4d15a20f745b842cd8926119426542cb80462fc470342af801e1a42152c19d194d0a7e24b854909950a6e5bc93d500450a061948eda84bb2154410881f0ca64132121c7f9064a0cb409b8f9f14860cac4fd8a1514d228b41b18b2f14f227ec50a8273148629a409b8a2d06c638844718afd250201dc617982283d732ec3fc41c1942a28b44fd859d06c60ec40cd41b1850e0b048bf806d25a5066e4fd889911e6243c73d418786120ef469788f30421060e0a887e70fca261439887c10ece0d1c0194145b00e4e6a02acaa90ace009cc328645136a186c0c180791502179c546805515761d146bf8a5080ab2a340078aab153e200cc328645136a159c30d818300f2283ca0d87470e8a276452883050fde26545d281452ae62a741ea940b231201520c1c00f10c623b4322800f0bee5a646af89410a0a118caf680d7008a00bc018934525960d3c4884027804e2a9a083c1890e6900f600786830b5a49ca013c03d004e2aa45078cc31502041c53185d9030626540c3418399862a040078aab153e200c507865d174a31dcab98e192c3e20b44188e3907161ec43d983af10ee226c49181b11c52060c0cd86db091906c6370800f0d0e1a0c0198e0d16b62c7ca05849f2cb223dc1ad419b98ee50fc53981830b4a3f0c36e9050820f009c01e8aa919862a040078aab153e200c507865d0c8a066c4fa82f9020e26ec61187ef0b82178c0e08a50820f330c00795732c3e20c41c5940b0dc20ebc5f880b506b60d641498b491c8503c6007810681df03c407782d0833719142b3839b0336209437287071d522a520cdc6450ace0e6c601882508e611ac7ad93f30e162fc4a59800d068e02d4144954a807b2a9c554819b007a2aea0cdc027001e19c431f885918c201e45558a9f141e2a345318a7313ea200c3af407990b218fcbcc403d804e1974007803d15562a7c5078a8d1502298c40185d90e8e1d144ec8a5100f21a1c3418499006643643d5882d1376308c0c3c3050fdd01e65468a9f0d9e003c555880314c61974756943f14e63bdc513838b047e) (ReplayFast.packedGroup 6 0x8a54dc06d0ca21652264c6e11a7e2d142644a998ad615a42b2800d28c605d425b4a5fab2615b452f4a958bc2298a52fca612b26297c2e08a898ce216da530d78d2a79164e0e7891a8993164c26444318fce10c252fd59309325bd453285df14a52956b748aaa949f1ba401887bf2381271e527942517b2214425786e9056a04a409b8b271b121fa40068a2309d60d1c28a938f138d293e3748129064e0e645bc9165070a1424af087e90aea62d459349a387ae0d5a40bc3d700651cb67f2872f303a49ca2b8c5710e5a109413281c30e9b1cc44c287d08e5b040c3a64571885a109c0e1916d0e610ad615a94f918c113263f382891fca16ea15ac84d073604a419384c9056a15c474d872d0fca0a14145936f1fca49cc01781cf12a91cb61cd83271d36205c0948cb1057e34fcc7c8229206262c4aa046858d0a16fa2b8c3270fc61f9c2b89315196237ec03842b5902e0e6c19386e915ee1cb403382b5057e1fa40b6901a856b205c396832705691cb6374890515ee0e6c19382c705825fbc143828b001a3f945118733024a070c4d144c9902e0e6c19384c90dd22bdc482872d05825fbc143828b001a288c09280af01d11cb62648817064e1cb415ac7e7056a5dda511c6e9006640ec82e472d89921ba41cd8327057e1fa40b68b2689931324426839b02520c9c3968a2314971b8498a4a2399421f94143828b26de288c232947f24e5288e3f387e5005e323c0e792788e5b37ecc5b87a28993144c284872d09921f943f38b1726dd1326010872d00621e5c1a981fd0a12007c0948817064e1322396c12914161e5c28785090a26008400f88590c02205c193872d098e124c9b78cb131f201c402486208e5b0c9c00b9299054a07f401984c90fce0d1a264c39b196263e4038835d00925502094c327099214ac28985090a1e1454b78872d07360afc0b6800d0dd615a45928451002e12747f282a5006604a49108a0b90ae2f62094c85902524aac213472d899214ac28985152de23284396819902da1bb40ac879f0ed21cc24eec3272c7a2f623d3d3a327311cb600684c90ad22602295c3271db62de429544c9864e0a24145800d09921cb4505846b0a261e9c14d82b513b9282e39684c919421e7a396c4c905160a243f2800d0fce0c9c5e08a0b19421cb43d1822914451cb63f387e50a121454592872c94471e8c13381db03a6005c0ce8493164a1cbc647800f0fa1282e193846b0a2637ec3d1822913b91cb614582890fce1f940068c6108a221647f292208993132415a82890fce01b403586e9064e00344ee872d0046099c0ed801709262c943b3872e93bb144c2318023002e328a396c6e9120a1f9c284915908a22c94396801703ad132637489dd120a132498b89c693bb1f9c2b585692aee05b400649c7864e4c14a7087a889930c9c98286e90f222bdc77d87971bda32c416397ef03621f9c145800d22721664231843f09921ccc3df81c3232604944d1c0e90212108a3a6d4c9192119be337874d2391264e057862093234d241eb84288b4f1adc53c85a71676602a4b3c98309d21a0c2b6861b01b61efc3748e7112ce2bdcc51498d8ff24d84770498b90a645724c3d0d9006525ce5d08eb092d755049ff862092b7287413d8a0492b317dc7e74957828e06a24a8cdf90efd253e5518813033e2b445b8810d05d6127c4ea494998b2462c413819f15a21b8486089850fce0a4414789d5129210fc2239403129e205ca788860929f186c1a386ad19812536997910e92931f944ea870d087e11ac568807c848320b4120883091d717343504655a21a2fc432a839510451ae66088471172245d426886b909aa166c3f18db691671b8c3c8881f0e1a1444825487fa23e37ac42a894306c222cc6e6894911d621fc4718afd00c61a4c4a68a19145e28046848ccb202d25362bb845b0bbe160485e943e9293388491289fe9287208c32a8e469257144c2c8492380620fea48fc31f0581246648f8009000e246442481370ace244459f91a72de2396c7ad491f889a247c63289190722248c5f8879b00da06c486f87f10e16166a491c923123e319414383911256250c4a480230f4601b40fc91349293144cad049439232215c484828707221fc42fd82bf0362005c0a492130f2e07f412581d892572464491891f18ca212442a8287072246241ae8109125606c43cb85090a26159c30d91672b423ab434885fb2c9a14ec74d800d1d3a6372495c28706ba1fc42b389278b2216542898ab29247247c63282870f3a43fc2b387e9264e258248fc9191092244248cc3911046003c488c645026d242e2f784991afe23fe770850a91df0a1c1c8882110462e4c5f8879d01b6539c0ba968891d30e8441048e18f0e0df471648d78c620c0e3c28db883170c0c0c59240919f089413548b39166443231ac94b0a02222c31a821523a9046e08d920a91672c8468e466d80fe36148f5866c830f09cc0c3473b8cc21cea456c3bd05e609cc1f548a98c9e1652453c7ab0e6922962fb864f1f9d227e5d3929c913300740f893008ac3158436d8912910b165c2888dca90f311fc76c47298d2629dc2e7872888f7126423d914108863a743998aeb04a63ff2434c2ff1f11219653486291561213e1429314909716d4087891a908f0a14194901f179606943b74593850a0a2466d8fe50b25)) (q (ReplayFast.packedGroup 6 0xa5467f8645056620942b390ad2a8214243d182290fe208940ed8cb8856700d4ad085fb002e19142b38295215a550467f87f110ae2064113871507865bc4b8582b309be1fa4006815303ae32e21e1c6450ace55047bb8cb31bca453cbe2422781c6089c15e83a4806b227414a8cff10aa215c322800f2bda4fcc6af8dcb01521fc42fd9121002e00d42398c45081a206482680d913ea0e94853822704463fac3f281db230e0f0a206c00f0c8a4fcc622846b002e02a4af68567104a468c5f8870b0fd202cc163800d13ea2d4c0a881d707872aac71895251ead00d614a95ed1abe17ec32293f30ace3fbc1a3861b103a19142b382952bda357c2fd8fef0c3633fc42a8dcb068e0abc29d853f10ae003c1fc85190cba4fcc89087f1015222742bb8b3f039e3a743f291a319ae0ba4412803506c20f0c5528a7f144a29c43938a0c8787003c34485c1167e32d45168cbb081a28541e182fd00fe33e447e4cb5b1e626e447d8a271c06283a44ec295113a33fa622c6450ace11ac23986e11e2e429c3f481510a3702cc00642958c8a146c51e86a710aa24643228567001e32d45468cbd0bde17ec14a8cb3215a4fcc7f780bb0c363ab4157964d0a763114ab44cb5923227d435388550ace003c59f8cbd0bde0a5465a4cbd8c8a159cbc84cb5955617bc539941b30f600343728d97141e01fc2e142958c8a001c14a4cb380de4524c184c45ac323a740064b3f801e2a7c4018aaa922328ec4018a42908727cc40189fa852b159c00780bd052a2cfc8a78ead0d224b0448b46a7801e24442268823268a1a9c850426d90863114136945699574d0ca7e8dec986f09440d74c17865a16ae56d8e8b0b561fe25fbcd8b04c52f4e3f387e32181270e4e1830d061227224e1c9e50626270a5a5c25702b20884137495592aa3e8c5a58bd30bde1594638814b03e6357a5e9c6e30f221c347d18f4d295624647f34b4b8dc61e443868fa308d611045fb4b318dce4f5a1d9ca0713da09cc58e8c1717a60eca58ec2fd05ee27924aac08900fa0f7e04486e107be2d2c4aa800d15ae4f624aac3df12aa0224370856f093e3a746368d971d862c74471495590922cc2471ccab0fa200bc4aa43df8dc21c8c04483df1e263b0c5688e8b15b631b400b8f4d11fe32ac2df8dc92a5a00321efccb309421b843988499002e2b3c19287ab0112127c5b9817b217a4a141ef8a1f182e281c4718ba5001e2bbc54343df811242f424c86e1093e2dcc0ad817b196612843988017159e0bc419283df250a30dc6a789f4986f289c1ef87ab001e239448688e3174a1a24bfa8aef0b410f7e51889e914360d8c1ef8c371b7d32ce24c80890dc2127c5b993d915b6003425081c50ff216b458e87e900a24a0a655cee52c9932a6142828b1fca2052653c5e5143d328e1e38b8e993b55145344c9b8d12287453589eb146628147908c7c881b28b42068a4281f303e4310861d0a6e13b43758dc889ef4a144ff84f713f916862d08a1481ab035450b4c99864627845048a07141a3264501410788fe041a043c0870019326636780ce992f0cac1604c6d8bea12647b0853f109531aeaf882e7034a07f2634c46b0e252cbe28a9165165d318e18889c2902b20543974c5f8e1e1c543728ccd1049314e1d1801d0f2211547af94e718070a246014a7b8f56361a4a1ca7b141219b453685f509322eb400a850a84bb458c4a1916504b931464f58661001e27ea625cfff090653c430f48ff8dc20cac0bd8bfd03b6089447f4c478ff21fd42f9886091ff05ec835450b91fe142c2db85bd005e4c2a61fc5f51aa6126462185330a15077e24f81de987b002c3739132987728f48d48ed298731b9c0bf4c358dc2119424982cd099a64b43008533188130ce033800c8d031e740af467f8cfe1a02613d8f90581308642188413036303629f82ae98070a1c145949125c109a6213842d048e09a25fbc6e3089a305258ec44d1e991a06340803282ab30e4bad815516392f3e00586ed1e2d2f065ee8f36977f26143998f1728fe46d25ded11d055244a4156827906ea418a2d3c5a713f52ed60038d1f22ae14f43e84bab95b634fa5d4c855103d2e8e19287f50ff22e662fe8860924700bc4914b93850e0d725c7c27b20923b9a5b8c7e30efb1de429c877c96df1efc73a4b5f86ee47523d7ca3505920ef441789bb11e6159c22687ae96b70c846024b5987ca434a5a8c4a1039e4d7a4c3c6830d0e16b47428986969f0c7c8a68d41123251dc3af91ee87f300bc01883f895e32bc49b24b4b852a47b25a3c35d06ae04241fd4b3b9466279482f89fe9663311c5ac8c4710863b3c7714b2f86b25b2c06d8022962f17e455b85951f7a168a583c38b06ad2bee13998bc95f3470c9814af5a826587a0d5c285063e461c016810d0356407a574d17b050a523c56f9187008655448dc932308d61c4256fc6e1198a4c4c387412faeca04ba56ec57317852b660fc975c87931edc1e4882e959f4e340168e84959715ac2b4800d0fc62b1e23893548bab17545394ac58dda068c766873095331bac24f8a538b6e19e4425c5bb109616da264d46314ea174c52944b794be2a64264856b0ad215940068bbd02ea12dc52944c99532170452f93cb14a613245de4abfa0a61c3a55bd2ef27112a6652f85c115324f2c2649462953b1c3c386817d08e6) (ReplayFast.packedGroup 6 0x4b494287e90ab215cc2ba8c99155600340ac8189153e289c54686cf194504b6025863f10ae19245dc8b232cb608940818323006a01f4325800f026e1f9cc97812d02e653246488f7902124a0a096ced11c163b7c89b4103885a1094081913681f31f9c2b9857502860bb2078c6e12d49035654f8a0f283650fc3678ef6817f00d403e856d1ec20ae4078404b806a01f40078137017e00242ba812d01aa215407c814d1b124dbc365829f04c60cac0258d5102a1012e01a807d029a098c5d6832b009604b40078137017e035442a80f900124dbc14f86890aea362400b85ff147a261c30e85bf015201143958c9703b20d8412c8aab144e2a0450781211c063d742034263806a01f405f812d01aa215407c814d00124dbc14f85751b12003c01a81370d9601f465c82b902a3054451e404b806a01f405f812d01aa215407c814d001e00249b7829f0aea362409b8b3f00ee012c02186210c3a0ea4932865d1d7e4c3c2d78bad22de098c34b82f130d63af4c79429f8aea0024003800f026e0c7c0ff876f00961d745d641ff801e2fe45c294b918b5053606a8855025a02fc2ba803500fa003c09b814d0c420d1c30d8051009602cc0ff829f06ca3e6c694944a86cb17fc62c944a853f003c14f840d055e378c8fb898c853f3e6c5c141ff806a003c09b98c8829b04b406a8855001e00d409b80bf001201f40a6984d09da14d4a258735033e63220e0c1c1148505362848c0e81f3035442a812d017e15d401a807d001e04dc3708f4f1b121fa402886210c3a03e47ad992281ab04b405f8009006a01f440f80d50dc26334bc08bf10fea3d3c1a7814d065d035640f8823045602fc2ba8df7025a00d403e800f026e20dcc5887a31a4e0d1c289850f03fe2f5c06a41ff806a003c0968137106e349c65c41519556289c5398a0f287e633a096c0bf0aea00d403e800f026e53d4b2d885717de208c6308df7002a2ee45b085130a1e0d1c09695cd1aa62fda096cbef01aa2fbc65c40d5a33e3cf434840bf806a01f499383c3001e04dc05f94f52cb637ecaf087e90ae6003442b88231772143c706839d17de3184a0e8b9d0fe62b142e081ff02b2062406a9273006611fcad48d8b06c9035601781cf2fc102fe01a807d264e0f0c007813701aa02fc5f895e1214e209438787e91666379205fc03500fa035499383c3001e04dc0a6829f001602fc0e789851f22186c30f818902a20694c40856d01ae036434482c5292e362c4e183b3142e201c4fe40bf806a01f41e180d5053e002c993814d002a007c1ef8553017e38346a9814b16e502fe00780350786035403e829f00160f7c993927308fe053409b95f3280a04b430d88830ab21f9c057803319222b146fe81750d1202fc4e18d8b2a6213dc50f9907142d04b61e1803500fa4c9c06a829f00160f7c09685310cda5014007927308fe04dc59f865d055e3ab41a38105015e59345da855901d24f4c34485c9017e015cc408831198a3d544dd466d806a01f400780d91032187c3878ead028e59349e94531806a01f41e180d5053e4c9c0a6800f319a208c3fa80d9065e187c7568bb487bf01f4ae688551e7a04b214fd327001a2c9c31083470c3603642c981cf1f6e127c14f414d806a01f400783df029a2c9c31083470c3603640e78fb7053f2154157414d80162cc40b7835303323a2c9aa8731097a1f446b381d481ab00d403e93270786003c09b80d5106e21540a68dfb104a036430f86210ada15cc756800d2c9a363ca25414d801e00d409b80d5106e215403e93270786512c01a807d001e04dcaf08e0d0fd2103459383530332388a06ac3c3006a01f40078137053e01c4af080d50a32053214fc01f1bf65c2a06ac3c3006a01f400781372bc203540a6c00d0ae6260206ac3c3001e00d409b95e100e2005403e86ed16aa38349a5802301aa208c41282c1058a144c28787f1028e13445e740d5806a01c403e83c3001e04dcaf08b552696008c01a807d001e04dcaf08b550ab21bb4706800b01aa11e42898ba9280a2d3c3448a63029a2aac206829f005e073c696429f967e49cc3e8847f09761cc436b87f903120bc414f440d801e00b47568d2c81ab00d403e800f026e57845aa85590dda38340058b3f01aa143c40c8bff0fe61fd434482f1056e2b149ac815903120a7c298800f006a04dc3448015167e298c0a6840d155514c679e98bf2b5219cc867440d8b821a4c67e86d6853f28147cc866c81ab00d403e800f026e57845aa85590dda383400a8b3f1752145ca028b4f0d12298c0a68aab053e1fe417882b701aa2b149ac81590312103401785311a5910362068b3f24e6155423f89430d9e1b5c502866d971e2872206ca710cda283214fc5ff097e0a7c93943c3806a01f4007813707862094b2d8295003e137c6f28071001a4dbc206851986562b32206c00f006a01f414a84db09be003437683c31752209409b965b1bca4dbc7068b550c32184c00f8b3f169e0fd458d80331692068c5a58aab0f56635c2d243c3806a01f4007850905290ace09b944a852b0a545ab8cd7069d0a5629c87d1309a00b4993903a806b003c59f85670c8a0a5467f8855006a56848b390ad0bf6550426982b3104a1e041e18bf10f3a01b403488ab0cba3ab4b26877b15565494b0f89b912ea2a7c9598a96878700d4ad085fb002e))) (q (q (ReplayFast.packedGroup 6 0x3c01a85f9167e07240ec8201156204641f79200840309cc67d8a41146a28cc03f8d151a9a480a0ecc9e5077a27ea0e4c173171a09cc4f289f9033727ac39d89ec82e7290c4fd8ab1150e0ddc0cd4137940e1f245024119948627ec3318aec81f3269c5d281bf14f2285454385cf0b3d033e2b380cf0c4652449e040bf80861fe41968035175a003c03a8e6881731fcc3fc832d10c101d63e298950c765e3a038cc6d188101661928d510de6005c028cfc919b208840c2404380a200d4a2e8043001e04dc55489f514c6018c51e8059144d0146028857500fa0cb405c971f00e202fc03a81db1c82005c01986871ec101d619685750012001c021807d001e04dc01a81850042007493b84ed00ea57846a88017054a4a5c019407181720cb40288575000e010c03e800f026e00d459f8071033e0a449d781d30ff244840c292770eb902fe05c832d00a215d4003804300fa00d434184a11ec21fec9d294ad002e076cc06818481730cb40288575000e010c03e800f026e00d459f826517de216c210841701721f9470280711aa203e455580171552283c0198c4f062a1a0c2df94ad031201dc30e862529de26b447992a7144d02e60288575008601f40078137006a2cfc05f80710ff200f408c9273006616c405c81128233003c01a8aab141e2aa4a2e807d026e2cfc2508c8f0e5e52b43d5861f0c4a320c1e38a2681f31a1c06740bf85224302038d40501f201c45488a2b017e284a038c0712e5d033e2ba8009005e2c42028c0351552010c01a945d0f3e01f4028804b001e0464067800b02e64c9c0ec8731167e04dc74e849315560674b2582010392005c4fa823d03b60964b8f8689147a2bb418490ef219108f64fa9285167e056c996822d147a216c2b8422d95da0ddc1848d688393003c09b8035065a07140e483a70d1208b4a78861f01520dec84e93c913e90766007807d00a2046400580cf02e604dc0219285264e00d4a2e8b3f0f56090c761819d1ace124c00b8aab03b20754178832d02b61a242d289bb1372239c4798be9309e5424a368aed0479090e03e804b0ae64c9c00781372c961f440178ae70f7611f44d5861e82e701f4993800f026e34ec626802f005a1f4208cc00b264e3f947ec8ec30e66067c47140cf806a003c028807d264e51740218137167e5014067847f09262aac2ff8aa91c5e3164038d405250a01c407c40cfa80a51743998e9d033e1eac94284c101f231e40388a9114ce28ac78c89f880e3517454686cf2b0601c41b689ed24fe27aa038ca1f13c656d4a1680ce80a301f4993803528ba010c0078137167e00341a981991d161cc43e882491cfe00b40288071093250140488dfd01f204641968ef882334a142098637314a53541dc4071801e01f41a981990e621f441248043026e005c0ec832d30e5014603e800d03324c9c02885f3171630bc00b808f064a0762028c07d264e00340cc87310f560d4c0078137101602443f085fd1bfa090c344882f137626e44798be92a1243b484e8a1c808701f40078bad0656010c993805100e2073c01e92730bfe130c2499299001901c6021807102e6187c9c79205023101c603e800f052a012c00f8071023105ce021807d31f20464025800f00fa010cc7c81190ae6002c0289327175a00d49318b250e5a17fa08cd36f0a320032028c32b00fa2eb469386ad0bfa1ad42f980170eb24a64006861b0097003c26f829480870cac5d68d27001e04dc01a85750516010c35686b510b6519c30e4043801e2aac03e804b000e0a2c028913500862edc02b8bad006a5174195800f026e04646a898d1028502fea0f80be828726b44dd9573283e298c8fc8a808233170401a945d167e2aa408c89ad0259046601a8119155104b6b05880c82332a0449d8a8d14c618a46d4858280a300d4007807d1a4e218414580510aea2eb42e0945d065604dc59f8361057a1074207939901f235445558017155207644078189135a269c47988f9141e289c70192a7015235b207cd45d01f22a945438a2d15261adc50a8ab110ca0fca07cd41b2ae626ec4dc894517d215eca368a91142602fea7688c314ed01460258d27006a0cac007813728460b0c1b0805701c60eac42d89dd002e3544a2e811880970cac03e8bad1a4e003c09b8035004205dc025828b28462de4111886103b617f400b404b82ee0074010800f1bbe01c414a829b2bc21ad44304035806a012c5918143074201440bb832b28460b1c145938e80a3005401a804b164601440a183a101f204b431f807d001e04dc05f81730fd24c9c131947718ce1d7c97698f90bfe1cac17d862284c70144025803500fa2c8c0a183a101f2003c09b812d017e05cc3f486cb02a105ce3f2828926de0a1440a8493197105363f280f1851232a205fc0bf1972014602586490c7e192c591803500fa003c09b86e10f3a1c347f580f1164e00543f48051039e05349398c3f087e3332028cb27001e014421f982d24e50146593834f001a0144311414d9d5a073cb2692730e6210fc4ea81a8828704b4025863f001e00d409b9872825b012c324863f1646189401a800f026e2cfca7a965b10ae2ee41128bef02060c8c1949285025a1b2c5318a8113ea32e40678bd7287d04b6025863f10ae19245dc8b232cb60894081832305e200d4114821f29ea18940078137167e) (ReplayFast.packedGroup 6 0x1b8c3f48ac51c1a159c1168de10126086c093811286f71e54a7880bd20a61e4c3718ab3015e1f1403e81830fd2186406e87bf26c62612039c79529e2414c37180730ace15b403e822d0c3e13a43b3877b0e623c4c06d85fd028e00cc66281271ced08b633b86730c260376019934f17f501ce3ca94f10c421874acf92d10ece1974338803316a6036c03e80730f89036e0d193d280e7414c06e80570f2a53c4acf80bd001e1e4c3c8878100e613542fc85510d92216c55580db13f24a344f240dba2a655cc6e68689039226ec32988f32a1102f605e822d089902f60078aab017a036c82980b50f2a53c41d487910cba0dec55443a987522ca206dcaa701b60ecc4fa43b990ca2a021d9c793001e0d941168a630f022aac1d990a315010ece18582f9147a5ce450743a9ac0e2da45b6437b8f0213ac3b68b1f06be0d741d7969e845b414c05a879504590d963c88aa8845b159c997862109d603d658f8c70817b036c82980b5001e1e543c987910f025b2407a80bd2c0e2b641d783612692039c30e861f0ada13a4a8a836520a602d405e960715b2039c30f84e92a2a1d9c00787910f2a5b2407a87932692217c06f836115ba036c3c086e32da21b0c2a884bf0b8213149aa872f0e225344a1c815b045a1ff45578def13f508b64d489f7147e2844139822c86cb088455a8365155e522c54387ef10ca35e21b2c7fd2c8656bc09b8abd135102f682980b515ba2c7c3ca879115f202f4006916501ca15d422e40dba0a602d43c9917d15b224d205ecaf9164e13a431180db017a008c861800c85db156c2e386a4843f171c2ad8c932151086e01987bf195d019e2f88c9e80ab087c4fa839b0436420c10f89f5043609c41cd82bf19620154033882484531974b0f4067954e019c5468abb0e8e0ad44ec4067954e05d40bd8bf113b2019c3a0874b002a003454b8c3514a1015610f89f5073609c410d8cb100da0afc4388809154e159c412822917e262c402a837b07a6550210dc63f0c8a298c138821f13ea32c43128057154e2a041b28937174a01bc10f89f504e232c41cd82bf0436289c13d8a0f05da5ad41bdcaa7151a2aec3a38e0513b10bb6513827b141e09c465880e507360afc3ec83af07ba0bb41ed8831289200cc539865d130615b459198d3305a607c74d875702fa622c2df421b8c4a015c55387df06f62164540821b07a6283c3228a630bb20c1467043658fbe17642bf421b84e22c1c10d8b22843f09c413a8273144e283c1c583d3125e2c1c1b28859043e2c8c10c8e0b0845087e1388275144e09cc5078365109a2aac42c8a8107a62c1c1c58aa7104a087c3cb9738843f087c3c081dd04e6283c13887d918d654948bb8fe112ed0d961e9838b248e0d94410437bb1a631821b2c515084e1094070822500450d4e349834f801e506a18ac3cd1c7620ca176c3af07a6312415ec805144d0ae63f282eb02a6461a0d3c5cd034d0a7e0078aab1f8e015c4568aa910aa2fca14ac00f25c90a461358393164237b440f426b90461964723426392aa00d204dccdd115a189404d42618016127c41a4249992226140e7824884b34ecc1ee87330b260926172939284870e64211423d82223242100c4990572347c56d807083872aac349941b14e601fc6c285c28337159c99785910b2a4fcc2368ab2823f047c35141858086066c1958075006a003c0cd8325141e0cac4fa832d00865174265822114e601fc0c28a3c8337010c02587f90bf663720c2d02f00df003c555404b808600d40078b3f017e17bc2fd85f9002e01bc693832b253251743cf8861054a03e40c281db00960d841c28aab1552203c4d38ba5283655ca025c04b0516369a025c16702ee4cbc2b3800f001a012c0cd90ab087e186cb26872e83374cbc2b3806d0b1a008c57385550d7906162b3800f04ce107499781670e9a070c15f8d57058e4dbc025896a82cf1f946d3932681f3336420b939880df010c05f85fb002e17bc037832d01f2067c02180bf0bde17ec00b806f065a03e40c480351552003c55589f502ce05ce17b8a0e82cf17e454085ef0bf22cfc507800f02ce480c03f8a7282cf23c44798be9137638e454f941b0233223441640f9979e0c52037c043017e17ec00b85f90bde00d459f80f9179e01440078bcf002e51740b381d51c4a4cb40c28021003a01bc3f28173023101be00782210e623c5c39987ab001210fc03790ab0c4a2aaca2e960f190505ce0078ead006208843f286eb234a1a2c2518f9302e61cd431286ba82cf059c13580310492274c6b341679212003c13082230e9a1f9408ccb4710790146192805081f302fc0218189033e17e42fd85ef0b8200d40078b3f039203e40b38221023227940cd89fa8233003c01a85ef0bf2088459f85c10bf6072407c81670232290c51d8a351466198403f859f2406223447989bb1be904662fc85ef006a003c59f820111e223cc5f4811884431ca4542411993760ddc08c880f18fa0ef4b42878328110806139920320ea0fba0b3c1c91426285433d8a0d140e27845048a01140a27fc09b86cf0f661ec40908aed06ee26b44d889b32c86239c4a2895f11020f049948fc30a3a1a8420590b5113618bc445886f02ce081413b889483932c744f0830913fd03e601a800f0bf217bc59f81c9142619ec4f089ff026e03e457641c98bde)) (q (ReplayFast.packedGroup 6 0xebc2134183a3923e0451840db809a011c05e8795154e036c60586e31c1a0f0c9b7828b2c51037606e87ee81b7060c2b680db009a1b8cb6f8ea9001a2d94145c4652d55060e06d8365009a003c3c88047017a03a43ca87810dc62a9c1e1818302ea45ec38882f108a61fbc4cb8995175e2fa45d29411101a514cada83c70ea9060e371804d2dbe011c05e800f0f2a00342758183232e3abc7568ec481b70d94007804d008e02f482987950f261e040928c0b01b62abc5148a831422503c75889b917d247e4532837b2d5a01b438595df0751036e00780db155509fe023800f150e013405e879520a61e4431288650ace0decb56806d26de1c2c5be859481b7013402380bd0f2a1e0437180db143e09fc8518a1b0ace0deca7b427f860a27f206dc54d01b5060e2b9950281b7283c3c0800f0f22011c05e80e90fde265c5f4880d0c4a265457e804d0f2a414c371827b078e25cc167865d0312470cb0585672d5a036c2388f16824b15b406dc6e300d213aca81849f2c9e02ceb2c8bfa80d31b8c7068ea927c1013609286e301b601342b38795017a0dec070932f008e003c82984d50fd20fbc0c18297016601a4b64859527f20f7434841258f2a0134997856701b604940c18d3e824b1e5405e804d06f64cbc2b380db008e414c371827f001a02cc03496c90b321654238860326fe45a448d40e19e9e3f7c006404d81b6003c3c88047017a03a43c08125009a2ab45148a8313ee29941b6827520ae18a40319115217228fc53a830d05ee276c50880b985ae204a026c00f0f2202f402694a30dc61e043c8800f017a011c06d83f3009a02e4074828b2b6a286c4f1880d0bb6018c4d6893b1e8e160c2ac80e08517003c023804d1b1503863798f388173528c07080b91b1627f2070ca2d14d2277c4fd830d00c6489a05ccd8b29b656d44f191f90bb6018c4d6893b11ce160c7d48afa809b1e043c880bd008e003c06d86e30f2a0fbc0749053095e00cc05780b9051617fc9ec856d1c1a1a1c13895030c4618745b9800d13aa1d9c31280e102b60134398811303120ebc1d38a6713f2284cc6182f717a90e9e40689ad11ce0e9c40689ad11e60b3c17b89f4874f27f44f08a0306da3dfa145c791001e011c06d80b90dc61e5405e83ef0f020fcc257803319e20fd42fa8407074e062414543a781d22ac4a0f953b10623534a84428b851628b44328a6913f6445453c428b81d20e9c31495e50cc20a2a1d3d405101a26b447983a718a2198409b8a1d078e0bdc33a43a7901a26c44af89ad05164a7c1d34407801e1e4406d86e30f2a02f41f780470f0212bc0198cf107ea501482980af01d24f4c39987ab0ece12ec9aa8b27068e188c312865d0b4e20b44dd89b912762fa440697de87eb067cbf48ba287e7287c4f68a852e7a296c90f836d00c626b491388e705e20c3417b8f7f0ff22744503815b129e2b447e484c30bfd0fbe27487bf12a226121eed053015e264c30e876726fe3c4a13fc4e9149d086e482821a824b27d400780470f221fac42e80db017a414c37183dd150a28ac53394a304ea176413f8ad1189a241429e8033314a0b5c0928321201a425213fca2b156203a4a9d8a1305f21fbc4ca8ba515fa20bc77387ab04fd0f763c88781017a003c07480472e5a26b46118e951501036e3c88047017a1e041ee80da87bf3a5453e43dd95522a0451389f5243e3f844d640db801e1e4402380bd0f2a1e043718aa915562a9c51389f50712487c01f856706f6269c2868ba5283655cc5a9899a8183329c50c4047808e036c1ee80c087870dec2b386e3168a0f0a1eed00116c90f0e754800c8183011c37180c1154e0da406ec2f106322764427854c81830374023800f01b61e4405e80e920a603043c08aa91556298c5538a97144e0f0c4078db906de18c444581f5132a2e941e48a7305da3c246f9889681bb1e54a7890530ada573433880dd0c3a13ac28d43c3935a0ece61181f5952a1fba093d17b18660b02074cc571d4e28aa06ec0db0f2a53c42b6959f01ba15b4338861d00163ffc2dc85bf0be2129206ec6e3051e383206dc0e903ea13a43b380dd01b600ca06ec1f50ece0374074800b0f2a53c482986e3024e19dc9e9814716e6331439784b909761b020fac0e90f2a02f437181f507661dfc6fc93d287671efcc09803283eb07d45fd40dd81d21e54a7890530dc6159cacf83b3132603721d9c79529e2159cacf9053200203a400592d10eda1d9c01981a307661644b568f9326fe1cd21d9c6e30e16060c0ac40e98f2a53c405e90530dc603a42b390012b3e0dec00680b300d218847b792d1219d0dee2b384eb08d62532074c79529e203a400691c32c961b8c275837a81d31e54a7885752b3e414c05980470c421d9c05e86e301d10ea69458a3e81d302cca7885750c3a19dc338865d01d10a2e50d89e914d2327414543a793d629e45028a1d078e0a2e1b6964281d300cc00785751e9e1fa448d81cb051611fca5394db29423bac039c55b0b8e321485440478f2a53c405e90530f221b8c0398007001215d4059861d2b3e2c5c338867700fa362486787e91e7a011c42d86b3074e03a2039c79529e21b8c039800d0ae6470c275964b162e01f41bdcb4917f501ce05e800f20a61e4c1bd8073051205d48bc8329063e0fd41d4807d00da1f121d4c1750512) (ReplayFast.packedGroup 6 0x1ba42b687311fb21cbc0d285ad30b25cca30ad36f1c19171637480f11c190166351805887830c945e986f30fea067c43082a501f2014437086630e990cf619e975b0c3a188429b8032867b02ec5a1429f86fa3fd481641c38fce16420b2ca3d06ee11341e088e7038617e40b2829f127e27620e1c3c111e611340078aab0ace28f41bb829910120a54540833d1b2e283c2ab960f03862dd47a28c7c867b2a04404800f10c22aac2268295147a1f9430a833d00ae17144568a0e8c2b2a04090844d0ace003c14c8809052a3ddc30a862519ba26c44af8837103a165a41bca810b8217bca0d86a0903b16243f9461585323ddc2268567001e372c2ca8599038617ec2228a0f16261fd43738cce867b1f9422685670c2a26d48a786211b96166419e950b128118561bb8625265e337481989b3075e3c7a2e2c377053220247bb8615075e0f9c1f28e7b006624348a78be9216d0596226856706120a642fc98950c761f1414f80571eee283c15693f31b2e05943718a8c878311340078aab0ace28f418482991012243c4d689bb04220ebc1e0960f1b2e0a342e287c50f9f3ddc30a45c5851a28f41bb8809052a2044576850115562a04090862f0b8a488c54b86e1165a3aca04bc00f144e09d414c8809052a28f41788aab076e25f4bd4821107d60c9453188f3141e155cae3809714e60fc467642c385861f3c16347c38cc21f0a2a9c4710bf6154a405cc730899201e03f847f23324a9a3fdcb1f1a7d1fae142891e8f9f1f943e7936e8fc31f84354cded07421aa23f0c57b0fc22fc403683a30b321c2c23585868fc31fac3f0870d0b931b9c2e447eb8af616643f0c4732e151aa632c8ded17e205f435482c50fca31a49b746a99bda05f432c8bf10b1e1c4cae185c88ca305e40ea464d8aca17cc3e48d6b0fc21aa4326865116ee4d7c21a900b0b2d1f863e485f322ce3dbc3f0843f08ee007c9179551185d1f863e48f6f22ce15942f992950b761f8433c867d003e4bdc8d287f9109625b23f0d1fd245e0ea23e8d2f730ea11dc2cb47c98be62eb465c47bb8fd2263c21880492706460a04ecbbf0f7600c401681a3219e5a6c04e47bb9e562efa3d7c8271b151e26375808a8f0726b44dd8e3911191dee4eb8a8a8ebf3ddc2cb475d878238da3acc67d12fd1cde28891a48e5b0f04bd3441b8bde319c20d472b9626534a33fc67f107d1ca605d8af28a6b14ec29a861a8e4f348404582e50dd61cda38fc19f0e6917362e68e5c87db353464a427d84fa0fb236bc5bb0d931f8c56a8ada8d8719ac8f046bd850a5bca2cfc5eb0b3d1aee8e282e681e703cc09146b185f209cc85946af9aba1fca02cc84500b11a8e192894e8d23011c07081450e1d0ed686083b5051e0a1400b80508a1717d45eb849910b6142c61680148d172b2c96a40e18dd2038233dc5f917c919b618f8285034a19b233ac2850de61fa4375800c8cdb0b9c5c28091821a0242331c0e1238613ac0e78347055d01c62b68070876b02dc1da4653893218de2b68a8889f3022c27c455389a213342978471325a154c62a8715004230e2309ce19137625144b785a9190e30aa2edc84f307e45ec2e4c6e5001917161848e89277247d41df8b0e87d313e42cb426b84d60fa48b145c39b0a31fc2e786610e3d16c64ea8c708b5f1914a19978a807731dc5d2803a8b4f067c05b82ee8b3f12842db4587a6de0b1223dc5f5175a00545eb8d530932319c266850b08f61ac42b292948af7161c0ba806a80c318cc0308ce08aeb06940434573a152265c5f48631043e13fc6dc4571a3be235c4458d230ad742d441745518f6e15422aac3c11be515461df882e8a63199c07986a085af0b5c8e94521801e51c228cc45b200513de37586ed2aa113168298a9c898717b496a44c18a261e9225fc06b0fd10dae796836a87e30b241f844b9904e326a23ec2750a4106fe41381be88bb2024bdc442d8016288a210c82715e9105e330923088272754582440d80d62c5a205d36f311504960358124880f002c59843f58fce25aa1e4c80507910fce1848b5e87df15b43ac43dd81261aba1e1c5db1f050ea656d9552874f2c9ca5b40db8512036a1c4c56f15310dee2b98ae686cb159c8a6430d851a2d6214bc5c5006902de9df89d4811f4b5c01a406b8ad2023a006c06b001902c6058800c812702dc006408b81160032029c05300190126024800c811f15ac0064045808a0032004c0090125001e003808e8123001c048428b908a305c191894f00b109fe8298b7083c7572c51341d98f122ac20c1c1d913c105665548aab13ea283c9888a3d291a298a027c04f012504963288b1681bb3a5c4e4830113fd036e0ba8158809b2d1463740478f2a003c05e8047009a036c06e83c30711037606d804d008e02f43ca86e3024a0f0cb6f80dd06521fe48bd800d19e217fa06ec795017a013406d83c30dc65b7c092800f0f22011c07490530f261e044308d270fea1fcc5ff8c1d04420bc42ff86890f3233c4006828902ea3aa4a738cc509763c4c3d587671906078cb2287af2bc9036e3c88aa9008e013437180db2dc2302c0078791017a03a43ca8781154e03744cb8be9101a09fc1e181832b6909fe82980bd008e013437180db2dc22a9c3c0800f0f2203a41428c0b01ba265c5f4880f06c220344ca8ba510ba0c6c13f976528a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e8c4ea95f105ce0ba42ba8032856300c401682af1cc50a062ff8c5884b31b845fe41ff801a0b020b2c7e50dda1bac0068696825f003c430411d8aca17bc6e587370b2d041e0378097807a012601a8aa8807b025c531803d13ea2a7c0248a0f089a0bdc13980631012289c58594830a720f1c4738752809300f4a9287ab071a025c226403d812e2a7ca9287ab007a012437087310312041c51e844d141e0bf4413960f144e183413d866f06ce23cc3a941078f56549402486e10e62062401e8a0f012e2cfcc93832915021fe48bd810726de4c544ec81a9060200b46b38251025e108c1b08385295e289c4d6827b078e23cc1674049807a012404b8a8d089a035654f86cf104e289c0a8992701a901260c2952508f632e201ec0972a4a209c6338049023a05942fa884508f200f20b2c0970092047463385c117fe0c7c1428a632a4a1eac539866d02ca1cbc39a87e3033e51dc3b7805717f20ebc595844d1502216c35a81fe82cb549404b8a7300922024a2e811d18ce0c7c5ff8a6308fe4a44540885b0bfa005c2518031094e32e208ed5250f561bac74e8493189a32e2024c31f012e2024a9287ab1e261b845518ae902fa012408e843f0e1a42c48c187eb089a0eaa08ec82710120c7c0248c4718ce2ffc43085fd0d6a1ab4a9287ab1e2645ec24184a302ca04745fc4165812e209c22683f8823b56dc30f4049aa4a1eac370843b063e45ec63385c1050a2ffc04b8a63324e2a0408380492a46103c5e5808b010e32bc2ff404980ae55440248bcb075e09645958a72820f54943d58f130b5a360a04bc809104e54943d58097147a19ec540816514e6506c2e7810706522f646088017023a25141588a0f050a03e4336828100d6102c78986e115d22a740be847f0e163c8c2d4859900ee003424e86bc8817041ca928165012e28f433d8329023a25141588a0f1822005c5ec80f919710ac64138a8114e6173ca0d95250f563b6423f872f1d3a3c4c3f286ed030a00344c7411daa4a025c51e81070652209c33d8165283626ec08e9573070a0a1c150c167101504764139525012e28f433d816528362cfc4dd8831075e2a0453985cf020e0ca46088a5112ba14744d6801717b22a7c3d887b305922f2c07c866d00d60474546840b2e124b240758906823b3504a924107904e549404b8a3d0cf62a040b28a7328362a7c59f89f5020e283c15089ad1376223484b8a27051a159c69f811c85432cfca928a9f104e025c51e867b15020594539941b13ea041c50782b11822173c3d58945054211fc2d48077180a0e36a4c8aa303090a86a9287ab0e6a3c4c15041078b9e1eac3c182f7020d0ac62e787ab05e20c8c5078783020f01fc47989452406041c2d44165904e549404b8a3d0cf62a044048a9f0f621ecc59f8be10bde159426582f106460ca44ec8a0f0a1627d43c1827314a2239c47985e500be01ec446889713622fa44af8bcd10561474445837d1e61025e413880907fe54940b287f310c21fe404b89f50f8a0ac41c6851f84b6202a1c6c82710120ffc0b287f310c21f14af6989482cb209c04b89f507fe20242f785f914e62a04430873b17fe283a04bc3ff1012209c1c685f910c2059404b87f4871b0ffc3fc8165012d096e37586ed001907ee2fc8c30823b045c0c289d9006a2aa42b38a8d1b2e04740b289f528ee19d4808411d851a0f4c191874f02a608cc37585b2822f159c7ef8117051a1a448cb8645265e190c5898aa903e25ce41ae8165071a27d208bc00f1556159c51381fb0c4a18ec322932f0c862a0410186a301c2275454b872714e6506c2e78c3b022e486cc3c41179552289c55589f52cbe2c2c12d8fe926ba359428f8117023a29443db85448e4f159c0fd86250c76191499786a301c23f7c2f7808b08262ddc29d86872d0e12949ae965e8d472aa40078aab0ace3a942759729050a1eac5858d650cba506c97c8b7683f7159c7ef81fb1d4a1bbc8e184eb2bc23b1c1a383f527f21f1415741fb8ace27543f481fb0ed6356caa085fb21564c6423b41fb8d46159c070800f15561c9c0fd935d30f25262393c9d50ace3f7c0078aab22ce1664aa0800d2aa213a4a4c8f93055e0c9495141fb8ace03847ef800f1fde11dca9984f900423abc75681fa8d230a348cb86908d4762543e285f90ace3f7c0078aab1ab613ac7f7800d26ba5262348c5671b2e3f7c57c8b13061a18848a78033297236822b7c5f30ade4a542dd867d30e916b63d59525093e3c4a29cc36d244910f6007881d0b8201f459f86a30e4e00f421e89ad136624ec44085ac807b17bc2f98005101217d465c86e1007a0014370844d1e1a120ca0190b11e4614e430f8f3724ea37f4a2691e28a730c7c29c8c468b5b1134513880908a62aac4ec8a6329323fe42c18a3d00ae14e49f587ea887b17bc2268a270be6001440485f5102220341b08781087a5744a75945d0a721fac37091850e1910f62f7844d0ada17cc00286e90be617bc00285ad01c249dc348843c906f15b422686908e4f17cc5404539864614e4017808d0d7914e61428323000a04bc29c93a32be200ca29cc285064611342b680310d0612842df91b9270220dc39385390c3e63e493a83990fd520de191844d108e090c24194a8903b17bc2f986639012582a2d6c56d0bde17cc00285ad0f82593c8e180e08b5b) (ReplayFast.packedGroup 6 0x1abe24c86c915d5142e357850a908f1b946cc48418bda1b7a41fc4710b92165a41ccd43156d1f4e0bd8b7f0e2914ce7e981791bd9147603e85f910aa1472263c6e10932310439984c7198a051c2998adb109513de142819f27320c745db91c509ee0b022e8c5d1148e177452c47d198a227b2056c1f903e2024c05684e100451eee016802f08f22d1a3dbc44d0b491e66388843f16e51e0e3188ef08edf17b42388acb1a851dae0008bcc8b0f1aa42cc847308d641342c347378b921662390c17b057e1f94af346fd8162008a35ac0b7217d1a8e18e85da8cff200c418465382f6184a0e1c9d508c6070a309c285073650ba2b7c4630b21128e24f856e881b3e8c39096ee87c319dc30e415f8dc6057a1c6c285231d0d1619388a085bb1b8c0238c5485574cbc251423d80464bbc61442078bc20b72092c70d0e1e11cc0b78179024a008a0f5c16f02f210320f3c4eb163d02ae2f886528003003c55581eb004a23ec4728be910020db413a8aa70002487c4088311212a017c79d82150a0221d4447887d03ce22dc4638e951a0205a44ca8139174a0d1484b80aa83cf2fa490f880106da204428081eb042a23ec47282750622017c43a889310fa1e3445b88d91d2a05840f3899501562e9484b41eb86da23946df802506222a9a0b9c84107c219fa012c00f004a2aaa0aec1cf0479009610380250cf60572063c2f724ae3ac2012c20711f623945f4880106da487c4088501018e1bd48108d0128da2a04317889310ea045c46c88b7141e380c1e382f72dae2e0479d8024818f031c51e8a8102e62fa4400836d1012209c4088625243e1e0410388e504ea0ce4546803f0996159c155859908e611ac1c686e303d61c3c7578ead25590e361038be910020db4408862506720e342b3827511ca487c3c082ab0b3223ec5078e0301524fca1c6c207104e202421d836d06722fa440088110c4a487c3c088e504ea0a641918a97293229442b385e509960aaca0d8a730b32506423589d50b62184c54f417397d220041b68809104e2044312921f0f02081c14c8a8102e651b42b390fd01c228241e3803f099631d41f68a6c82e70db4404882706722fa440088110c4a487c3c0820711ca0a64370843b0e1e056c00b8dbf05e22f84a4c83c102e5081e1038be91012582c6b7420794c60574472838d06da09d41788bf482bb28f4063c27511ca0db40638e2114c5009610380250155031e5f48e8920e6140447d83b7288e031c13a8f2906da200447296d70d46224c464888b00ae18946e58309170204e4000815d222629ca351c309054d0aae02b82ab02b61c3c38a86e32bd90ed637483b482bb1bf40ae45b390b23c0a2d0d32f2d1e40cc7ff8b768aeb118c8fe85968a8b2c4c1ae450f964e0e9c7ad862089770a1418d8365165907ae37181eb0e1d0b5e05b82d689470d1c157861a86971c34a0187a485f71b8c023870e83e701b45f841c5af26207a073cb2701ce038c4c984eb29a5070631d80bb0cee26d20bfc6e30e1e05142b38fd502fe159c00787e9029607cc6af8e6882ff17bc0bf8cff0dc631543878c1509d205142518a2709c6159c00781c103d61e644be89f502fa05d40e241eb82de05e40e2c0230a365b220e0c6e30e1e30542748145001e3ab489c87790fa61fd439994f7038a0cba0bfc6e318aa005c513870f182a138c27481450ace15dc00788610fe21914b77982b0fd2429c412865d1d5a09c44ea814b069600743bc817f0f562b3c0c482fb03d6070454342fb83921a24419880513822e3444085a0825b2c9c58986212efa0cf206aca3d150229cc2e18a0e812f025c0a18aab00fa1ad423d8a8d147a2aa4b078a0f089a289c0a880d50e7609ec36588f111e63cfc4dd8a7a812f401403e83291aa2025c0a1812d1376251417d87bf1e2a4e8c42342fb8cea1ba41948731240e1a32096c6750dd20ca450580e91aa204b43d58731240e1eea096c12d097503a622680e8825b1ba4555844d144e15d45778136812f2aac04b814314160ca403e867517b200542268a270a1e1974a0f812d13722bbc09b866d108e52243b793a3081e63e45c28497057e47c417d92770c3d143e5558097167e12ec4dc8aa9025b2fa4a2e8b3f025912ee4168aaa859f0ebc42341438a8a1c9c194917b1aa21a8c2d98aab012e01f422686e1200a1fe451382cf106a11fc25d8d3d1552143c0a19291139a55148f48a028287281c4e8827b078e050c180985c8a1f2814ac283c728b50b3e33a832915be05f439b8f0d059e143c3d245458a8a1c9a2d9c7270b6615162268545144d16ce371832922f6011c387870d02fa11bc2328c0316f216cc0114737865245ec237846516f2008c61987ea8a8b362c2a28f3c8e4f1c9c22694b08e4f00543518aab0d6a1c9c04b807d089a1cdc5138e010e9f26ec479873b947a283c6848a728e6f1b8441c472780fa19d4371804723ca1a3215dc6e3057630cc55f46b597fe2e6463346a38d2e0a5c15946979232403c01a468d964e1fa233ac28522e64dba337c44d008e37a478645b39866548a2d6c5650bde4d7c2dd810f0fa116a63d58e9c8aeb0c7c142866d0f75151642d8d8a829f1ccc0a7881484a30d5c3468b4704a21cc228ecbf300f911e6a8a835688772e44608886106520cb4205c0150aa50e3642d87f4859f0c8c8b7919f0926)) (q (ReplayFast.packedGroup 6 0x1c3423985ae89f31f8c2ca44d5a29e0aba17acbd30de60bd2260c3291aa2215c0bd80172ca2076c7518267194209644e384c0848b101c12244d192ca4a3a122c01703af05ec19581d703b6091447f913f1a1e2f6a04dc6f7013513161439098895300c401682ae87ef1b841fb870e894f3ac47a28ec8833b2d440cc819d1ffa00cc4a38b76851f006c48e4091851e0242227c9d50116461a0d5c00d03564b22224c471099a134429791b708924b5221ac9291115108e23884d508922b2c00a440b8112447c205441b884611ac20d44238aca106c5a984f888231964208441f9e3a1dbc208cbf10a650fae37184c487cf00342ca43d78dd21efc3bf43ad806200b486742f580a24d7400b427184e2279216fc39b21050b0e3708d311ace129a138c9e10b8627aa113ca6b140e01fc2a042218dd62c9210cc1bf00d507f62dc9369086907661968c11002e2fbc0c796512f29074e523874314dd07061128650837f06645e7418f82f62eb41958ca10b1a0b0a0c1c411286105ae0bd8fd28267089c3894115ae7627ea089c10f19b5044631d811109da14b401786bf0d82107c96141118c765202082cb130a1d03ae0838aa681cf1eac5519524819f00c419093a312a502fe5659244817b0a340738032813f05ac13381d2809f05b41a2402781a621f2004c567005a02ec04f800b01d6002414389170222188c22787e8801303ac04f800b017600244048645006a26d49c38026801303ac027809f001602f40e080bb005a159c00780cf01ea002432e8111270e245c3f280bf020a26e45f481130a1e1642089d4130c4a03541104105801e2aaca0981052c1902fe04f800b01d602ec01680090222245c3f2800f019e03d49c3865d1556504c02781c1017a00bc2b385fb044202fc1a386250b12035422889a709522e94082c04b037e06a45e340bf81d6027c01785670c1225040fe4009805a02ec07580cf01ea003c5559413009e070405e809f001600bc2b389b50c461d5c31286471282113c6cb800904423acc06a89a7017e17ec0998113075e516c2d49478817f003ca0980d5134e2e947598aab0ace165c02b80bf026e1f0c46b8c7f0c2e27b205fc00f1556583405f881481eb159cb27875726bd033e075804f017a027c05d802d0ace033cb2789b50c461d5c312844f1b2e00b4b27800f28262f245d880770b8203d42838997132a2fa457e80d513f207640c740f594222ab451f89f72c5a36aa075c09f0ace4b7c27586ef068e4cbc0f89517045641c2067c09f001602ec01680cf051a039e1f38916819f003ca09804f038202f404f800b017600b447a80cf01ce245c08889b50c4a03aca0f80f481d703544d68c2318161fba073c00f038202f402780cf11ea504c04f80bb01d600bc2b3827101ce1974a0f81370f8626d43118625128203544d68c230fde17042a189b70b2e0ef402b83ea81cf033ca0980f51d66039a07ac9f903b2290453b8ab1150a20c45d38e8c81cf033c47a941301ce03d42a189fb28ca290a07ac8f5282606fcb0696270cfe1eac0c180f515821fbc4d4899706ee2fa44468a3481eb1f9470f40e7937626e46118be90fde03542e08ac10c4a15ba067caaf120a2ab416f962d2cee590a027c09f001602f40e080bb005a159c00783d70e52039c48b87e5020a0a344da96c90c461d5c31286450c86134cb2e81dd0432389402781150202033c2df85c10846162c1d682f503a65e0c39787ab099e241407a458b8bf62322211c5c1022a0bc41d6832d07bb17ec65c43ada8260eb406a89ad1362308c4af87ef1506241435043ad955a507c53b8a850fde2664475404f87ae1ca405e80bb020a26d4321965d1c4a5b2410c80e7001e1914a0983870c4a027c005802d122e0a3413887e502262644211807705e2033c02785c10bda1fc400b833303aa06241d68aad173e284a1d6c0d5135a23cc61182d30fde2842082c0e707ae1ca404f800b0176159c082850f03fb16640fe801d23f90416007809f020a0f5c05d8729017a0704322932f0c8e190c1c3965d0432264421183ad0fe221721d6c1050846159c1d6832d0aea32e21d6c00f10b9039e1eb809f0176159c275834725d24cbc0f8965c81ab3acc406409f8176039c4da81c1163e5b2481983d7001e027c1f3810d0ace3f74a69858b0b72035455540e7813e2c7c2b38111021e5a3c0738346813f159c58f802f013e044405d835f07ba055c3f440f5955e2a847f18803199220b205ec567126a02f407a40e781760d6481984e32c0e039c01140bd875a02f458490fd03e24cba1d6c46b0dca002c49a80bb005a245c14394032d9207f6005802d0ace4cbc0fe83470b3241c426f934501c64d241d640f5b0f603d41ee49378ace11ac07a93f2926b02ec08896c90ace24dc49a80bb02225b240868567298a11ac05e8b1f1fd6534a49bc0bb022226d4b6485670b1e24d6017940322761b9404f491f86222f123c2c7870f0a222a482c00f2b5d0bd677589db05ea284219ec567067923f621d814291c70dd473540d185e6084447980d091af29dc45689ea85ab01fc18082d48f8728d43e18a329193061465c48c38652362a45bc38513450246175809105cd086e374821a913b126440a48958cea1fa2449d1832aa1220e1938720909b1d0454b4127a6de049a3c4c49906422b4c5788d1f0f11) (ReplayFast.packedGroup 6 0x257c4ca8ba50a6103c60bc8fd281d318b4181409b8ac62d32038ca3d152e03a40078aab00e201f42fc87fd0532316450781c904e60ef454686cd23b2061c2ac809b14e503a64b0807180fa01c407480470dc60492074c00f00fa17e40388c5906ee2aac3fe8a0f2c1e2dd4b66407180fa003c555897d144e010e2fc863b312a159c49b919d30f62c4a01ec03d04ba1ba403880f10aee010c65c4071807a15dc370807c807b01c40ac992702b203c4038803d0f9203a401e85770ca200f414040e9801e00f4404857701d22aac5468a3d141e583c53982fd089a01fc51381511d9209ec36788f111e62a7c79f89bb0f561eda01ec15901e2003c5558577048a0a2c12e8c3d106a11fc5288a3d141e583c147943f14e611341da8df1144e00f454f894504f60d9c3a9929a851f01c40ac80f10aee30f441a879902fa20242f983b5185e19c4625428b82b215dc18f988f035f0a143464159835e03c465c8159035e15dc328415980e2056442d8bef035e0a060788cb882b320242bb800f02b106be2bb81af089a098600794b0813b1b845f38fbf013906be2bb844d00e25c7c51380f1076a01f4404800f01d22aac08381af137225242d241af804a27d2078c8090aee01c400785fd035e27d40788261144e003c55597a9147909868028070835f2eb404b41ad835a06bc61b82531db901c60078070845b0a3c22f421797a60162078c577089901c62bb807d0aee2a043148aab00e203c41a78217045a202413088610fe60a042ff426180e220242bb8a81155603c410b8629069e08b4130828182861962130c0710aee03c419198ee845b2aac4048325033e1fd4430822d19a202dc140422da256067c1d793a3130a53bc37489a7020e2e94419421780e2202412e82171a4e5d049cc840f09ed085e0788071150220242bb80e90c52025c7938217137626e449d8be910220d843f58057287a15fa10bc0f10aee202412e8071050a0d3c55580e9106220b41d7803d203e1ba40d2868c81e315dc03e80710aee03c4422844d0b8a289c10b8eb3020e01c45408aab0c5215dcaed8a3d059e516a10bc43d042d03c62bb80f10565085e404822d1cd103c603885770ada016403e40718aee01c41458a81076a1134513807d0dc22aac3148809020e03c469e945b078e283a078c57700e20a2c54083b5020e11345139849155618a422980f129d626b44d3893b174a160c57793dc81e32a0455580f1069e19742bb807105160ed4083807d1012120c2268a2701d211a461e8261106a11d466684a109de187cab38033045e295433386650c5226e45f48db910220dc410b8b0e81e315dc038828b15020ed4083807d089a289cc2486e1155620240748629068255cc6b289bb13720d841b6893b17d227d46dc95d108d203c469e832905820fbe2299238876b01f4370866e868318a475c943d23990a8e0838d6101a90a2e1518071155620242bb844d05160d041f783b5020e5ba21dac07d076a17121f7c577051611345138aab069e3ae21dac07d0dd211341f789c70fd24dbc2d490fc868315dc2268a2713ea283c1a08a80851715dc22682a300e22a0440480e90c5226ec4dc894517d20354a77801705163c521a0d0d7135a239c29c42a380e22a042bb8629089a0a8c51389b311020ed41a08a0924de28da1dac44d2eae289a1a0ca810c522aac15189b112be269c47c89ad127615dc2268689144e0ed440480e90bae116c7c685a5212e15f42c187df0abe28f41b383411ec60cfa1dac62913722fa4151c8090aee03a422697f280e315dc55580711012025c22685ae80e30a8c2bb8aab00fa113402586e9144e01c41a78a73141e338c75842a390122aac5408629076a21845eb8d27069e09c41518b3a876b20242bb8427065a17d41a7807d0aee2024b1282a58e4232842378b78852f17d4285428b889a01f419486e90b8a383469384c1054a4dbcb27848a85030a2c140425d8aee01f2116c6e106461fe441b843c81bf2aa434383b50d4e0a5cc78885501be09744f340df8d5627a42ef90bd13d6156c51383ff10aa18fc28e80351a3a2ea46f28af701b2037c360822d0d8a31ec30f422d964e1ba411646c19bee188432e84eb126603844f046ab90aa097612e8034852f2aa414b83b50d4e289c1b1827515521a1c42a8a8d14a20c2401a98f114c6116c43f893d14e61d242f9948513b11a9e55488550d4d0ed655488550d4e2aa4343808f0769028e1688d0301450276b8f867b01390ed642a8a2f052e147401a8cff146e4b6c51889e510fe0ed43a489c88d0f447c554465b90de2352285c50b10c22f5a32cc44d0ca2025ca4c409381260d62328c07d076a010a30bc90b1afe1aac6a940f98e360032028c32d01f201421f6c3ed1d910f06191867b1b764cbc1e04427a00a30b447e44238bf6108a125c24b166d0c3e1878426893b1274789428985124742304c02d12ae1d32234c00509061b84226825912c63284858936f08d2196caf045b3ac321b845e0458b8fca162a2d7c7af144d122e24591c28b5349dc9cd459391a62b8a02ec05d00ca2c0a2c6c07d0ace4fd22c5c6e516265c5a0bfc04702fd0cf6330806e83cf159c3228871016a41040f3833c8a1f4d4c28783c48a8735fc2a0c4990d0e164a299c39b056a2092297c321016e067c9d3450fa1ea16cc9a986e30f22))) (q (q (ReplayFast.packedGroup 6 0x15947ee8203025a054c011813505720c341a6cb1f0ee2543a186c5651fba09340a98023026a0ae427092e88573011475286ef09c2588a0a9c12d049a07c40a982b92065054e0968565049a0c340f88fdd069a054a186c1f106ae0ae65848b1e849b15942f78203025a1d943b490432396543c1ad89c50ebe17bc2b2843f0c1616da101c12d1dba088c101422f8a2a24aa111c1f703e200247bd932f006614dc8a788b106aa465a101c12d1dba054c3f28157a5122c7a0a9cea516260d7a096c12d06a2054c7528b1282a7159c7ee41358bde2212096c11d001e159c0048fdd026a0fec096824d172645f427192e8826b159c091926b09d2190c9978623269207c45b4835d0fca5fea096c5671fba04b45548009001e0ebc08e892307f6433409a89b50c4213aca8786e902a601c603889f482a7159c7ee812d0012003c20c82ae826b003c55585671fba04b455487fd0c4a18ec997972902aa0d8440889a7174a20c420c834e823b0a34226800f0ace0024555811d1d4a1a447ef86450c76190c9978b1315525ce40f88a3d150240cc18687fd06ba0ebc019836122fa260c4fa8f2514e50476226828d006a0ae418f832304061f3c08e9033265e5d4a08ec035051a11342b387e9026a055c15c8323063e080c3e7811d07fa4484177815316261bac65b420385720c7c01a8aa902ae04d41fe8b3f051a11342b387e9001e2aac00483af07ca00cc10180b51eee1f1408e834f09ba111429a8b131a3e32da101c03515522cfc0078aab01ea453c312863b069e12120abc13505720c8c18f803515522cfc146844d0ace1fa40078aab0012010c37386e10dca106c5898157075e0f94a3c803313ea269c8a791171479055e37286e71626245c254858a826b0ae49b08323063e00d4146844d0ace1fa42fd819b003a15d409a86e70dc21b7c58987cf08920f9407a413589ae00d4554800f0572113418f85fb03360074225922f0f8a2cfc14685670fd213e431280d5135e25e40ab81532c3204d4759820307fa1b2c555800906720d7cb4782ef06ae44841b0822330a65724b5c80330f5608bc6b286670cca2b8c46981e50eb61dea26bc0351552003c15c844d063e17ec0cd801d089648bc3e28b3f051a159c3f484f90c4a03544d38ba526c22aac1d7951505c23b842dc945288970ae418f844d0bf6159c0cd801d0aea4d841468009162640cc1f282e10066534c8a7858f24910ae62268c11089a2f84226828d0ace1fa460083fd08961b9c37086e505721fe4aa887f509ae162408244d7851a11342b387e90dce1b945898035001e166432193ad10c1112e01a8aa9069e2cfc146844d0ace1fa40078aab0012112c37686eb1626135c1d783e50066453c26ec625090b121406a44d7851a57c448b444b996e0ff601a800f089a0c941fe83d30ff21fd42fc886087fb0ff4192828d089a159c3f48009241e0ba448b8b130896547c89042938de20a4a266d23b2c3d06c68be81b0842f390c77e835a8403085c1004445801615a425f844523fa1662260c5c908b50bfe6f682fe86eb0c2c83e42a78fb20dd447182a710523d42245c391209a1e5c2904469850a0bac903918688b716642c384730e165c2a200c377061633a43f789a90c5e18b44ca8c230f0e2e941088b0d0eba0efc08c43438de2484208fc5470d3e047c31c4205876e456c20088b5161a08141a144418bce44f4937443d8b921c24b0244358fc61aa42398736884f09e44374119823219945714119932e26545f48ba502310fd6374819f16de4e8c8e9912713aa02349cf93b0867f0f348e74337870a0a1c16282c1064e0602173c31b050a0b9a17fc06b0ade0bfa168c39109ed0a96006833683cf01ac2b781e6847707dc37187a0846363e486f41bd84e641ea056c1f703e202b401984dd09ce1bf20b9c75b02621b6c2798523086a135a091c3d5102d03be077812281ef214c0b9898b302a32b2076c32705490316371868a80730d8c13a890f121a239c47d82a7067e526c11d80f70072031443640c986c609d418589bb1372270447388fb110233ac153833f293610141068403037a032411880ed11bd087e2e386310616087c3f784ff2ae2265a07ec08305a203f406143e78fde26543fe86a50ae62c3a149c2932ecd0eee56b849906f72b6c2df42dd94ce29946748a3082970b742b383bb0ff611c40a58cc509260dec0e38b868777052c2388ca106061b8462a8ac3263602fc63980b71a890ed632e88aa82971b842b3889502950dee2b393e908e21b8462a82cd164a14b4c96414b8dc211c46628f3702961b84639436d80d63502172c2e523890d06370849915b602340458465207611420c3c327030d0c0e3738ac685ff01ac2c8859508da181a0f3c06b07cd05464cf895f02a23e34483412d852219140f38b1f02590b3e9b7804c8567005460885fb08e2109c22484cd065e1594248883f27c50a3e40480df0aa617ec23886a90af61642059c3f50165079e32281e7103243f2145cbdd06f62c7a140cba52ae509762358104816713ac37491c321563b1c21f80b3006508b61428b2c84170c5c1054003800608b2122c9a11102265457e83bb01de10120c3c17b17fa4c5438885130fce4dbca70846508d61104c7c91850c41056617f83bd02b21a5463e41599376270461188810fde1a6c2024151933e) (ReplayFast.packedGroup 6 0xd3c03a4071850a01c42bd8c7080e30c7cc3c80710ff216140488147291d028e007811101ea349c05141119ad603d6008812e81472aa4008834f00b2002451388010b1a01d6555800901ba01d200fcd4d003d01d6c44801e80b301d402c87ab020e1ba47ec861480b3028c34b80a3006a01d423d80170012289c37480f5065616ac02c800f095e1fa45078aab271a4dbc5778189093e10b44dd88f3254e01dc5e440f58b8a01d2066c5b7022616ea03ac07514e5028e03a8a7300220334051812f1a4d0336008812f17fd028e06e8097801e2aa401e8069002200245138aab10c21fcc6b5881d1c9228c203ac075001e028c555801100d20cf42ce8009144e025c06698d71dd103361b280cc812f01d4051859d00225d0404b886132610336116803481472aac0348009144e0bc418f8a0f00fe0fb203ac075001e2aac2b3800900d20cf42ce8a27014608b43a78ee8816713ac2b383470165028e008800f030a00d44308b91197101d600780090b3a00440bf803510c22ffc41e4071850a263c0d5918680d3004454040438012512a008c0df007a0044531401f8012289c5078ec900fe3eba008c0110bf22eb4008801f008617e42b38fc70c7606147bb902b07c2086a00fc0110bf200247e3863b312a07ac17d95ec8023003c5558009144e25f44fa80690012289c0078aab147a0edc00f85f913b22944038801100ea319c50740758ba617e40048a2704f601fc7e38057014501a603a801f14e617e43fc989508e618ec8ce8fc70ace0024338848100d2044203accb9003f007c1788c1080e30c4c4ec401f8bf21fe4024831f22ea007c4ec8a8d00e2185c11940718012289c06f8a3d06ce003c5558a0f0d122004539873b11e223cc5f488fb121e26ec8e497f3131210142aa8501019a0812024c00f15560024a4c404380e2037a00fc5f901be1ae40a58070801301d409680f50086007c0a9834f089a00240a18299023a276485d8a970e7a10ec546401f809228f2004c44d00ea050c14c804901ea007c0ce85fb002e28f41968567001206146dd987b265e097499790ab031e22aa0cec049185a28f203ac1430532007c03a80df033700f45314143809228f40a180df007a649c33d89e88287012451e801f006a007c4fa8e13028605ec0c2414386521fe4554803d02860f74531414382a6050c0219710828717ec0a1415d82922b820a9c0f50086007c42883d9184104962c981e48093012437a801f030a010c119804980de007c024811d141e0ef40a9812513ea0ddc5ba4125823a0494226801f1d662024413804302ba1dcc159415d823a049400f8eb30086152a092c11d141e0ef409281538086007c09acb3f2d99049622689b917d238b41bc8db901a6189400f8b3f15da25d44dd896f1012047450783bd104e0ffc07a8135024a17042fc85fb069e643407a8043023a283c195870703a6273a092c1250ff104d63128827008603d400f8b3f06724aec4f889f313de27ac36a90e3084635dc4f384f3090e222cba58c2a824b03d4021832b151a108cb8840f581ea04940218960824b03d400f818481eb11342f780f50aca11ac2cb8d430dca472c8fe40f58aca61ec2f7856502a655442ca86470aca054caa881350046054c2b295511082005c2f785950b2e04d40928b1f0086007c08e87f90b4203d425f89151ad6629c20a82470e1207541974153824a2c7c2f7856500862ddc2dd94d30a7600342528b9108e2102c347800f087504962f785650086049402295b710820fa2092c56530f5041637083f7177e0eb40d44043820a0494021844d0ace16ca082c01f006a05740a981250086113400f8b3f15520d3c0ce85fb001e159c0cd8aab2c32008400e82a3002a2e6c2ba8625020906760218cb8831f3ddc26a415d803e054c021800f006a0a5c65c4153889a003c00f85670c766254b0c83a7020a19cc375843f24e504962268287024a17e428f8fc6824b11341438125070a0ca41504125923204742268287001e21842b38009101658646b5825b0dd602543954043889a007c021818f0095010e226801f008619ec391832d17c2304400b8219024a1b842418dbb10160a2c1554125803e012a021c44d003e04b4021800f024a052c0254125889a17bc2b2801f023a005c0a9864d09461b840ce8125045e07043d2415388321132058c5ef0aca04d42cb824d08ed010e00f804b025a113402187f30bf20d3c5c88219037e007c59f811d141e054c0588aaa82a71b8422687f30bf2007c158826d17ba05740e782af1e1a042c10b40b18dc2005c0e4882731e626ec479822704e209cc05881890e9a3c5c74784a903823c8cb54404382a6113400f80430095054e097812d806a007e22685671fba007c5898222803f007c7ee8152803f088c7528355003e080c3d5812d0f0208ac8a28af7061a1f1415c430d825a088c75283550456451457b8781003e080c3d5858f312a0ae65548625069e358c037422b9d4a0a1c11582b923fa165215ccfdd003e080c2fc8009181a2be2115c2030ece4102111c203025a0d34752828704461da41ad822b22ca2c8415c846708d61ea215cc59901c647f2111cfdd025a080c1a6815384462c22058d07505a601fc519401f840604b408e85651fba054c00f80b10699007e2b285ef1a86007c231846b049b10fc2d64153849a)) (q (ReplayFast.packedGroup 6 0x7ee2b28840815b07e405641eb8cae3cca0afc79502bd036e37380da83cb1bb456b41d9952a01f20ebc7750165011e740804683a7122c14a41cf98c6031a0dfd2db052906ae37286e7011506a64028830833b1fbc39c83df2f1106060118c3316f653340c04005800a0a920cdc0051af5063e00282dc830b0014482417f800a55ea0b2c0050d09054e0028fe280ab001402a4147800a0f120a2c0051669050e00284c8825f001452f412d800a12da08ec0052819045e002962c82270014ac94111800a529a083c00515810416002940a81eb001474f40e1800a0cd206fc00510bd031e00289da8167001454140b1800a28fa04ec00510c5025e002860081270014550408f800a0cc2046c005066502260028a1080fb00145534075800a2172038c0050c0501a60028a7480b30014302404b800a2992024c00513ed011e0028a8e8087001455d403f8eba090444b403d800a302a01cc00514c100d618b8e6c804b16542cc85ed2285007e002935b14220bf451f40118dca110c3894009963e024a002c035000a00940fd8a81000a009401a800f002212b45558009002e00f41948a2714e6007c0238049141e4cbc03f83ed060232944ec401f807a29cc0078025006a00e400884ad00860014555803f065201d4083804b105a26ec4a2805903b2007c8bd881510f2283a02cc011095a2322025c039006a001401283290dc206140b24049806a159c012800900721ba43f4871b01664dba023c025007212ec002403980722a5a01fc035000a00941948be1000a009401a81fb069d00e600895d9007229cc01ec005004a0ca45f0803480730094002803503b2003c55581fb002201d40048a270ba6121c0c28a81022e283c1e3807f082d00d6002803d14c50096002808f007200fc01a8025000a012460f82f50e4619ec5558a0f1552011c374804a80a30c3c215403f800a0144007803510120044256864d0012289c2658d8a806b009400884ad000a0024513809d007e214401a850d1b1500d65398025000a1b8400884ad013a00fc42b8aa910a22aac0238a0f001200d4a4c4047869e00940088009144e3ac44dd89b911e6251400089eb13da172c4038ed8807f00140128b9d17de00442568d6b0dc22efc79a846b020a062450787f505e202740048a27001e023c555804715520f1c920834f11e223cc00089bb0cfe27ca012c07d0112009402c803e804b01a41a789f5001e00140478aa9155601f40048a27004a26e4ab981170ace002417d8047028a16c2034c07d00d2022401f8070811301f433d800480e3003c0348005011e2aa45558009144e27b41a7802513721082034c005011e2aa40078aab00ea002451380692c3e27d401289b880b3003c555869300fa002402c4069801e2aac349807d00120d3c02cc50d293100fe2f78011000a30b4baf4011800a004401f8a45007b00f4028c08f155100fe007803f155200440cd403f800a0024513911f0e46282c6c5403983362aa2008c039001e00445238005155600fc1948be0807f00445238be10012289c4f38005007e215c5548001137223c40088a4707fe0bc42538f2e807f002451389e700a20044523800517be0cb401f40518022291c2b285ef000a01d40048a2701be2e5c8378a0f250a279c1e382f70ed500460028009144e004401c8a49001e037c5cb885b03f617e45558a0f0fee4a144f383c705e200048d04039800a00248028b9118222144c5640118022294412f8004806b0014191859d0fea06fc00b83c100a1007e336836c8023004400f8693000a00245138b9118222144461401f941e00444e5807f06020024513800f07da2aaa008c005065a304452840058072007c5198035141e01fc00280110f8627940048a27018e01ba01cc06f00b200d4507806905e600245138363076201d403886651cf62dd401c4071803e01c401a800500120222038c0590012289c1b1807100d1022600884b900eb0024513880500dd01660378035000a007c1388068803f007c00280090022003cc3940398072361a00fc011001e007c0448418806b01642bb807d012e01d402c856d007a2aa401a86e901c2259c24f891b011a2f2204bc07500b215dc100803d04c62aa202cc097000a002454b8a6300b2098204bc01f064a01d438b8be100f901d600289f5000a01a40048a27147a3e5c539806f00e320141db8f2480b34d7400b8325000a0b0c17a40438b9e01c200fc011001e010c002c01f00b2061402c832b000a005c8bd81d680e317945234059800a0164b884005800a016403a4005802a0014038828f001e1c9a038c00f002210ec3934005800a01c203ac77300f901c602c8a96800b007c59f805900220024513800f000a00d42b38aab0ee617ec5548c111d660bc418f8a0f0d1201d413d83f1179a57145f487ad171a4724c4f401f80b201f403885fb18ce01640388773012e01d4038877301ba025c02c80110012289c135884915561a24402801f28a501d6554800f00220d3c0048a27100201d204bc09700e20c7c60840a3a6de384424881131711025e03885fb0aca3aac0f3877301ba191404b407180b2028c03880890aca2554755987901622f84bd2800c80e3028c038826b109203d419585db022d03d60048a271556201400886890e9e514a038c009144e028c13588491556201402c801100e2) (ReplayFast.packedGroup 6 0x188430e85050d1d0dee2b385950b321ab4282861a83a71e8c0118ded0b2a038c41240f98bda0312012c5670c8a06c40128bb907160e7c15e8831105e197430d861d0a0a138c93a85992a4a03e41a7402583620094418867f03a60af40848a9e85b7118c11041098c8a20942b388710f2e02d4820853709d6048c25840258c8a20942b3865d0cc2186c30e80250a120924195834f02122fc405a80d7057a1664b6695571e25042632285670c3a186c0d88dfb1fde2d9c2cc81091eee462415e927501f25b32124c6450ace21c422a80d7045f3fbc2cc40258c8a20942b3861d0c3608bc438845509d602d406b82bd004a514a117c22f2d9a35fc1a7422f900629c478e8d7f0085074e32285670c3a20c433f82bd016a21c454f41c58e3218e20d8c6450ace209c04e8823103e0d846fb865d10621f640e982bd1c3a0b6c0e28925108504263228567075e209c0d882bd1062197430d861d021251242cc85950a0a3fbc0388bb908aa2094b66894123460924a6441b18c8a159c082812307aa491c20a837b00e2165411781b11eee416c30e437b8c8a159cb27861b0c3a136c27280b503622d045f8922f00490db6274861a838301b412c8ca108e611ac011800d033207021b2c6e111390d6e9b79351001907fe3f286f10dde07fa163cc152a820b1a1abc7e726a201aa1aac3851ce241e409180330176304a1a8c4eb0dde1dda1a5c6ed1b1d03c600092a8818b031407842cb85961df41a542cb8fca1bbc2a2410b9ce2138c97086210c36042c165434b83e2545c09186112cb90d0e3158627070621d4481416f82de0664149430384ce0e1c0f89860854b55d48c08033164e19dc30d422589d20a948c08224860341e437483430eee13a427584e3024600cc9a4800885ef2c543bb42eb974a0bb46fa8ae282d705ac26782f70091086633c84a1043216dc0cc8ada859700cc9a7820084df048c2124261880e2c9a12bc0b50c390896a788b272b3d07763d59300838f0e7c165416b899e0222078c0f100f9040e04e882281e305ac0788411017e040c238871102b62b2402b814b03ba2b2c45289f5007a1fbc4cb88e51baa0aa20b5c47102062b241b4807c820703c420880bf15960c0c3f286e50982168caa88bf1103e2094081816b00920c2417b80b10112103c8d8416b85e2133c70e840f05d1040e0788411060602fc37285a317e220941b084710e2a056c56584c100ae052c0ee88a5007a01f468b89f481e3052c1818acb02d6003c0788959017e0c045558f7702061f943729551038e01f455582950fde26545d283292c3d071e14a82f1038e2224267899505d22e941d796cc838f0bc4024830905ee02c404486210c3a0ba429b93a2820705ac07880bf1eee2b2c2388c5516c60d2a078cacb04ae4b5403e81c70c76052c0ee816b001e01f42388d9d02061fbc0788224838f0bc418186e51596095c36f95510fca052c0ee82610c4a05ac26782eb038e3f4c3c0826f132e0d362ea888884df0a545f48311101a27e212bc16b001e052c0ee84710b8217dc03e810301e22224112caab132a2e941da84208207189403e80750f023c8c8b2822504ae1fbc70e82f10205095e5558997132a2fa45d28db9283e10820b5cacb08e205ac56487e50b9216641cb8f2283bb107c11981fb0b9217b423883030dca0ea474c86250fca011424a8acb2aa216e432e81dd00de0a54a92882d13722fa45548d6529de0d84114c12306b1077656585ed060607ec11986e52aa216e432e841f0b9211c474c8625052a01bca92961110590686401846f0a9e145c26984df0342077438687630fc61b9c4bc8b41137a08a20d0c28d06be02ec5898033040606841378256868f1b84568947f0e190cf631f882485f7136c28b41b98c7e51ca0c8cdfd06f504f6af8987f05d1010617d8040805300a436a85250a4630ac3b18237027a0d9c1db8191062606e42014335817619dc199c3590fce1872198c5590fb6157c2ae861b09a61d8c11b813d0cb50cbe31f8c64865b0f3444b432b888e10e2194c65d0c3900164ea80052bdd0c960cf874c85f70d841b19915009102f62b6828d1b2e61ec17d975b017a593cb488623092a492a11cc6e51ca1049e237846516f2049c0c1412584720492191c6e51ae90c7e5918104861f15b469f430dae9e0a22183cd41108e113a180c5c1007203d4803803c85fb159c7bb859908d62c4c3738d9685f72c4c30786e50fd10be615f82c105eb63e40aecb932eb60572179c8030eba15aa172c0590b6d0b8e0598f73016103e62df8f77093e03e2170cf5b128257ac30e42dd922e12a430e42cd82422a02161ce3513b10abe37082af060e0b3215cc08110d50ace37681a50d75069e33081a685631484aa440a38bda028a136c57b04d9098e1708262855f1f1c24e42ab8dc6314a113c679044d0a9600e8dac8547202414a8e3e8543202414a8810853f202414a8cdc81a30ef4068429b8ffe10020dec2f903790a5e00583f6851f1f5414f428b8dda2ed2138c5212b8106069b78180831f0a540c740618bc2018211ec5f7047909b6354845a84c70b8c17242618296112212fc9a30f7509760108914849b0f6c9504247850e22da119c565098508ae1468478844f15942cf422386361af210cc6e916dd085e18e884e840b0c9c14d42038dce4d52100c6e917f5)))) (q (q (q (ReplayFast.packedGroup 6 0x2749f8409381ea1fba044c277084d01164dd8c23006900fe0078aab0ace051c04985ed026600fc02480b10112289c1db88050c8a165402b80450cba20c44dd88e708f901163228e9908c617b42ca81f303d618740549449008a2acc0578f570de207bc0ee4093826600fc02480b10112289c1b183b7100a00c40598f2500d100fe04482bd012619740a3803f026600c404481031376308c08a89e51d2a28d208ac1330062022401a81148207593c32e86451d32118c2f6859503e620c46ff83af0826070c0818fdf0b6a4f140024115943e27b409f822e8127051c01f86450bda16540998170807f04cc0188e1d1b3a1fbc4d08881133e257c4ca8ba5132e23ec47280890aee20243228093022a00fc3ec8a81100a285c51082a706ea04840e2403f826600c470e8d9d0fde265c0448995174a23ec3228093028e31dc4cf895f007e20c46ff953502061ce4ad94103965a275406cc4eb05b5024ead28805012500fe32284ad006204cc2bb88090a420ac40498831105a09c46ff83af027e1eac3d8803f142e28cc6c5871f1ae6169a049c65d0fa21f0cad2861d076e5d1a044c567155600c40e98147011217b4099864501b1022601881d3023e051c04989c1110226fc4af8031030a01a40598133009202c42bb8809007a0c242e1812101120a3408183af1cf6238c16e40938126200c018818510620ebc08b828d0205047e0a38031026619140e9811f0bda036674c80d90b29047e018814703a604cc70e85771012367413587ef132e26544cf89a111ca2e944af888105c20a4408f828d02060ebc418867f284e244415387bd05bb0dcc0e2410383a619140998103268a0e5423685991eee48bc16e41038c8a040a08fc133006238746ce87ef132a2e9408f88032c3a009208fc0311b3a04cc70e87ef133e257c4ca8c77174a265c0a384ad048220b4b1f96270f62047c51989ff04e637d42b0889b1242123476c411f8aee202401fc03f1262252c08f81211f550b8609989f4852300c4540426b8c8a04cc0818393268a11b41da422f81923b4a0e9c09d052107163508fab038904fe09f8a348363066439a4031801e00c20a1c7051fa900c60188133036100c62b380310286193c2fb88a5038604cc1178b2d008505562c8846308da05547bb81d2828701f42b38031028e050c371864f04d64fc417084eb1fa9050e0a1826b028e00c4099831315560dec73289ba86f714841e096cc8627193c09986e11faa11acc228599011e3ddc189882284d7051c099826a86b71b846cb426b9956193c1358455104a23dc18942ff8b323fbc31042e1aa82186c35685948063003c018426d9fde5502018c07d026606c401841d3a68a2c7c0e99037104900c61248031132905567bb815501c60e4c91782fe82ab21c456c801d05fd00c657e8ba504da00c42fb864f0266159c2c888a908c63ddc310861d09d2197433b803302aa0eb415e8dfe82ab09ac0aa426d806217dc099822e84931754283422f8c9e159c2c888a901b33ddc170403180fa04cc0b5864f0ace06c40a187ef132a2e9457e8031045e1154371879104d60eb415e8dff0b4a19743d5861d0ef2036410e83a4845f04cc0b581b102861fbc4ca8afd174a159c327824904d60eb415e8dff0cba187430d8f77045d0926018813302d606c40a187ef132a2bf45d285670c9e208c438826d075a0af46ff865d0c3a092430d426d8ace410405a8fef0d1e1872018c13302d606c40a187ef132a00c413581db95fa09b2047c56727dd00c60a381330ace005c047864f104620941bd879d06263ddc49385990d5a11ac385861b09da00c446781db05850c4e2b3861d05c21a3a135c5670c9e4d141bd8b61208e3fb431041b18ace193c7fd867102e33ddc30e413f950e0edc50f4133801e0d6c0b8904d027e07ac01e846d0cae04cc1c8836100fa0e7c2b385992a82138c26f800d0e3606c45218a3b146a28cc51c889f0fdd06c601e87ef132a06c45d2952f076e569413841b1932a26845d28881080a1ef49db950d04e104fe1ad81b1050a05c4826809d04d6159432b8313027e4c643f4426b86b602741358171209a195c1c883a0878328f41d8caab076e289a0d8c00f03610eb652183ad142906c61cf807d02e20e44826865702660d6c34481b0874301c40f9c56703e616520d8caab028e07ac01e87ef174e06c21adc17107420d6a1d6ca2d1a1229e21adc171209a195c1d841718c8a003c0b8887100da09ac1e0809d0bee159c454425f984a0f5a0b8c00f0c8a0f040b8825f02050b863108f5b0c39097e32785f704be079c2ca859b269611b468d41718c8a040c1e0864f0bee05c40f9425f8af622920f9c5672a820b842c841718c9e31940f9817106b604720b8c64f18ca07cc1e085f703ce01b41d6800b26de05c40f6825f168e00c4b0b8042878319141e0417f858a05c4162817702fd0f660a386a305850f16272959c878320940f9814684db1cec51341f383e609b21d8c147026741341c8857b0f3611cc21a81330b310d6e142831d06b60b021d0c3a107460eb62b3823c8753138c3104263850a38149b2825b04c50e9e0388594873f01f41c3c31714790c4e4118b61072255020dac09d0369031e18980c686b701b42b3864507225cc4197882306b6008c28484670d1e186a048c1a501210dee2b3837b1eee) (ReplayFast.packedGroup 6 0x19c55580ff93ea5494290882f147a032451340eb8d122aac2909525306620ba033c0af00d2019c04040ddaa4a20bc1d989ba80cf05ec2f880310c7e15b4338861d1bee3844c7c8e4f033500be2f884990dc2294c9398adb005e001c033400b80d204cc00540c7909a2762005c069010202bc2f8800b0ada19c46cb81ab0b7102ce24c8d1f1755002e05780810be201a4059800b02d6031c06e400b955602cca92800b067202040188a3d153e298cb078a0f152e27d440186d5105e09cc4dd89b913822e3447388c112ea2204106863f0ce20cc2059c0af010217c403484c7071211bc58f93450165002e0058068818f0a1c1c8803102f6066cc7c8c0717265d6c4918c1b12125e0c01981d5021a16f425e820320621c52059c4990dc205fc0a78250810301f40578069010203fc0594041806203fc0588aab009603ac5138d871376239c02080e3018d03fe70e820b01c760fc0bd991501c6393c5f887d2816702cc03e4041944e02c40248041022102ce55580ff057a01a40598791015e00c431f833d01520d848268a3d14c629cc51383b113ea42a406489970352361c47288fb06d503fe0348133016728f4034808101660af401880ff14c5040e562828a81ff29cc51383b1215226545d28d872d9a1eac07386e10e6252640d281ae816703fc53990a9132a2e9454f880300d2195404080af0c7e02cc3e59525152e587cb6686d50cba0ebc08a833d07264d142a7846f05f6068207fc03114c502ce05982188103007c040807c8153153c23796fe810301a40188081015203fc5218a6914f22854854899711ca28b42068fa314ba27ea07fc03101fe02a415e8069010216946ff87ab0cba1b8c3c887790c7e0cf410e81ef02923e8a054c0690266020651e808101522aaa07fc0ff137502a60188a630a422a7c539943f141e289c854827b132e26545d28afd20f6040a040caab00d200c40d8800b153e298c539943f152e200c2e390a909660202005c63f050e0e44054832f06b25d6c005903084330cf43638f0c80171e6c60d8923001613b430f41b180d21b840188a9f14c629cca1f960f141e200c8548995174a0bb46d28c7d01021eac31f80a9065e197414383910d02187cb44835d0f360cac0d8824b0e69046e24c8e6e80d302bc034811b0be2010c08e84990dd20864364884a8443289c507860d04f642cc110420f8812083c2024221a666244a08dc11b1555055e374819f0d69046e08d807c82a7313408e411b82a6055c51e803114e6046c6c38a2683a731345074157947a010c0a98a730062055c08dc9bb1846046c531415780d21ba438b87ab057a1d4401881c514c604742e38387189a289c1d887ef141e4cf44ca827b15fa41ea0a9c06902ae010a08dc387215101a60578031023601a403e8089955617c4021811d0712126435781e5070e289c36b865d03b2022c4b98a0e80d3046c01881d315560224058804b01d6054c0348049144e361c2ad98f683a72aac02181d300f9077614189ba83a7046c0188a3d153e298c5468a73144e0ec4367811d070e42a40e989950f564a4a0e9ca2714e600c45318521213642a413d8995141e2e9462684f7176e06a43f183a324ea197431f861c823702bc08d8043023a05fe24c85f10d5e079433e8ffd07121b5c86c8b1f2b6e022c12790cd06bd046e0bf803100fa2aac044ca73147a2a7c5318a8d023a27d440185c70d9e06cc70e87ef2136265c4d08279175e2394440900300c6115c5de911d01120a7458088dd023505fe021832f015e04746fd8391050e00c4168803f21be05fc0ae816d004662c45898513164e08820dcc7910371061637481d282af1ba431f818503ba19dc3398899038600cc1ca80b503ee055cbad41b98c7e06e408f422f8ada047c27585b083bb1f043df964903b907be371879106a2070c593851b0c39061631f86e903ba22640c241dd8f821efc01980bb0c3e138c3b3934683a715b48e541c58cd63b4c51340838cd6020c06141c395ee0bda0c2c63f030a138c275934500464c0c0b8c0b515b102be057803102e23d340a341b989c65c2a0b8c171015d06165b681b882e3051c099c6e30f22089431f833d2efa0a9207ec0fd1c761ee2057ca9f015e04cc0a3413f8dc22a8c4098255064904ce290803100fa2aac51e8a5114c60ec42ee8121026620bc4dd8c230fde0b0c75b82f1129e007a099c03114c6294403e87ab2a4a1b841618c4d0e62007c0c490d115fe1832090ca5100fa00c453185dd147a0ec4555852114e650fc1618eb70dc2048441789bb18461fbc00f830b042e27d2090c07d0a421ecc073801f141e43444cb899515fa040e1758a27003e283c13d95b104fa158415c40af806202bc0818146823f19c431f856d0c35040e338863f0ada040c30e8349022f02d49a641038caa18fc2b68115104a186c9a283952956137c98186e7163102be03e8aab0062174405781471d6e0b0c130835b02d61fbc54f8803020504565f88819016a0cca081c147132a00c40578a9f14e6298ca1f82ed01020d6c593829701670d6c593828d0c7e19545f88819016a0d64a8a8673184a187a040c995174a28f42aa89f515fa265c507855704e606f413e80810ac22b92057c07d028e00c41c882c31d6e30f40bd8259046240c2054c8f7065d00feba798f9206100c60078031007e)) (q (ReplayFast.packedGroup 6 0x1b8c3c8800b18aa143a057c00b0c3620942828bb880e3002c1c581170c39009608e8025001601c41cd84f7008501c608e8073150227d474a8995174a2a34012800b064201540598a9f10061b3c4518043225602bc1a9943f0cfe19141d781f323a602dc03840af804a02bc00540b393ea03fc5398043004a002c190807315023a544cb8baf151a055c0598a510a32298a07fca8d004a002c1fa8ab881eb002c1e98b06815b002c1c583d3125e0a3470b8e45160e07dc05680bb016a2c4c593803315ee008c3778b3881670094005832122560094039800b07ea055c03880b2813b367404e407b8ada593c0884025804a0472023c5651d810106005838b050e4b6c023864b0c92008c0f88e4517261054613402580e6009401c88ed008201ec07a869d132a2e94ab9865d069e5ba4a92856d001614cc0f281650c961924449820481eb01ec02088ed00e6009401c80ff151a283c5318a81069e289c1e383050cca03d440287ef152e265c4ca86cd174a2bf411040ff80f601cc0128039141e289c182897281eb03fc08d87c12c9d01ee0058041064e009407a8108808304540128073007205ac3f7899f12be265457e8ba5132e23945d78a63150201ec333866511ca05ac5468a0f153e27d436782731006018c48981bd2252010203dc16b151a283c54f89f504e60c544018063212a01ec6a783c3105a084c3d88f8a822b0094039803902d61fbc4ca8c771e2a23b408a865d0086046e2b681e50dd20eec10d8fff1786251a08ac0f5004a01cc01c816b0fde0a044ca411186da2d7430e410980160e6c14388a105ea32c207fc00b064e0e6c37482b50a660d44325936f2abe070a00fc9730cba007a07ac0f5008f002c1c5804710e205c459340f580160e2c325864915ee008c0f882672e560b2a023c00b07162094438904109d613a43b68b1f02462c1a012c073004a17046ce80f50212011c32280ff03e502f62f38a80808f01cc01280f51b3a04240b5804701fa06744ca8ba50c8a03fc08a4025828e0094322811103e617b405e89bb18461a7205ec0732ae62a0409b80bd2b4904463228025028e01cc088816b0fde26545d280c281b3159c06c41158ace17b464595731eee0ca2088c00b07360c9c0ff835710e201b475582cf08c61662084c00b03d6028c29540fd8dd2150a012c00b004a1f346f68533008500960a3807302d61fbc4ca8ba518ee03f432280ff13ea04243eb8a811006009450688292b2d04263f7899518ee2bf45d28a0f14e60d3c03f92031db2587c416818908fe229a07fc5650bda055464540fd80160e2c32285670212095c43840e39c3e2c7a061ca0f1502289c05ec3c7004902ce32285670b2209b42ca409d941e0d3c4b98a2681030c640e74073813a020403981130b82002c42c863f023e19c431b86bf0a060caa040c00b19860202058c00b07364872040c09d00860204058800b023a02be3c4814681032aac02180b100e6298c5078a9f010205ac4fa8273015e15643388aeb028d02be0578a8c81632aac058808106d102c65468073010202cc531943f13ea02c400580af00aa0c8408e40b3810205ac0398aab14c62a34507943f13ea09cc05780b1813a2a7a057c8030d9e018c380409d9bd6002a040c63f05be002a03cc2270bd615946bf81fc80e701e4005c00f0015012e14380e105f101267ff955104ba5a22022c285063a292a020cfad15c500d62b68b53051a365c37281ab162600d4981964f07ca4f1a01ad4f3103602f2018c2b3164d007e4ca8afd1d9201dc0b2400b803e0104018804b001600d404e9171009202c45558a27076e0b8a00fc00b013a00d44598043006a002c04e88b3003e28f2020c0350016027496d401f808201140188a63151a00d4374800b1556007c6c38a2700e6352c0c2899515fa47ccb078557106601dc3a2856d0cba3ecc52840739556361c5138a63013a0d3c539882d106606fc1d7960f1c3a0a34061807705de067c4d2401f806a1eac039801f0dd2054a00fc03114c6352c4ca8afd0f562a3401a801f0312046c49c401f803e283cb0780351556183490b818513e901ce3d580410062298c01a86e90e2e1d440058aab069e29cc0a9960f141e007c418886900e61f644ca852715fa03f2020c00b150100d603e8a3d0082002c01a8a80808328f44ca8ba50166002c55580412a4a02746c394f3144d010651e80b301021484005809d155600c453183b1144e01040ee88310ada19746fb86490c96008c5f88e5911d2362a020ca9f0062298c0598081001602bc53981211376308c8548041003d02ce51e8031001602045558a630a422a0454f83b11a9626545d2882f05e6236c3d98a8d1342220416683170e8e083a057caab069e078a040c00b013a0204a7f800b013a02047da93428103002c04e8031010202bc0594081801600c46fd80b307220a1c0408515004600fc1cb40b3823a298c01c8e1d0fde2a344fa8a3d133e22bc4cb88e5175e06cc54087450a5102be1c888208103002c0da4069846a5cfa033c521298628b2017c0bb07c1002e03e8067001652c40338081005e02bc03482850166031a033c02f0016020403480af01c608bc09f8aab147a0ec407f402f80ce002c9428069005e1e44018833d06c203ae531909513e9019e0348081037200be0058689010201a4057802f01d6) (ReplayFast.packedGroup 6 0x188c27584e9163e08a2059ca1b0166069c50e40e9932e26545f48ba5054603a20f6c28d0aca365cc3d86e50356001439540e991c203a40f7888a8183574c50b8a1f0182046414d8781144a0c8c2d841d78002265c3f781d70bc6295c52681ed140108061e98d5883ff1ba42b3863b005e567c01981f7040213aca8741fd9b72189403d41f3a16a225c1e680e283df03f444680e701c6199419641ed800223c4078871d248103761468b5b049a61fa012c02501b900a6012802883d7009426641bd804a06f20a8c02502a1063e012827c82e700940b9400b8016063a0f4c00b0f9d035601280d483cb009484541df804a41ea0eec0250d610756012907683a7009491141d1804a1b0a0e7c00b2611071e01285508387002c1dc41bf804a0bb20dcc0250ae106d601282408363002c34c41af801621920d0c00b0ea9067601285a4830b009411f417f804a33a20bcc025220905c6005848282c3002c69e415b801642c20acc0251de9055601291dc82a70094c79414f80165b3a0a4c0252c3d050e00595b48267002ca2e4125804a514a090c02528d9047e01291de823700948594119804a26a208bc02515d9045601284f48213009460c4105804a244a07ec0251c7103d60128c5c81e7009463e40e7804a20b2071c025105d037e00580de80eb002c03a40cd804a1d8a065c00b07550326005879e8177009440640b7804a203a059c00b145502c60138042815f00944ca8ba507fe0b240a8862507524eb2013c00f004d01a650e912b1409009e555811d004e01744fa8069028e002c0128a81155228f41bb80af0dd203f45398d9d0b9a33a43d5815903a502be0058025155228f41bb945d017a26a2034c14700ba18ec0138a3d023a159c4fa8717015629cc057875100d200bc10d4069801600945548a27076200040648d87183224342aa80690f7102be0058025155227d40138a3d06ee51742ea89a8807728d450383bd0421009e546811d13ea01740138065150200ec05780b1017a1fba058c0250e2e265c4ca8be900022e9457e90212e6a0a8c6dc8a27161a18948958a0f1c7206f408c933d153e0ebc03d87c103ee4222057c03b1d6603f40a3403b804a2a041a78d9d14e61fbc2e68997132a308c5f48001174a31dc06590212e6a289c120888b2256283c01d88970a4e3b62013c0270156051a013c0250016019402e863b0d26159c2bb8a73069a265c4ca896917d225d40008ba515fa4084513912b0162283c6dc880f04e61ac41b0802709de13cc27e8147167a0ebc19a80b3153e1ba4057939f01c65b2c3d440b3804a1b3c5b587030ec21ec40b0812481631e0475980af860241e49cf8677022102b629387b880bb017403e4071804a1cb202ec04314c62a344fa83110016019403889f500ba00e43f789972c1628f45f4829e80bb002c012806500e227d401c87ef023a051c4cb805d2c162fa43c4801901a901c65318a8d00e227d470e8065147a0ddc01281d900c626a437f8d1680e301c40214073804a03ca038c14713ea0c4454680ab1c1227d4055805d804a1fbc4cb88e517d22ebc03880652042283c02e823f14e501c63f7899700ca000408e912b144d01960058aa880bb1f743ed86d30da21e0c02e86f905510166012837f0c6601941e8405586fe18cc0328bb2808300943f7899518ee2e9436183e6806b186c2759302804b0a54005c07d001e002c55540198dd2150408d401188b2160a005c02500e6002c00c8a8100220e6c3298613063605d40be8055164e2c8c3f08d41060e115454b8353287e3c6c54f4011803200940398041002252640568070802301045318073150227d474a8995174a265c4ba88e506220064012800b0642004402a8a9f01ce03ac6a788031b4a20b4109834f0cca04fc54b80350daa289c677833b09ea3c22020c073150227d474a8995174a006401280b300821484a58805901ce2fb2056c00b125e0a3407a80b501762fc40828b230c22183c0f481ed00662c4c247823880e3002c1c5892f051a03d405a896517e2317a008c0ad0dc61e44005832100e200447d18179164602da008c791001632fc3718017015e1154591864b0c92600c0bc94ab08ea00443bb95f52ad614fc9158622815f002c5dc839d083a5c842718df9182a0742038caa307ea0b5c3df834680b319142b3861d1eee16642358143015d0106322800b05fa24ba00cc02500e6283c05e830500e21fbc4ca8ba518ee3c54020801913ea03342b68a2700b25ba200cc07315020c143f78995174a2a7c4018e39133e257c57e899712ea23945d78a63004a1bd49128afb037a15b400c8aef00b3007ca9240198426018c401800b07fe20241a18f4718123e342c187db0aba225c44d8877120225ec437892d070604e421980190f1e1d82020c07100e602f450783050fde265463b8f1515fa265c4728baf14c6009408489f5016227640208059144e062c54b410980c6489457d83610229030e31283e280e300943f08073004a2a040598a9f1006002c4fa8e95132a2e94061838b0ace1914412807117e21e6c32e90412c3e20b419587ab1e250336005839b11de0424143841506b263e405a963117e20c7a02cc56d061e077c38d836500b2033208ac45502b618941f18f5e81ff052c16140b181624dbc005839b27ee05ec05982ab230502de0e384548167))) (q (q (ReplayFast.packedGroup 6 0xc51e4001801e01f455580110002000c0e4806513ea2a5c51e8a63141e002c06888ad184615e43f74001955601940018e1d000227d2002c21507e5000600881f5000628f41bb801114c62a5c02e86f5059200143498997133a26544d08c2317d223944ba800112e22e944408211023e0a7c08b8a27038e01c41d78631051a00f41f9863501ce085446588d1112e00a43c640118006387405880fd000b01f455580031c3a00144fa8065002200e43f78c230015004655580031c3a00144fa80c70036367453987ef132a308c01d8ba50cc2053a005c0032c1e084451e400595560014032800b155600146ce8065000638743f78995174a27d45398125075e265c5f480b100222a040018d150cc2549451e81e303d61b8c08b828d09a235c2008c005155601945408a73000638740588d9d0fde26545d28125075e198451e81e303d605fc146806b03d2189405f83a6800b0014555806513ea00e40018e1d0fde265c5f48010800b0194555801b1b1627d40018e1d016200142b281ed018100160018f1d03f603948fe922f0009006e0018e1d016203e475b400b93ea000c70e8d9d0fde2a04042800a8023000c5408a3d21aa298a004c63d0dc61e4c27182250549001e31e87930151000e03e800f00ca27d41888aab13ea0024008949900a2044c07d899f115e26545d2899711ca2ebc00180270dea001c34983ff14e62764a1f8a630056081c80180630ae60184507862507a601540208b0d003606d445d891d0cba01cc05080771bfa1d2c22f842f260501561be816280a3004400180ff004d00ae1398a731c1250fc07d8a6300aa265c4ca818501062fa44728ba515fa0a3c0ef83e6802327d455580090006009c0d986e1000e1c5c04d8a730fde08144cb8995144e2fa44728975174a2bf463b912b141e09cc03f81dd1cce06f402f81492406062471380e70cd2226c0158ae3119a23645868193046e15cc0a08a63022a07fc54f400980120bc40b580810006001c05c819f00ba17ac11385650eb24e8c09e80332e86483c3f28265093e4cac5d8932d019e1acc212400980f2283c55589f504e6000c01386f50b3a001c34983ff015615b40788a51144e01442f48a6301d61fbc0ea806300b20d841be8997132a267c1d783cd079e2ebc4728975174a22bc57d8011161a2b8c3a589d900121eac073852301250046318801081271eac349888f10ea231c45e816900e604ec09c80a7019a12d454f8583273e189401740099e260d2c0e58fd90012313a03cc003000e009c05c80ab05850146338863b00f23dba003c065001e27d418889f5000e000c0288a8115561c5c6ce87ef132a31dc57e8ba5141e0d3c539827303be07740748ed9015a039a046c99518ee3c52028c0031556001c0138d9d0fde265c0008051002a0b0c370814b0166025c1008c8c80d328140d38a0280a30b248958aa300d2287c3d585cc800f02bc0408003004e024c0578995174a0b0c00180270dc202bc03a8aab0296310c24c87ab0e663a1c0738253075e197405e808d06ca0144003856d02c9001e0808006817b126468f8341032102be00180af05e205ac3c4894f028d02be4fa8003004e2aac05780938fde024c0a58038815f000c01380b9132e267c4af800117d21bd4540809b141e289c07482a304e62a7c2b68149095e07f405e878c8007000c032403d8f56549476e823b0dc62c9c3d0801303e253c2009c02f2b3e00ca001ca971e8227d418881b3015e27d454b803d0d260ffc05887ef0dea265c4ca899f175e2fa40008ba518ee22bc513815114c6018c0aa800f1556000c0618a73287e40e42b990030c4a037439f845f0026247405388bf00e503762178489036e42bc32e80772606065cbb1400393ea1fbc4cb800f15562fa405886f5141e09cc0a4873f0fde265c4728afb132a2e9457e81dd067e09cc5f4815500c6267c457899d12e2037407a87b50a4a000c3ed855f0aba1c940c6886680071fbc4cb8be902aa018c5d782070b020414318800311890376448889b117a221c07791be818715b419083d32e86037437284e5078a126c061845082a302c401e80fd8ace18ec4ac8eb6815f2a5c7a087ed015d031633583cb035102be058809b8b8207642f480c514a100f603280c7001e27d455580af02a22a04267803d0fde265463b8afd174a00f454b8a0f069e29cc0e9827300fe03f469b817901360b4a0a8ca81155602bc0eb80af099e08743f7899717d20a8c4cf895f132a2e940588a97141e0cfc0e9827301d203f454f8ae302922c342b680bc82930df405b8215123d02f6277862d269236e43c084fb06061a7c011865d016a07ba057c00f13ea031c1888aab01620b241ff8a81017a3a541028995144e2e94110834f14e604940a481eb036a069c0a88b27015e298c31282fc84430f4c06e856d2e8a1a0c27286e50936086478782e4843b02c42e085d914c6031475b41d793ea0194540816b03ae081451341d782d602c42e085d90bc6298c06281d71431086e1a781488167265c00080b3143d08662488e508427337c150416382c60ab2107d0a9174e039a0eac7ef132a2e9457e81dd037a0752100c46f08ca4d249d68201016a582458940f1800226e44788275078e03c408d8e3b03a908361db8995048a2e941e481d4840b00045dd400b82fe002c0d38a3283df) (ReplayFast.packedGroup 6 0x2fa455595d1144e572c32e86250dc200a401381710c3d00a601280070036052c028402780021e040b0870f08de11940be81750a36008a012c00700360044370801f093249cc1fc8c430a7e02f43d5814b015615b455581451742067200fc001000e006c0af814b0022007c0128689004e03ec33a8997132a2fa457e8a0f00521e04bf240298002001c00d86e11e1a1c3c237846502ea008c5938c330a36534c51380771a21009e0008011000e006c12c8781025a00ec3f7402580021b840148b27034a05d49e98e5f01b5007e000800b061e00640a6401b801e004400d801f0492076c4ca401f804a006c555801f004a3acc008801b0d12001c6bf8b950cba01dc0a99643137606c44798ec9144d00960128031004e03ea028c01101f600ee4cb8be92fc9009e5138031004a006c0088997132a2fa457e95d10cc61a4c01383ac8063001c00d8050804b000400385670dd203649f1401b80360044018803b0226009201dc03100360044003808908ba26b4097887a8063001c08e802d80020c740ab401b8022001c00d811c805308b4000401b80020a1418e826329ca055c1608177039e023c0654011801e000400d8781000e00b400880c902b603b4018812f02320d8401d8365005100ee18680008063000406480ed0cea00c2008c001000e0044076867500620c3c014caab14e600a4513403180020c6c0188d40802300b4003803b025e1fbc4ca805500221a4c51380271555015600380518032047201dc0070dd214bc08e402d8002006c003814b0252047200dc001003600b4003803b00a21b840768f0d0e1e19d4237846502fa05d40118b271866146ca6983650c120252028c007025e1fbc4ca8a8d003e00443498a27004e29e45528a69142a1b3c03340278052009a00fc007025e02ac00f403b8002001c18d803b000e00b400d812f0fde265c5f4812106c2007408e403780020a149d5923480370004003814b0ace00dc02880550bee18ec54d801b047a047400083270332027a02ac09d15550146000814b0146001402c4037800e052c08e8001050a1e9c29584db08da15243218516805b000401b80070dd201440768f0d0e1e057c33a846f08ca05d40118b79164e2eac28d8c3329a63afc04a810d020218740168641270201d4214405180a20472014c029141d0146000800700aa04bc3f78995174a00dc00c801100a24dbc1a887ab14a90146000832700ba001c02897ed29e1014637480510042042a028c001064e2de415f805102da05dc0c0405d80022c9c0b684308023001c0978011144d01560008007029603649b7805500b314ac08e40558ace1ba40108643021500de01b80068077049c786403780020c6c1428e712746088c17395f1027a44840d28033164e021c0878bc2804b3acc3f78119132e37745f480bb0dba046406987ef132e26545d2897517d200948e4836f146628c4062855b07ce06d43d981e102e500965d28a171436287451081c52e0e06fc0dc40118fde265c0088025150e2a4c50a8a69035e1adc37d4025805201a4503401f8fde265c5f4800701aa070c0a196450ada007a00ec4f7000100466ce87ef132a2bf45d2899717d229e45358a6d140a256c3c590972e6a0dc41e381df161a04245714007801e01945558a970002001c0088a3d0086289c507836704f63a4c5318d4b088200a41064011952e0004003804300220f0474980248023010c37180010e82085c4ec4007800e0192005c56d0dc600aa003caab0022002c5138043000e03f401b803b003a0d8475b846f022600f43c08118807700045bc801c806f03ec4ca8afd152e283c0c589d8803b010c75b803b0001001e00080110016010c18d8037000e04ac1cc8641071a6454c478c3301f62c9c4ca8ba5003a13acaa0401d8002007418d8135075e090c9b582e680a3000427582c6800f0004021800b0022060c75b863d006e001ca9280510f02142402a865d14c6083c53940558002187cc7c8113071a0d8408c40518a9e11bc31e851709b6137c255916f007b197c0004037800240041ec40118016289c6ce87ef132a2e9409283c7002204dcab940118002002c6ce87ef132a2e9403a8043063600f40c1821b0dc6414c01b84e30eee20ec278956b1d5e1444a24861e8017167451380431d6e014400880550d26002c4ca81f48017002c50740558002298c75b8a81007218a410983610077220c06340118002010c028831b002200e48bd80750fde00f44ca8ba50075014600082330b9207ea01ec00106360a1400e83992eca6454134403b80020c6c142856d030600dc09a83af05d206ac04584df043100de01086e320a65bb2015cd99000100a601b8aff2b8d009e0058a04803700042fb81e680170f1c13d8ba515fa3ac40ef810900150046000856d0be21d64b8286368017046c43940058c863cca001c299000301f44fa806500de209c000800b00063874b078a0f042222b44798c2317c602643f74001801e2aac000801100160ddc0018e1d14c629cc70490a9043e04644cb8995184623940df800522010006008800b06ee00040018e1d01621b840a5856705862a8c568853d28fe0d1ca0187810232170441c8106802300442b680010006387405886e11b2e000c70e8a2703b20812008c56d001e000c70e80b10002052c161894f102604fc16c8b2c8017)) (q (ReplayFast.packedGroup 6 0x1c031805f000634fc05480f7055e63e405c805280070004002801d0016008c76b800700be0044031830f14e600340098017155615cc0008005003a002c0118ed7006204641ff8007067200443f7899717d22ebc0f280030412007400280310002002c0118ed70fde26545d280110ab631dc0e881bf132e2fa45d781e50dc205644cf88af15fa25d41ff82c3095a1c5c4ec8a0f153e01fc86e818f03e642bc45c8073224a029402d81bb086e0b544158130802f001c00082c3003a001437080630f02009c071870e8023002c531400d80023b5c00e800500621fbc4ca8c771e2a002e002800101fe0072002c11d0003003c00e8007000200c43708085008a010404f80770a0e1e042898997011e02545f480bb0c4a0014c7c800b16e6110c019400b800200140038041003a027c03b8513012a023c232800b02b600fa005c0070082007404f80770a26025403180c502de02b2002c0070082007404f80770a2602540a5801701b1000600e814700323acc000812f14c600141c3811900361fbc0698629132a2e945558a9f147a2a041bc8011015600a453940058002006401280388003006400680df028e00740038001000a09244ca8ba51556054c005865d005d00360a3801d000e018c02f809b009e0094059809d010e033403580a3047a003403a849305b6118426c81cd04dd00660a3801d000e00ac0168a0f007604bc531869d132e26545f48c77003e2aac4ca8c77174a265c5f4801d005a001c015806300322c9c04680370cba00d4312863d29e202ec047804903e201443c0951d168d00de0798e32803f00740038037164e007a01dc0070132007201cc00700be018c038806731f2038a019c0632eb601e460d861c803b003c032801d152a010c063804114c63adc01d8007006600e402386250c7a19040478095007e036c02b803d0a0e114c6444047800e0104031804d011e025406d98f92eb601e4023964b12461f8c30f89410e210136003846f0196080c01e87e30dca2c4c5b140398086001c37180a100b20322019c043018e010400e8a63000e018c5408aab007218a401987ef0426428c4cb83610f022ebc03483ef007900ee0218007010a031a00ec043003a001a019c38705e2024c003806300be02140338ed70116460caa880d08047001c02f806f011602f40498893180900865d2800700c628c44ff8a3b146606fc0f2808303e61e1445c80b700e60d8401d912480170d3c0a940098016001c019804d00ba03840498021164e023400494f1011e008c05a804680bb05bc59380c8809b020459381a5012d00ce0038063009a029c030806d01a9002e0038063175603a469f800b02de024c04b81f903460384058803300be09fc56c80d7017101660318b27012e07e40d6819500b202140478b4680b31b8c3c997208093023c03197028077015c06a402180420164044401d8ace012406780af01ca1662008c3bf0021004e37480bf00c600ec06e8013165e53c400e8122805f17dc00385670c7600bcade8594808f018cbad964b0c3900ee02f8b2703f22b6470b861907ae048a01bc0bf01ba01ec3c080e680571ba4031803b03325d9a00fc007017e03743c080bb0c4a18a408880130db21974ac28e83034100162b3801f0056365c0518643011d00062b38007008e03040248037172a0014375808f00010136003806301d21ba402681f9034a024412f829300ba08aa04cc6e9009100ae2b3802b0182030c3758b1327d9011e2b280630092011c06086eb16260262074c6e90aca030402640bf87aa07dc05f40e78c4a02ea066c09b019903963218647012a0164011409981324cbc2b382fe8093018c639400180920002023c0470001012e0258000808b0114000403f807e0002071c15d000103761aa800081b7645400040d98382000206ac19b00010136026800081a311a400040cf887a0002066c3370001032e56480008193363400040c594960002027c04f0001030e12d800081831c6c00040bf898a000205ec38d000102e6144800081670d1400040b1848e0002057c5c9000102b615d800081532f4400040a787d60002006c00d0001028e0b380008143085c000409f84b2000204ec52b0001026e3e68000813309740004097acca0002001c00307010256a5e80008127623c000408fa2fa0002045d191000102268bf8000810f3b6c00040859b8a0002040cd41000101e6609800080ef3284000407191420002037c31b000101b6036800080d30b14000406785820002031c287000101861c7800080bf0e14000405d856e000202cc17d000101560ba800080a305dc000404182f6000201dc16d000100961938000803f0c74000401b8fde2fac06a4007801e001c1c3800700360c644ec401d8f7e5fea00dc0070a9a000400d8aab008a051c0009399075e01143d3819f005a007424b813306c21cd43d580e31902019200dc0070a9a3adc00082851556001c1788043322a1a8c0bd821706c22de48dc8e7d08de3c1c01e83af0f0204d44dc8be9016e0192003c00700c900463d980e2800f000400d8007002226b4611812d0fdd0046008801f2fc90046000801b0022001c3c08024806304b4000401f80360044003801f058500a62ad8040804b0964161401f80021b840c3401b828e004600780070036052c008802501f626545d2801f132e) (ReplayFast.packedGroup 2 0x7d00ca003c00080030416007400280310fde267c457899518ee2e944cb8be9175e004400586e1000e018c1878aab14e606fc00481590ab607440068021153e012c0dc83610f0e02da006c00500060004105801d00621fbc00480070586018c0408b2700aa040a001c0010586002c0028015003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h45 h52 h56 h58 h59 h64 h76 h120 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u12 := (R (R (R Z4028 u56 56) u76 76) u120 120)
  have u109 := (R (R (R Z4136 u45 45) u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3112 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1056 u69 69),Z4065,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1601,(R Z2272 u76 76)⟩,⟨⟨Z490,Z3339,Z490,Z490⟩,⟨(R u57 Z1234 57),(R (R Z4143 u56 56) u120 120),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1747,Z2418⟩,⟨⟨(R u71 Z717 71),Z3598,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u12 Z1383 12),(R u6 Z1925 6),(R u52 Z2557 52)⟩,⟨⟨(R Z894 u66 66),Z3823,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1502,(R Z2141 u58 58),Z2753⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3206 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1633,(R (R u109 Z2327 109) u125 125)⟩,⟨⟨(R u12 Z550 12),Z3390,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1277,Z4159,Z1277,Z1277⟩,Z1789,(R Z2458 u64 64)⟩,⟨⟨(R u12 Z758 12),Z3645,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1406,(R u7 Z1971 7),Z2606⟩,⟨⟨Z935,Z3864,Z935,Z935⟩,Z1525,Z2188,(R Z2801 u120 120)⟩⟩,⟨⟨⟨Z391,(R (R Z3259 u123 123) u125 125),Z391,Z391⟩,⟨(R u7 Z1130 7),Z4100,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1673 65),(R u109 Z2359 109)⟩,⟨⟨Z633,Z3479,Z633,Z633⟩,(R Z1318 u122 122),Z1832,Z2483⟩,⟨⟨(R u1 Z808 1),Z3716,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1451,Z2005,(R u52 Z2656 52)⟩,⟨⟨Z972,Z3886,Z972,Z972⟩,Z1544,Z2223,Z2845⟩⟩,⟨⟨⟨(R u12 Z434 12),(R Z3314 u120 120),(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1190,Z4118,Z1190,Z1190⟩,Z1720,Z2388⟩,⟨⟨(R u70 Z674 70),Z3550,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1354,Z1884,(R u121 Z2516 121)⟩,⟨⟨Z854,Z3763,Z854,Z854⟩,Z1481,(R u57 Z2078 57),Z2725⟩,⟨⟨Z1019,Z4048,Z1019,Z1019⟩,Z1569,(R u12 Z2239 12),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1065 6),Z4070,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1612 u64 64),(R u109 Z2304 109)⟩,⟨⟨Z513,Z3359,Z513,Z513⟩,⟨(R u121 Z1251 121),Z4147,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1760,(R u109 Z2422 109)⟩,⟨⟨(R u71 Z726 71),Z3613,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u12 Z1387 12),(R u70 Z1941 70),Z2577⟩,⟨⟨Z898,Z3833,Z898,Z898⟩,Z1510,Z2154,Z2770⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3227,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1637,Z2341⟩,⟨⟨Z580,Z3432,Z580,Z580⟩,⟨(R Z1293 u58 58),(R (R Z4163 u56 56) u120 120),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1797 u67 67),Z2464⟩,⟨⟨Z775,Z3661,Z775,Z775⟩,Z1414,(R u7 Z1978 7),Z2633⟩,⟨⟨(R Z945 u67 67),Z3874,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1530,(R Z2195 u59 59),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3291,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1146 71),Z4105,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1681 65),(R u109 Z2363 109)⟩,⟨⟨(R u6 Z644 6),Z3495,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1322,Z1847,Z2487⟩,⟨⟨(R u65 Z824 65),Z3724,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1457,Z2038,(R u52 Z2663 52)⟩,⟨⟨Z982,Z4035,Z982,Z982⟩,Z1549,(R u12 Z2227 12),Z2850⟩⟩,⟨⟨⟨Z454,Z3318,Z454,Z454⟩,⟨(R (R Z1212 u72 72) u120 120),Z4122,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,Z1725,Z2399⟩,⟨⟨Z682,Z3568,Z682,Z682⟩,(R Z1371 u123 123),(R u109 Z1892 109),(R u121 Z2525 121)⟩,⟨⟨(R Z868 u2 2),Z3776,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1486,(R u121 Z2098 121),Z2730⟩,⟨⟨Z1032,Z4052,Z1032,Z1032⟩,Z1573,(R u12 Z2243 12),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),(R (R Z3181 u58 58) u64 64),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u6 Z1073 6),Z4074,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1618,(R u109 Z2311 109)⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z3376,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,⟨(R u121 Z1258 121),Z4151,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1774,Z2433⟩,⟨⟨(R u71 Z732 71),Z3619,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u12 Z1391 12),(R u70 Z1949 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z919 u3 3),Z3841,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1514,(R Z2164 u122 122),Z2784⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3234 u59 59) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4091,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨Z612,Z3439,Z612,Z612⟩,⟨Z1298,Z4167,Z1298,Z1298⟩,(R u52 Z1802 52),Z2469⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3689,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,(R Z1424 u76 76),(R u71 Z1993 71),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z950 u67 67),Z3878,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1535,Z2205,Z2820⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3297,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1153 71),(R (R Z4109 u56 56) u120 120),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1687,Z2368⟩,⟨⟨(R u6 Z651 6),Z3517,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1345 u59 59),(R Z1851 u116 116),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z832 65),Z3750,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1466,(R (R Z2060 u72 72) u120 120),Z2700⟩,⟨⟨Z998,Z4040,Z998,Z998⟩,Z1555,Z2231,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3323,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨Z1216,Z4127,Z1216,Z1216⟩,Z1733,(R u109 Z2409 109)⟩,⟨⟨(R u7 Z694 7),Z3574,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1375,(R u6 Z1912 6),(R u121 Z2532 121)⟩,⟨⟨Z876,Z3789,Z876,Z876⟩,Z1491,(R u121 Z2106 121),Z2739⟩,⟨⟨Z1039,Z4057,Z1039,Z1039⟩,Z1579,Z2254,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3199,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1086 70),Z4078,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1625,(R u109 Z2320 109)⟩,⟨⟨(R u12 Z531 12),Z3384,(R u12 Z531 12),(R u12 Z531 12)⟩,⟨Z1269,Z4155,Z1269,Z1269⟩,Z1780,Z2442⟩,⟨⟨Z749,Z3635,Z749,Z749⟩,(R u12 Z1395 12),Z1958,(R u52 Z2595 52)⟩,⟨⟨Z928,Z3860,Z928,Z928⟩,Z1519,(R Z2168 u122 122),Z2788⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3246,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4096,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1655 1),(R Z2354 u45 45)⟩,⟨⟨(R u109 Z619 109),Z3469,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1307,Z1826,Z2475⟩,⟨⟨(R u1 Z798 1),Z3708,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1428,(R u71 Z2000 71),(R u52 Z2649 52)⟩,⟨⟨(R u52 Z958 52),Z3882,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1539,(R Z2219 u123 123),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u12 Z424 12),Z3306,(R u12 Z424 12),(R u12 Z424 12)⟩,⟨Z1163,Z4113,Z1163,Z1163⟩,Z1704,Z2374⟩,⟨⟨(R u70 Z667 70),Z3524,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1349,Z1879,(R u57 Z2503 57)⟩,⟨⟨Z840,Z3758,Z840,Z840⟩,(R Z1477 u125 125),Z2064,Z2721⟩,⟨⟨(R Z1002 u116 116),(R (R Z4044 u56 56) u120 120),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1564,Z2235,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u12 Z478 12),Z3331,(R u12 Z478 12),(R u12 Z478 12)⟩,⟨(R u57 Z1226 57),Z4131,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1743 u66 66),Z2413⟩,⟨⟨(R u7 Z703 7),Z3589,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1379,(R u6 Z1920 6),(R u52 Z2545 52)⟩,⟨⟨Z884,Z3806,Z884,Z884⟩,Z1496,Z2121,(R Z2748 u125 125)⟩,⟨⟨Z1048,Z4061,Z1048,Z1048⟩,Z1584,Z2261,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3116 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1057,Z4066,Z1057,Z1057⟩,(R Z1609 u64 64),(R Z2274 u76 76)⟩,⟨⟨Z493,Z3341,Z493,Z493⟩,⟨(R u57 Z1235 57),Z4144,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1748,(R u109 Z2419 109)⟩,⟨⟨(R u71 Z720 71),Z3602,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1384,(R u70 Z1935 70),(R Z2566 u58 58)⟩,⟨⟨(R Z895 u66 66),Z3824,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1505,(R Z2143 u58 58),Z2758⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3207 u122 122) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1634,(R (R u109 Z2328 109) u125 125)⟩,⟨⟨(R u12 Z551 12),Z3410,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1286,Z4160,Z1286,Z1286⟩,(R Z1794 u67 67),(R Z2460 u64 64)⟩,⟨⟨(R Z763 u8 8),Z3651,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1408,(R u7 Z1973 7),Z2607⟩,⟨⟨Z937,Z3866,Z937,Z937⟩,Z1526,(R Z2191 u59 59),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3260 u123 123) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4101,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1675 65),(R u109 Z2360 109)⟩,⟨⟨(R u6 Z635 6),Z3481,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1319 u122 122),Z1834,Z2484⟩,⟨⟨(R u1 Z811 1),Z3718,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1452,Z2016,(R u52 Z2657 52)⟩,⟨⟨Z978,Z4032,Z978,Z978⟩,Z1545,Z2224,Z2846⟩⟩,⟨⟨⟨(R u12 Z437 12),(R Z3315 u120 120),(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1191,(R (R Z4119 u56 56) u120 120),Z1191,Z1191⟩,Z1721,Z2389⟩,⟨⟨(R u70 Z676 70),Z3563,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1360,(R u109 Z1886 109),(R u121 Z2519 121)⟩,⟨⟨Z856,Z3767,Z856,Z856⟩,Z1482,(R u57 Z2080 57),Z2726⟩,⟨⟨Z1022,Z4049,Z1022,Z1022⟩,Z1570,Z2240,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3178,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1067 6),Z4071,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1613 u64 64),(R u109 Z2306 109)⟩,⟨⟨Z516,Z3372,Z516,Z516⟩,⟨(R u121 Z1252 121),Z4148,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1763,(R u109 Z2424 109)⟩,⟨⟨(R u71 Z727 71),Z3614,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1388,(R u70 Z1944 70),Z2586⟩,⟨⟨Z907,Z3835,Z907,Z907⟩,Z1511,Z2156,Z2771⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3231,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1638,Z2342⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3433,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1294 u58 58),(R (R Z4164 u56 56) u120 120),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1798 u67 67),Z2466⟩,⟨⟨Z781,Z3663,Z781,Z781⟩,Z1416,Z1979,Z2636⟩,⟨⟨(R Z947 u67 67),Z3875,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1531,Z2198,Z2806⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3293,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4106,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1682 65),(R u109 Z2365 109)⟩,⟨⟨(R u6 Z647 6),Z3498,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1334,(R Z1848 u116 116),Z2488⟩,⟨⟨(R u65 Z826 65),Z3742,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1459,Z2039,(R u52 Z2667 52)⟩,⟨⟨Z985,Z4036,Z985,Z985⟩,Z1550,Z2228,(R Z2853 u120 120)⟩⟩,⟨⟨⟨Z457,Z3319,Z457,Z457⟩,⟨(R (R Z1213 u72 72) u120 120),Z4124,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,Z1727,Z2401⟩,⟨⟨Z686,Z3569,Z686,Z686⟩,(R Z1372 u123 123),(R u109 Z1895 109),(R u121 Z2528 121)⟩,⟨⟨Z872,Z3778,Z872,Z872⟩,Z1487,(R u121 Z2100 121),Z2732⟩,⟨⟨Z1034,Z4053,Z1034,Z1034⟩,Z1575,Z2250,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z3183 u58 58),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1074 6),Z4075,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1619,(R u109 Z2313 109)⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z3378,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,⟨(R u121 Z1260 121),Z4152,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1775,Z2435⟩,⟨⟨Z735,Z3620,Z735,Z735⟩,(R u12 Z1392 12),(R u70 Z1950 70),(R Z2592 u122 122)⟩,⟨⟨(R Z921 u3 3),Z3854,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1516,Z2165,Z2785⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3236 u59 59) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1118 7),Z4092,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨(R u109 Z613 109),Z3441,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1301,Z1812,Z2471⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3690,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,(R Z1425 u76 76),(R u71 Z1994 71),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z951,Z3879,Z951,Z951⟩,Z1536,Z2209,Z2821⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3300,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1155 71),Z4110,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1693,Z2369⟩,⟨⟨(R u6 Z653 6),Z3519,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1346 u59 59),Z1852,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z834 65),Z3754,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1468,(R (R Z2061 u72 72) u120 120),Z2704⟩,⟨⟨(R Z999 u116 116),Z4041,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1561,(R u12 Z2232 12),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3324,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,⟨(R u57 Z1220 57),(R (R Z4128 u56 56) u120 120),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1736,(R u109 Z2410 109)⟩,⟨⟨(R u7 Z695 7),Z3575,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1376,(R u6 Z1914 6),Z2537⟩,⟨⟨Z878,Z3799,Z878,Z878⟩,Z1492,(R u121 (R u109 Z2107 109) 121),Z2742⟩,⟨⟨Z1041,Z4058,Z1041,Z1041⟩,Z1581,Z2255,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3200,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1626,(R (R u109 Z2323 109) u125 125)⟩,⟨⟨(R u12 Z532 12),Z3385,(R u12 Z532 12),(R u12 Z532 12)⟩,⟨Z1272,Z4156,Z1272,Z1272⟩,Z1783,Z2448⟩,⟨⟨(R u12 Z751 12),Z3639,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1402,(R u7 Z1965 7),(R u52 Z2600 52)⟩,⟨⟨Z929,Z3861,Z929,Z929⟩,Z1520,(R Z2169 u122 122),Z2796⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3247,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1126 7),Z4097,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1656 1),(R u109 Z2356 109)⟩,⟨⟨(R u109 Z622 109),Z3470,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1309,Z1827,Z2477⟩,⟨⟨(R u1 Z802 1),Z3710,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1430,(R u71 Z2002 71),(R u52 Z2650 52)⟩,⟨⟨(R u52 Z961 52),Z3883,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1540,(R Z2220 u123 123),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u12 Z425 12),Z3309,(R u12 Z425 12),(R u12 Z425 12)⟩,⟨Z1174,Z4115,Z1174,Z1174⟩,Z1707,Z2381⟩,⟨⟨(R u70 Z668 70),Z3545,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1350,(R u109 Z1880 109),(R u57 Z2505 57)⟩,⟨⟨Z845,Z3759,Z845,Z845⟩,(R Z1478 u125 125),(R u57 Z2067 57),Z2722⟩,⟨⟨(R Z1003 u116 116),Z4045,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1565,(R u12 Z2236 12),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u12 Z480 12),Z3333,(R u12 Z480 12),(R u12 Z480 12)⟩,⟨(R u57 Z1229 57),Z4140,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1744 u66 66),Z2414⟩,⟨⟨(R u7 Z704 7),Z3591,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1380,(R u6 Z1921 6),Z2547⟩,⟨⟨Z886,Z3810,Z886,Z886⟩,Z1497,Z2124,(R Z2750 u125 125)⟩,⟨⟨(R Z1051 u69 69),Z4062,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1585,Z2263,(R (R Z3104 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z3118 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1060 6),Z4067,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1610 u64 64),(R Z2275 u76 76)⟩,⟨⟨(R Z500 u3 3),Z3352,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u121 Z1246 121),Z4145,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1751,(R u109 Z2420 109)⟩,⟨⟨(R u71 Z721 71),Z3606,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u12 Z1385 12),(R u70 Z1938 70),Z2573⟩,⟨⟨(R Z896 u66 66),Z3825,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1508,Z2147,Z2761⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3209 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1635,Z2329⟩,⟨⟨(R u12 Z552 12),Z3425,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R Z1291 u58 58),Z4161,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1795 u67 67),(R Z2461 u64 64)⟩,⟨⟨Z768,Z3654,Z768,Z768⟩,Z1410,(R u7 Z1976 7),(R Z2620 u59 59)⟩,⟨⟨Z939,Z3868,Z939,Z939⟩,Z1528,(R Z2193 u59 59),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3262 u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4102,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1676 65),(R u109 Z2361 109)⟩,⟨⟨(R u6 Z638 6),Z3488,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1320 u122 122),Z1836,Z2485⟩,⟨⟨Z814,Z3719,Z814,Z814⟩,Z1453,Z2022,(R u52 Z2661 52)⟩,⟨⟨Z979,Z4033,Z979,Z979⟩,Z1546,Z2225,Z2847⟩⟩,⟨⟨⟨Z440,(R Z3316 u120 120),Z440,Z440⟩,⟨Z1194,Z4120,Z1194,Z1194⟩,Z1722,Z2390⟩,⟨⟨(R u70 Z677 70),Z3564,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1365,(R u109 Z1889 109),(R u121 Z2522 121)⟩,⟨⟨Z860,Z3771,Z860,Z860⟩,Z1483,(R u121 Z2093 121),Z2727⟩,⟨⟨(R Z1025 u5 5),Z4050,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1571,(R u12 Z2241 12),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3179 u58 58) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1069 6),Z4072,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1614,(R u109 Z2307 109)⟩,⟨⟨Z519,Z3373,Z519,Z519⟩,⟨(R u121 Z1255 121),(R (R Z4149 u56 56) u120 120),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1769 u3 3),Z2425⟩,⟨⟨(R u71 Z729 71),Z3615,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u12 Z1389 12),(R u70 Z1946 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z913,Z3837,Z913,Z913⟩,Z1512,Z2158,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3232 u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4089,Z1105,Z1105⟩,Z1639,Z2343⟩,⟨⟨Z609,Z3434,Z609,Z609⟩,⟨(R Z1295 u58 58),Z4165,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1799,Z2467⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3670,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1419,(R u71 Z1988 71),Z2639⟩,⟨⟨(R Z948 u67 67),Z3876,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1533,Z2201,Z2817⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3294,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1150 71),Z4107,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1684 65),Z2366⟩,⟨⟨(R u6 Z648 6),Z3501,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1336,(R Z1849 u116 116),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z828 65),Z3746,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1460,Z2042,(R (R u52 Z2668 52) u56 56)⟩,⟨⟨Z989,Z4037,Z989,Z989⟩,Z1552,Z2229,(R Z2854 u120 120)⟩⟩,⟨⟨⟨Z466,Z3320,Z466,Z466⟩,⟨(R (R Z1214 u72 72) u120 120),Z4125,(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,Z1730,(R Z2404 u45 45)⟩,⟨⟨(R u7 Z688 7),Z3570,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1373 u123 123),(R Z1901 u69 69),(R u121 Z2529 121)⟩,⟨⟨Z873,Z3783,Z873,Z873⟩,Z1488,(R u121 (R u109 Z2102 109) 121),Z2736⟩,⟨⟨Z1035,Z4055,Z1035,Z1035⟩,Z1576,Z2251,(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R Z3184 u58 58) u64 64),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u6 Z1076 6),Z4076,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1620,(R u109 Z2315 109)⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z3380,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,⟨(R u121 Z1261 121),Z4153,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1777,Z2436⟩,⟨⟨Z739,Z3623,Z739,Z739⟩,Z1393,(R u70 Z1951 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z925,Z3858,Z925,Z925⟩,Z1517,(R Z2166 u122 122),Z2786⟩⟩,⟨⟨⟨Z368,(R Z3237 u59 59),Z368,Z368⟩,⟨(R u7 Z1120 7),Z4094,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1650 1),(R Z2351 u45 45)⟩,⟨⟨(R u109 Z616 109),Z3443,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1303,(R u52 Z1815 52),Z2473⟩,⟨⟨Z792,Z3696,Z792,Z792⟩,(R Z1426 u76 76),(R u71 Z1997 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z952,Z3880,Z952,Z952⟩,Z1537,Z2214,Z2823⟩⟩,⟨⟨⟨Z417,Z3302,Z417,Z417⟩,⟨(R u71 Z1156 71),Z4111,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1698,Z2371⟩,⟨⟨(R u70 Z661 70),Z3521,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1347 u59 59),Z1858,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z835 65),Z3756,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1471,(R (R Z2062 u72 72) u120 120),Z2707⟩,⟨⟨(R Z1000 u116 116),Z4042,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1562,(R u12 Z2233 12),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3327,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,⟨(R u57 Z1223 57),Z4129,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1741 u66 66),(R u109 Z2411 109)⟩,⟨⟨(R u7 Z697 7),Z3578,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1377,(R u6 Z1915 6),Z2541⟩,⟨⟨Z880,Z3803,Z880,Z880⟩,Z1493,(R u121 (R u109 Z2109 109) 121),Z2745⟩,⟨⟨Z1043,(R (R Z4059 u56 56) u120 120),Z1043,Z1043⟩,Z1582,Z2257,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3204,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1628,(R (R u109 Z2325 109) u125 125)⟩,⟨⟨(R u12 Z533 12),Z3386,(R u12 Z533 12),(R u12 Z533 12)⟩,⟨Z1274,Z4157,Z1274,Z1274⟩,Z1784,Z2450⟩,⟨⟨(R u12 Z752 12),Z3641,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1403,(R u7 Z1967 7),(R u52 Z2601 52)⟩,⟨⟨Z931,Z3862,Z931,Z931⟩,Z1522,Z2170,Z2797⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3257,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),(R (R Z4098 u56 56) u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1661,(R u109 Z2357 109)⟩,⟨⟨(R u109 Z625 109),Z3472,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1312,Z1829,Z2481⟩,⟨⟨(R u1 Z804 1),Z3713,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1449,(R u71 Z2003 71),(R u52 Z2651 52)⟩,⟨⟨(R u52 Z964 52),Z3884,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1541,(R Z2221 u123 123),Z2843⟩⟩,⟨⟨⟨Z431,(R Z3311 u120 120),Z431,Z431⟩,⟨(R (R Z1186 u8 8) u56 56),Z4116,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1710,Z2382⟩,⟨⟨(R u70 Z670 70),Z3547,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1351,Z1881,(R u57 Z2506 57)⟩,⟨⟨Z847,Z3760,Z847,Z847⟩,(R Z1479 u125 125),(R u57 Z2072 57),Z2723⟩,⟨⟨Z1004,Z4046,Z1004,Z1004⟩,Z1566,Z2237,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u12 Z481 12),Z3335,(R u12 Z481 12),(R u12 Z481 12)⟩,⟨(R u57 Z1231 57),Z4141,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1745 u66 66),Z2415⟩,⟨⟨(R u7 Z706 7),Z3593,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u12 Z1381 12),(R u6 Z1923 6),Z2548⟩,⟨⟨Z889,Z3816,Z889,Z889⟩,Z1499,(R Z2138 u58 58),(R Z2751 u125 125)⟩,⟨⟨(R Z1053 u69 69),Z4063,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1586,Z2266,(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3123 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1063 6),Z4069,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1611 u64 64),(R u109 Z2303 109)⟩,⟨⟨Z512,Z3353,Z512,Z512⟩,⟨(R u121 Z1249 121),Z4146,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1754,(R u109 Z2421 109)⟩,⟨⟨(R u71 Z723 71),Z3610,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1386,(R u70 Z1940 70),Z2574⟩,⟨⟨(R Z897 u66 66),Z3830,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1509,Z2150,Z2762⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3211,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),(R (R Z4086 u56 56) u120 120),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1636,Z2340⟩,⟨⟨(R u12 Z553 12),Z3427,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1292 u58 58),(R (R Z4162 u56 56) u120 120),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1796 u67 67),Z2462⟩,⟨⟨Z769,Z3656,Z769,Z769⟩,Z1412,(R u7 Z1977 7),Z2632⟩,⟨⟨Z942,Z3873,Z942,Z942⟩,Z1529,(R Z2194 u59 59),Z2804⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z3263 u123 123) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1144 71),Z4103,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1679 65),(R u109 Z2362 109)⟩,⟨⟨(R u6 Z642 6),Z3491,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1321 u122 122),(R Z1846 u116 116),Z2486⟩,⟨⟨(R u65 Z821 65),Z3722,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1454,(R (R Z2034 u8 8) u56 56),(R u52 Z2662 52)⟩,⟨⟨Z980,Z4034,Z980,Z980⟩,Z1547,Z2226,Z2849⟩⟩,⟨⟨⟨Z453,Z3317,Z453,Z453⟩,⟨Z1200,Z4121,Z1200,Z1200⟩,Z1724,Z2392⟩,⟨⟨(R u70 Z679 70),Z3566,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1370 u123 123),Z1890,(R u121 Z2523 121)⟩,⟨⟨Z863,Z3773,Z863,Z863⟩,Z1485,(R u121 (R u109 Z2096 109) 121),Z2729⟩,⟨⟨(R Z1027 u5 5),Z4051,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1572,(R u12 Z2242 12),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3180 u58 58) u64 64),Z141,Z141⟩,⟨(R u6 Z1071 6),(R (R Z4073 u56 56) u120 120),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1617,(R u109 Z2309 109)⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z3375,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,⟨(R u121 Z1257 121),Z4150,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1773,Z2427⟩,⟨⟨(R u71 Z730 71),Z3616,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1390,(R u70 Z1947 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z916,Z3840,Z916,Z916⟩,Z1513,Z2161,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3233 u59 59) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4090,Z1110,Z1110⟩,Z1640,Z2345⟩,⟨⟨(R u109 Z610 109),Z3437,(R u109 Z610 109),(R u109 Z610 109)⟩,⟨Z1297,Z4166,Z1297,Z1297⟩,Z1800,Z2468⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3684,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,(R Z1422 u76 76),(R u71 Z1991 71),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z949 u67 67),Z3877,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1534,Z2203,Z2819⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3296,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1152 71),Z4108,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1685 65),Z2367⟩,⟨⟨(R u6 Z650 6),Z3512,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1344 u59 59),(R Z1850 u116 116),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z830 65),Z3749,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1462,Z2048,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z991,Z4038,Z991,Z991⟩,Z1553,(R u12 Z2230 12),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3321,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨(R (R Z1215 u72 72) u120 120),Z4126,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,Z1731,(R Z2406 u45 45)⟩,⟨⟨(R u7 Z691 7),Z3572,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1374 u123 123),Z1905,(R u121 Z2531 121)⟩,⟨⟨Z875,Z3787,Z875,Z875⟩,Z1490,(R u121 Z2104 121),Z2738⟩,⟨⟨Z1037,Z4056,Z1037,Z1037⟩,Z1578,Z2252,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3198,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u6 Z1077 6),Z4077,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1622,(R u109 Z2317 109)⟩,⟨⟨(R u12 Z528 12),Z3382,(R u12 Z528 12),(R u12 Z528 12)⟩,⟨Z1263,(R (R Z4154 u56 56) u120 120),Z1263,Z1263⟩,Z1778,Z2439⟩,⟨⟨(R u12 Z746 12),Z3632,(R u12 Z746 12),(R u12 Z746 12)⟩,(R u12 Z1394 12),Z1952,Z2594⟩,⟨⟨Z926,Z3859,Z926,Z926⟩,Z1518,(R Z2167 u122 122),Z2787⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3245,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z4095,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1653 1),(R Z2353 u45 45)⟩,⟨⟨Z618,Z3446,Z618,Z618⟩,Z1306,Z1821,Z2474⟩,⟨⟨(R u1 Z795 1),Z3707,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1427 u76 76),(R u71 Z1999 71),(R Z2646 u123 123)⟩,⟨⟨(R u52 Z955 52),Z3881,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1538,(R Z2217 u123 123),Z2824⟩⟩,⟨⟨⟨Z421,Z3303,Z421,Z421⟩,⟨Z1158,Z4112,Z1158,Z1158⟩,Z1701,Z2372⟩,⟨⟨(R u70 Z664 70),Z3522,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1348 u59 59),(R (R Z1874 u5 5) u45 45),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z837 65),Z3757,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1476 u125 125),(R (R Z2063 u72 72) u120 120),Z2710⟩,⟨⟨(R Z1001 u116 116),Z4043,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1563,Z2234,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z474,Z3328,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4130,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1742 u66 66),(R u109 Z2412 109)⟩,⟨⟨(R u7 Z701 7),Z3579,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u12 Z1378 12),(R u6 Z1918 6),(R u52 Z2542 52)⟩,⟨⟨Z882,Z3805,Z882,Z882⟩,Z1494,Z2117,(R Z2747 u125 125)⟩,⟨⟨Z1045,Z4060,Z1045,Z1045⟩,Z1583,Z2260,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R Z3205 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4082,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1632,(R (R u109 Z2326 109) u125 125)⟩,⟨⟨(R u12 Z549 12),Z3388,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1275,(R (R Z4158 u56 56) u120 120),Z1275,Z1275⟩,Z1786,(R Z2456 u64 64)⟩,⟨⟨Z755,Z3642,Z755,Z755⟩,Z1405,(R u7 Z1968 7),(R u52 Z2604 52)⟩,⟨⟨Z933,Z3863,Z933,Z933⟩,Z1523,Z2185,(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z3258 u123 123) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4099,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1670 65),(R u109 Z2358 109)⟩,⟨⟨(R Z627 u69 69),Z3475,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1317 u122 122),Z1830,Z2482⟩,⟨⟨(R u1 Z806 1),Z3715,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1450,(R u71 Z2004 71),(R u52 Z2655 52)⟩,⟨⟨(R u52 Z967 52),Z3885,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1543,(R Z2222 u123 123),Z2844⟩⟩,⟨⟨⟨(R u12 Z433 12),(R Z3312 u120 120),(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R (R Z1187 u8 8) u56 56),Z4117,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,(R Z1716 u2 2),Z2387⟩,⟨⟨(R u70 Z673 70),Z3548,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1353,(R u109 Z1883 109),Z2511⟩,⟨⟨Z850,Z3762,Z850,Z850⟩,(R Z1480 u125 125),(R u57 Z2074 57),Z2724⟩,⟨⟨Z1011,Z4047,Z1011,Z1011⟩,Z1567,(R u12 Z2238 12),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u12 Z484 12),Z3337,(R u12 Z484 12),(R u12 Z484 12)⟩,⟨(R u57 Z1232 57),Z4142,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1746,Z2416⟩,⟨⟨(R u71 Z714 71),Z3596,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1382,(R u6 Z1924 6),(R u52 Z2554 52)⟩,⟨⟨(R Z892 u66 66),Z3817,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1500,(R Z2140 u58 58),(R Z2752 u125 125)⟩,⟨⟨(R Z1054 u69 69),Z4064,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1587,(R Z2271 u76 76),(R u57 Z3110 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
