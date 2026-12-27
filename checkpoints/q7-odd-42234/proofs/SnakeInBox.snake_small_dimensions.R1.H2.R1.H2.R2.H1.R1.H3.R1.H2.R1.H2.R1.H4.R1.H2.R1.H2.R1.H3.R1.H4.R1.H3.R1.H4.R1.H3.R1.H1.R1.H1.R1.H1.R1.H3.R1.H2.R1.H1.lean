import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 835589) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117051) (lf 68725987057741)) (node (node (lf 1433745) (lf 3178761) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 15033573472) (lf 1417261) (lf 1417261)) (lf 125907571876035) (lf 123710025212113)) (node (node (lf 7896026205551489900678) (lf 3359035) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827363070096) (lf 105565330604086) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 4228112411) (lf 3408231) (lf 4228112411) (lf 4228112411)) (node (lf 4094124075) (lf 131955757547606) (lf 4094124075) (lf 4094124075)) (lf 186923151433796) (lf 1080995317913600174))) (node (node (node (lf 172037) (lf 17249067199) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 11275395112) (lf 56628540203047) (lf 56628540203047)) (lf 9371806279240076607646) (lf 123709890928797)) (node (node (lf 1450129) (lf 3391763) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 98966247473176) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 8302034753247350751392)) (node (node (lf 101715631349897) (lf 3457347) (lf 101715631349897) (lf 101715631349897)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 68726792429645)) (node (node (lf 35736342749209) (lf 3506545) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504349) (lf 16644833376) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446259734) (lf 132507192107185))) (node (node (node (lf 1122313) (lf 141304358904033) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 835591) (lf 128104984289447) (lf 128104984289447)) (lf 106115691389089) (lf 69825498701911)) (node (node (lf 46732801155093) (lf 3277089) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 98967321215016) (lf 16040468655) (lf 16040468655)) (lf 1477220814650114056) (lf 127558718357668)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813337) (lf 12885737536) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 132507057823917)) (node (node (lf 123708011454617) (lf 3441023) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399665309) (lf 138554169589866) (lf 103916399665309) (lf 103916399665309)) (lf 136903762026697) (lf 9445818464107209818288))) (node (node (node (lf 1286289) (lf 9482761497348356702400) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 12080783412) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 122610245099727)) (node (node (lf 7822230220957885309060) (lf 3178801) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91880723694654925561987088) (lf 100067638165556) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443769480) (lf 132506789159081)) (node (node (lf 10805813403) (lf 3342685) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703145) (lf 139651399532616) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192777) (lf 62129856897071)) (node (node (lf 55528088969251) (lf 12482723845) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 122610245001371) (lf 141303956185305)))) (node (node (node (node (lf 1204357) (lf 141304224522429) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 16107044869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105015911309487) (lf 105181121531399715726917660)) (node (node (lf 1695879) (lf 3178765) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 1187942) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 141302345490649)) (node (node (lf 18143619751945) (lf 3309885) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387141674337476644) (lf 119858981978166) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 5436448837) (lf 62129722712165)) (node (node (lf 10805829787) (lf 3539303) (lf 10805829787) (lf 10805829787)) (node (lf 103916399583387) (lf 123159932829786) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237829) (lf 62129856946257))) (node (node (node (lf 1220741) (lf 17114718431) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 12482723847) (lf 100617059377319) (lf 100617059377319)) (lf 35738356228145) (lf 139103053717661)) (node (node (lf 1812127763) (lf 3277079) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 109961363914776) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 9445746396616225063072)) (node (node (lf 7969822186296669536392) (lf 3227973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396146674501730326) (lf 12483084346) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 8707854109071898132676) (lf 110016824868412175078228012)) (node (node (lf 53328528777241) (lf 3195259) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 128658162139236) (lf 68723839311925) (lf 68723839311925)) (lf 999917878962077846) (lf 141303419347177))) (node (node (node (lf 79791760605864921497911300) (lf 141304224751841) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 16107233392) (lf 128104447385737) (lf 128104447385737)) (lf 106115557171361) (lf 52232909938767)) (node (node (lf 117108257235091) (lf 3227943) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 109962437656616) (lf 12819226791) (lf 12819226791)) (lf 119311039013061) (lf 196819964190790)) (node (node (lf 837756402579759250) (lf 3424597) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542185) (lf 138551351017536) (lf 35737953542185) (lf 35737953542185)) (lf 14966972619) (lf 139104127590573)) (node (node (lf 8265006124671624741008) (lf 1089543) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557138605) (lf 139654083887216) (lf 106115557138605) (lf 106115557138605)) (lf 123709622395033) (lf 2040023))) (node (node (node (lf 1417349) (lf 3219847) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 12483436602) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 3375413) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 116560312827956) (lf 132503030849709) (lf 132503030849709)) (lf 12175328513094859710530) (lf 1080992018976014504)) (node (node (lf 10805813397) (lf 3408225) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280873) (lf 125358553464916) (lf 136901614280873) (lf 136901614280873)) (lf 132505178595529) (lf 61030076833839)) (node (node (lf 55528357437477) (lf 13422362629) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 120960977551514) (lf 1153058409375531192)))) (node (node (node (node (lf 1335431) (lf 140754468700348) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 16912449541) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866527) (lf 123709890977949)) (node (node (lf 927837191354318982) (lf 3293453) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 16107315312) (lf 11879686315) (lf 11879686315)) (lf 7822338331541218279556) (lf 141302345490593)) (node (node (lf 10330428900450345582600) (lf 3408193) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464596172608667668) (lf 128655075131446) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497029) (lf 68726792478821)) (node (node (lf 10671579287) (lf 3309933) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844155546) (lf 131956025983066) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960776315028) (lf 1657386792662171728))) (node (node (node (lf 73735) (lf 1153061708313116862) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 13422362631) (lf 1384489) (lf 1384489)) (lf 11806208975238779568176) (lf 9298154428528259072156)) (node (node (lf 10403111059) (lf 3473689) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 123155503644696) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 195720318328868)) (node (node (lf 10404224882845128286226) (lf 3408201) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819308727) (lf 138550948364346) (lf 12819308727) (lf 12819308727)) (lf 7449747535) (lf 132507057873069)) (node (node (lf 87046200935750735069642768) (lf 3416479) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723570810909) (lf 139653278580836) (lf 68723570810909) (lf 68723570810909)) (lf 119311441764505) (lf 132507057660081))) (node (node (node (lf 7379454313395251101828) (lf 141304224555201) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160329) (lf 16912539772) (lf 128105521160329) (lf 128105521160329)) (lf 9445602264933595480224) (lf 105785658228184424664121374)) (node (node (lf 99516339658901) (lf 3424553) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (lf 119310502109321) (lf 136905372803301)) (node (node (lf 1286173) (lf 3359063) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 119860189937736) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 2886000675) (lf 10200743941) (lf 2886000675) (lf 2886000675)) (lf 139101174472861) (lf 8265118743802991411352) (lf 1761463))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 13422960712) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 1843297)) (node (node (lf 84022336846697872777953286) (lf 3506485) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751766697) (lf 125356405981236) (lf 106114751766697) (lf 106114751766697)) (lf 129206509478091) (lf 7449976939)) (node (node (lf 14832345237) (lf 3514795) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184537) (lf 16644735060) (lf 136902151184537) (lf 136902151184537)) (lf 132506252353741) (lf 132507192090831)) (node (node (lf 95119098552483) (lf 14362001413) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 53332555817037) (lf 1024059)))) (node (node (node (node (lf 1597603) (lf 8523604031) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 1187847) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548590) (lf 139103053766861)) (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 16912621692) (lf 11879686309) (lf 11879686309)) (lf 8412670172896167501956) (lf 123709890896033)) (node (node (lf 88520954912905) (lf 3522881) (lf 88520954912905) (lf 88520954912905)) (node (lf 103366442524820) (lf 139650191573046) (lf 103366442524820) (lf 103366442524820)) (lf 14832738507) (lf 62129722662989)) (node (node (lf 14966579351) (lf 3408241) (lf 14966579351) (lf 14966579351)) (node (lf 35738222026805) (lf 125359358771296) (lf 35738222026805) (lf 35738222026805)) (lf 1761367) (lf 1657386792527724592))) (node (node (node (lf 1122439) (lf 141304359002305) (lf 1122439) (lf 1122439)) (node (lf 10920724715757726105608) (lf 14362402902) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691421881) (lf 53332690034767)) (node (node (lf 46730922074131) (lf 3195163) (lf 46730922074131) (lf 46730922074131)) (node (lf 91277957943850287122169894) (lf 131951596797976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 963883583311200390) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3539273) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552431766) (lf 117660629778496) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989319) (lf 139104127639757)) (node (node (lf 123708011454623) (lf 3539325) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187757) (lf 16912449638) (lf 106115557187757) (lf 106115557187757)) (lf 136903762043033) (lf 141303419117745))) (node (node (node (lf 368645) (lf 141303419248833) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 10201735192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 123710025195679)) (node (node (lf 6641530511650192507012) (lf 3162411) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605737) (lf 131952670539816) (lf 35737416605737) (lf 35737416605737)) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 6241394717) (lf 3490135) (lf 6241394717) (lf 6241394717)) (node (lf 136902151184567) (lf 128656283091016) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192783) (lf 62129856929895)) (node (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 12765570287955624935450) (lf 17249018041))) (node (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 14362484822) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926090784102505085681668) (lf 1585320401457348688)) (node (node (lf 118209782161559) (lf 3424567) (lf 118209782161559) (lf 118209782161559)) (node (lf 7084346957107568115856) (lf 16644472884) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 130307900137643)) (node (node (lf 2214846487) (lf 3457381) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405433594008) (lf 123159664394326) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8855446076609906966672) (lf 140203773485263)) (node (node (lf 125905692565667) (lf 15033171973) (lf 125905692565667) (lf 125905692565667)) (lf 96114251527134608856825886) (lf 68725718605909) (lf 876635))))) (node (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 1089638) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 68725987057693)) (node (node (lf 1695889) (lf 3211529) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 15301640209) (lf 3020251173) (lf 3020251173)) (lf 117111747289283) (lf 141302345490653)) (node (node (lf 7896026205551422750854) (lf 3473723) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 129758144315562)) (node (node (lf 4228112407) (lf 3424615) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455803985946) (lf 16644751446) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 186923151433748) (lf 1144046262788145326))) (node (node (node (lf 303109) (lf 141304358887647) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 12080021511) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1581121) (lf 139103322218701)) (node (node (lf 1712273) (lf 3424531) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 100065759117336) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 9445746397716005191840)) (node (node (lf 6789122479188201341064) (lf 3490115) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339772698647) (lf 119859250413626) (lf 31339772698647) (lf 31339772698647)) (lf 14832738501) (lf 68726792429613)) (node (node (lf 53328528793625) (lf 3252619) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860085) (lf 138553498501216) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755446259734) (lf 141303419363561))) (node (node (node (lf 40134926082057) (lf 141304358904001) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 1106022) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 53332690001951)) (node (node (lf 46732801187861) (lf 3391779) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 100066832859176) (lf 11745452199) (lf 11745452199)) (lf 1477224663142154248) (lf 129757741613220)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558569) (lf 128655746220096) (lf 35737953558569) (lf 35737953558569)) (lf 14966989007) (lf 139104396091597)) (node (node (lf 7084274890716363292816) (lf 3473791) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100906021045) (lf 139653681234026) (lf 139100906021045) (lf 139100906021045)) (lf 119311307448473) (lf 9445818464106941382832))) (node (node (node (lf 1417361) (lf 3162371) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 12214255633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 140202699612375)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 102266661453876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443753096) (lf 136904835670185)) (node (node (lf 10537361557) (lf 3162463) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703129) (lf 117661971955796) (lf 106115288703129) (lf 106115288703129)) (lf 101553310987325458780586000) (lf 69826572574799)) (node (node (lf 29140078338083) (lf 12483338298) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244535) (lf 122060556427466) (lf 141303956185273)))) (node (node (node (node (lf 1335429) (lf 139104127525053) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 16107217008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309471) (lf 123709890978005)) (node (node (lf 1433759) (lf 3195149) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 15704342545) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 123710025179297)) (node (node (lf 10330428900450345598996) (lf 3277119) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1387141674337476628) (lf 123157516910646) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6241787981) (lf 68727060930667)) (node (node (lf 10805829783) (lf 3391851) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 125358956118106) (lf 105015911211163) (lf 105015911211163)) (lf 119311307415701) (lf 62129856946225))) (node (node (node (lf 1351813) (lf 17114718399) (lf 1351813) (lf 1351813)) (node (lf 819747502366670982) (lf 12483354682) (lf 819747502366670982) (lf 819747502366670982)) (lf 35738356162593) (lf 9298167940976811344076)) (node (node (lf 1234000593027235859) (lf 3375385) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4228259887) (lf 116558433779736) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579666835849238) (lf 128655343566906) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1695823) (lf 132507057873125)) (node (node (lf 53330676293661) (lf 3219847) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311917) (lf 131956697071716) (lf 68723839311917) (lf 68723839311917)) (lf 123709622509781) (lf 132507057856721))) (node (node (node (lf 110512261243017) (lf 141304224751809) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 2031623) (lf 101716705222793) (lf 101716705222793)) (lf 7121298999747529801888) (lf 69825364451415)) (node (node (lf 99516339626131) (lf 3309863) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 116559507521576) (lf 16040452263) (lf 16040452263)) (lf 128107132035269) (lf 196819964190758)) (node (node (lf 981871590655615122) (lf 3473749) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953542169) (lf 139650862661696) (lf 35737953542169) (lf 35737953542169)) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 1335331) (lf 1187845) (lf 1335331) (lf 1335331)) (node (lf 106115557138589) (lf 16913465468) (lf 106115557138589) (lf 106115557138589)) (lf 136904298930329) (lf 2039991))) (node (node (node (lf 1679493) (lf 3227907) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 12885426193) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 8265145767599913156766)) (node (node (lf 47830836371475) (lf 3391797) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751783081) (lf 117659824472116) (lf 106114751783081) (lf 106114751783081)) (lf 12175328519692063703115) (lf 1117020815994978472)) (node (node (lf 12684894365) (lf 3440993) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280857) (lf 14227914836) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 55528894308389) (lf 13422862408) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211759) (lf 122060489179290) (lf 1040509)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 16912523388) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833775) (lf 121510733455565)) (node (node (lf 1187857) (lf 3326221) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 2031633) (lf 11611234469) (lf 11611234469)) (lf 8412634141899923931268) (lf 123709890961617)) (node (node (lf 101715094462601) (lf 3440961) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916265447573) (lf 131953610063926) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 59930565189709)) (node (node (lf 12819095707) (lf 3342701) (lf 12819095707) (lf 12819095707)) (node (lf 103366643761306) (lf 16644784218) (lf 103366643761306) (lf 103366643761306)) (lf 118761551593620) (lf 1657386792662171696))) (node (node (node (lf 188423) (lf 141304359002361) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 13422878792) (lf 26940786663433) (lf 26940786663433)) (lf 11806208975238779568160) (lf 9298167940976408625308)) (node (node (lf 84672462880915) (lf 3490073) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 125354526933016) (lf 4228243495) (lf 4228243495)) (lf 927851487757353094) (lf 195719848296484)) (node (node (lf 10404368998033204142098) (lf 3424585) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015642742935) (lf 139650460008506) (lf 105015642742935) (lf 105015642742935)) (lf 5302214727) (lf 139104127639781)) (node (node (lf 123705863954589) (lf 3441021) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 15704342630) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 136904298930391) (lf 141303419314385))) (node (node (node (lf 237585) (lf 141303956250849) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 17046683655) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 123710025195735)) (node (node (lf 117108525703317) (lf 3457321) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622121) (lf 125355600674856) (lf 35737416622121) (lf 35737416622121)) (lf 128106595131529) (lf 132506789388489)) (node (node (lf 2214830107) (lf 3408215) (lf 2214830107) (lf 2214830107)) (node (lf 101717107974313) (lf 123158724870216) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 1306066984232058915) (lf 10201636888) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139100905971885) (lf 9150593986187843240088) (lf 139654621479094))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 14227767313) (lf 129204361715875) (lf 129204361715875)) (lf 55530505183301) (lf 53332690051153)) (node (node (lf 84023517438318590189256710) (lf 3522869) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833321) (lf 12080431156) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 13355938164705535279146)) (node (node (lf 14832607389) (lf 3375461) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 138552693194836) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 99517145063587) (lf 14362386518) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956063) (lf 68725987057755) (lf 1040491)))) (node (node (node (node (lf 873787397950718084) (lf 1720444884026638398) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724199971) (lf 1105937) (lf 30239724199971) (lf 30239724199971)) (lf 9371810785588751548574) (lf 139103053766813)) (node (node (lf 663569) (lf 3260687) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 17046683665) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 123709622460577)) (node (node (lf 101715631349909) (lf 3547567) (lf 101715631349909) (lf 101715631349909)) (node (lf 101167217803412) (lf 105565599039546) (lf 101167217803412) (lf 101167217803412)) (lf 15906480331) (lf 62129722662957)) (node (node (lf 14966841503) (lf 3441009) (lf 14966841503) (lf 14966841503)) (node (lf 35738222026797) (lf 15033221216) (lf 35738222026797) (lf 35738222026797)) (lf 188022797295686) (lf 132507192107241))) (node (node (node (lf 1237127) (lf 141304358969585) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145800) (lf 14630838362) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691421857) (lf 69825498701915)) (node (node (lf 46732801122323) (lf 3277083) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 16644243480) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 119859653066816) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 139104127639725)) (node (node (lf 106113677893785) (lf 3359103) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187741) (lf 17046683750) (lf 106115557187741) (lf 106115557187741)) (lf 123709622493385) (lf 9445818464107210014928))) (node (node (node (lf 630813) (lf 9482770506747171569856) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 11274616849) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 123710025162959)) (node (node (lf 7822122132367603810436) (lf 3195179) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 16644374568) (lf 62125695672361) (lf 62125695672361)) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 4093878293) (lf 3539287) (lf 4093878293) (lf 4093878293)) (node (lf 101717107875993) (lf 131954818023496) (lf 101717107875993) (lf 101717107875993)) (lf 53331750395977) (lf 69826572574827)) (node (node (lf 93469629776035) (lf 12080685108) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697948) (lf 122610379350219) (lf 16712016089))) (node (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 14630469649) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926681079912863791333380) (lf 1585320401457348640)) (node (node (lf 118208171532435) (lf 3473719) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855234388183685070992) (lf 138550545711156) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509461699) (lf 131407411765419)) (node (node (lf 4228128799) (lf 3506533) (lf 4228128799) (lf 4228128799)) (node (lf 9150418326558640242840) (lf 125358687682646) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8855446076609772716176) (lf 140203773485231)) (node (node (lf 125906229436579) (lf 15033475168) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405495) (lf 53332555767885) (lf 876603))))) (node (node (node (node (node (lf 548899) (lf 141304224653533) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117039) (lf 68725718556749)) (node (node (lf 1302663) (lf 3227913) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 15302008932) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 123710025212065)) (node (node (lf 1253401) (lf 3178813) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 116560447045686) (lf 31339638464533) (lf 31339638464533)) (lf 1679437) (lf 130857655943338)) (node (node (lf 6375596055) (lf 3457383) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559979) (lf 138552827412566) (lf 105016045559979) (lf 105016045559979)) (lf 186922681532436) (lf 1144045712696787118))) (node (node (node (lf 565253) (lf 141304358887615) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 12080701492) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260913) (lf 139103322218653)) (node (node (lf 1204243) (lf 3522835) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 102264782405656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 9445746397716005126304)) (node (node (lf 7969714099905612644488) (lf 3178821) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396149973103861798) (lf 123157785346106) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 53330676293663) (lf 3449251) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 139653010145376) (lf 35738221977645) (lf 35738221977645)) (lf 14967054551) (lf 132507192074449))) (node (node (node (lf 79790579942186610048679940) (lf 141304358772929) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222821) (lf 15704580202) (lf 101716705222821) (lf 101716705222821)) (lf 106115691323553) (lf 69825498701903)) (node (node (lf 86321931657363) (lf 3522851) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 102265856147496) (lf 12819226795) (lf 12819226795)) (lf 1477224663142137864) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 3375445) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (lf 16040730831) (lf 139104396091565)) (node (node (lf 8264866511433774596240) (lf 3506559) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100906021037) (lf 16644964464) (lf 139100906021037) (lf 139100906021037)) (lf 136903762026649) (lf 9445818463007429755056))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (node (lf 10994736881380318609451) (lf 12215001142) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 111063963566275) (lf 122610245099679)) (node (node (lf 47830433718291) (lf 3244337) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318524526761) (lf 105565196386356) (lf 97318524526761) (lf 97318524526761)) (lf 1663051) (lf 1117024664621449416)) (node (node (lf 12684861595) (lf 3318163) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184565) (lf 119860995244116) (lf 136902151184565) (lf 136902151184565)) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 55528894275619) (lf 12885426181) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244527) (lf 122060556427418) (lf 141303956054201)))) (node (node (node (node (lf 1597573) (lf 140754468831452) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 2031621) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866551) (lf 123709890977997)) (node (node (lf 1695903) (lf 3244301) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 15704662122) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 141302345490641)) (node (node (lf 10330428896601853558792) (lf 3350935) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1387139475112755220) (lf 125356540198966) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7315529805) (lf 62129722712141)) (node (node (lf 12819112095) (lf 3441003) (lf 12819112095) (lf 12819112095)) (node (lf 104466222637226) (lf 14630568026) (lf 104466222637226) (lf 104466222637226)) (lf 121510330671253) (lf 62129856716849))) (node (node (node (lf 1613957) (lf 17114587327) (lf 1613957) (lf 1613957)) (node (lf 819750800968704134) (lf 12885426183) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738221944865) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 3408153) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 117657945423896) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 59930162274341)) (node (node (lf 7969822190145161560200) (lf 3227975) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015777091751) (lf 131953878499386) (lf 105015777091751) (lf 105015777091751)) (lf 5436465223) (lf 139104396091627)) (node (node (lf 53330676293657) (lf 3309947) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311901) (lf 16644866148) (lf 68723839311901) (lf 68723839311901)) (lf 119311441764553) (lf 132507057856689))) (node (node (node (lf 6198790635083801870468) (lf 141304224686305) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521225897) (lf 2031751) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545776) (lf 69825364418639)) (node (node (lf 117108525670547) (lf 3375401) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 117659019165736) (lf 16040583343) (lf 16040583343)) (lf 114912455598217) (lf 196819494158374)) (node (node (lf 981886983952629915) (lf 3490133) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339638497305) (lf 116561655005256) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 2617548835) (lf 1089553) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472885) (lf 17047683198) (lf 139101174472885) (lf 139101174472885)) (lf 136903761928345) (lf 2089175))) (node (node (node (lf 1417373) (lf 3260675) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 12886089792) (lf 129204227498147) (lf 129204227498147)) (lf 46734412128323) (lf 9371954918370892693662)) (node (node (lf 47832446984211) (lf 3424565) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030849705) (lf 119858847760436) (lf 132503030849705) (lf 132503030849705)) (lf 113813212455107) (lf 1117024664621220008)) (node (node (lf 14832378013) (lf 3473761) (lf 14832378013) (lf 14832378013)) (node (lf 106115288604825) (lf 128657088397396) (lf 106115288604825) (lf 106115288604825)) (lf 123709085556937) (lf 69826438291503)) (node (node (lf 55528894341157) (lf 14227767301) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 1810525) (lf 1024107)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 17046683653) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833759) (lf 139103053766869)) (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 2031761) (lf 12684992683) (lf 12684992683)) (lf 8412670170696942895236) (lf 141302345474265)) (node (node (lf 119307280507017) (lf 3473729) (lf 119307280507017) (lf 119307280507017)) (node (lf 103915996881045) (lf 16644489270) (lf 103915996881045) (lf 103915996881045)) (lf 14027432139) (lf 59930565189677)) (node (node (lf 14966579355) (lf 3285391) (lf 14966579355) (lf 14966579355)) (node (lf 104466155389082) (lf 138553095848026) (lf 104466155389082) (lf 104466155389082)) (lf 120960574849172) (lf 13577312605488510795824))) (node (node (node (lf 319495) (lf 141304359002353) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 14228185172) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238511067168) (lf 1826911)) (node (node (lf 1220629) (lf 3522841) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 10201382936) (lf 7449468967) (lf 7449468967)) (lf 963880284776317062) (lf 1603340847750348836)) (node (node (lf 10404369013426501156891) (lf 3457353) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819292327) (lf 109964048269376) (lf 12819292327) (lf 12819292327)) (lf 6375989323) (lf 130307900350669)) (node (node (lf 106113677910169) (lf 3473789) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714816837451367415836) (lf 16107044966) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 136903762043081) (lf 141303419314353))) (node (node (node (lf 368657) (lf 141303956250817) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 17046757502) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 123710025195727)) (node (node (lf 117110136316053) (lf 3506473) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 11275124776) (lf 62125695688745) (lf 62125695688745)) (lf 128107668971721) (lf 132506789388457)) (node (node (lf 2214830101) (lf 3424599) (lf 2214830101) (lf 2214830101)) (node (lf 136901614297269) (lf 125357748158536) (lf 136901614297269) (lf 136901614297269)) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 9150593986187843141784) (lf 17249018089))) (node (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 14228267092) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 53332689952801)) (node (node (lf 87421443301523) (lf 3359031) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607917) (lf 128654940913716) (lf 132504104607917) (lf 132504104607917)) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 8117414157133615939732) (lf 3391845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7084382990303170461848) (lf 139652204838996) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8265082710607389065360) (lf 140203907735759)) (node (node (lf 125905424130211) (lf 14630469637) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705591) (lf 53332555816989) (lf 1040475)))) (node (node (node (node (lf 1089541) (lf 17249067247) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 1187975) (lf 56628003266595) (lf 56628003266595)) (lf 9371810785588751483038) (lf 123709890928845)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 17046839422) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 141302345375905)) (node (node (lf 101715094446217) (lf 3391811) (lf 101715094446217) (lf 101715094446217)) (node (lf 103366241058964) (lf 109963645616186) (lf 103366241058964) (lf 103366241058964)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 8191210140627843104918) (lf 3457393) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026781) (lf 128657893703776) (lf 35738222026781) (lf 35738222026781)) (lf 188022797295638) (lf 141303419363565))) (node (node (node (lf 1368199) (lf 141304358969569) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218129416) (lf 15033491552) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197744829) (lf 53332690034719)) (node (node (lf 29139004497941) (lf 3178785) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 138548666662936) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 129757943210180)) (node (node (lf 120407060603027) (lf 3195211) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558581) (lf 123158187999296) (lf 35737953558581) (lf 35737953558581)) (lf 7449862223) (lf 139104396091621)) (node (node (lf 123705863938201) (lf 3383707) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472891) (lf 131957099724906) (lf 139101174472891) (lf 139101174472891)) (lf 136904298930389) (lf 9445818464107210014896))) (node (node (node (lf 630829) (lf 9482770506746634698944) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 11275477032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1450199766641705027) (lf 140202833862871)) (node (node (lf 7822230218758660702340) (lf 3309867) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 138549740404776) (lf 62126769446957) (lf 62126769446957)) (lf 8560226109437932765320) (lf 136905372803273)) (node (node (lf 6241361941) (lf 3359067) (lf 6241361941) (lf 6241361941)) (node (lf 136901614297257) (lf 16644636744) (lf 136901614297257) (lf 136901614297257)) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 1351717) (lf 12214255621) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 122610379350171) (lf 16712016057))) (node (node (node (lf 9961593105864873607174) (lf 3547567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 14630920282) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 112713432342723) (lf 1585320401457250336)) (node (node (lf 6715326495144419672198) (lf 3506487) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497320592) (lf 139650057355316) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314800843) (lf 130857723322570)) (node (node (lf 6375612447) (lf 3539301) (lf 6375612447) (lf 6375612447)) (node (lf 9150449853405433495704) (lf 14362132566) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1744981) (lf 1144046262788374734)) (node (node (lf 99517413531813) (lf 15301640197) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 68725987057749) (lf 745531))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304224653501) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117023) (lf 68725718556701)) (node (node (lf 1433735) (lf 3326217) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 835601) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 123710025179345)) (node (node (lf 18143619768341) (lf 3277117) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661720085) (lf 117659958689846) (lf 33538661720085) (lf 33538661720085)) (lf 5167996997) (lf 1941613)) (node (node (lf 6375858207) (lf 3506535) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559963) (lf 139652339056726) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456545656852) (lf 1974385))) (node (node (node (lf 1122437) (lf 141304358756543) (lf 1122437) (lf 1122437)) (node (lf 100616656707747) (lf 12214919222) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260897) (lf 139103053717709)) (node (node (lf 1543675923) (lf 3227927) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (lf 47834057990211) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576596) (lf 3195205) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396149973103861782) (lf 125356808634426) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906611405) (lf 110016824881924623630434348)) (node (node (lf 35736342732825) (lf 3187075) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 15301656676) (lf 35738221977629) (lf 35738221977629)) (lf 122609976533143) (lf 132507192074417))) (node (node (node (lf 79791760533807327459983364) (lf 141304224751857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 16107044871) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744817) (lf 69825498701855)) (node (node (lf 99516071190675) (lf 3326245) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 105564391079976) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 61029808136231)) (node (node (lf 120409073868947) (lf 3391829) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772715033) (lf 16644571200) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 139104127590605)) (node (node (lf 8265006124671624773776) (lf 3539327) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100906021021) (lf 138554572243056) (lf 139100906021021) (lf 139100906021021)) (lf 136904298930377) (lf 2089209))) (node (node (node (lf 1286277) (lf 3195139) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 12482723857) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 3309873) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783085) (lf 109963242962996) (lf 106114751783085) (lf 106114751783085)) (lf 12175256455500821782594) (lf 1117024664621449384)) (node (node (lf 14832345243) (lf 3375457) (lf 14832345243) (lf 14832345243)) (node (lf 101716973658265) (lf 123159530176596) (lf 101716973658265) (lf 101716973658265)) (lf 123709085573321) (lf 69826438324327)) (node (node (lf 29140078370853) (lf 12885991488) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 999920078253801626) (lf 136904835801273)))) (node (node (node (node (lf 1204359) (lf 140754468831420) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 2031749) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 139103322218715)) (node (node (lf 1695919) (lf 3260685) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 16107044881) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 123710025113761)) (node (node (lf 10330428900450345598984) (lf 3375425) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1387141674136010772) (lf 12214648886) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6241755205) (lf 62129722712109)) (node (node (lf 14966595743) (lf 3506539) (lf 14966595743) (lf 14966595743)) (node (lf 104466222637210) (lf 128657491050586) (lf 104466222637210) (lf 104466222637210)) (lf 120960776315076) (lf 62129722499121))) (node (node (node (lf 1105927) (lf 140203773386943) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 12886007872) (lf 819750800901554310) (lf 819750800901554310)) (lf 96716463925156082222497824) (lf 9298167940976811344028)) (node (node (lf 10403094675) (lf 3424537) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 119856968712216) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 195720318328900)) (node (node (lf 1269787) (lf 3375433) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 16644522042) (lf 105015777091735) (lf 105015777091735)) (lf 6376005711) (lf 132507057873101)) (node (node (lf 87045020344130017658339344) (lf 3391869) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723570810925) (lf 138553766936676) (lf 68723570810925) (lf 68723570810925)) (lf 136903762043093) (lf 141303419347153))) (node (node (node (lf 7379382255801213173892) (lf 141304224686273) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289417) (lf 16912449543) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933595545760) (lf 69825364418591)) (node (node (lf 117110136283283) (lf 3408169) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 119858042454056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906181) (lf 1612349146650951718)) (node (node (lf 981886983818403986) (lf 3539285) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953443865) (lf 117661166649416) (lf 35737953443865) (lf 35737953443865)) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 2885984291) (lf 1187973) (lf 2885984291) (lf 2885984291)) (node (lf 139101174472877) (lf 139654889193596) (lf 139101174472877) (lf 139101174472877)) (lf 9150593986187843240136) (lf 2089143))) (node (node (node (lf 1679517) (lf 3293443) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 13422362641) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 9371950412022486253726)) (node (node (lf 47832447049751) (lf 3473717) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607919) (lf 123157382692916) (lf 132504104607919) (lf 132504104607919)) (lf 120410416455883) (lf 1925227)) (node (node (lf 12684861589) (lf 3490145) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184553) (lf 131955623329876) (lf 136902151184553) (lf 136902151184553)) (lf 132505178579145) (lf 140203907735787)) (node (node (lf 88255274378863047984037892) (lf 14228168788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956087) (lf 53332555817045) (lf 1024091)))) (node (node (node (node (lf 1597587) (lf 2089087) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 17046741118) (lf 56628003282983) (lf 56628003282983)) (lf 7084410014100092207262) (lf 121510733455517)) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 16912449553) (lf 15906218155) (lf 15906218155)) (lf 8412670172895966150788) (lf 141302345474257)) (node (node (lf 119309428007063) (lf 3506497) (lf 119309428007063) (lf 119309428007063)) (node (lf 103366442524836) (lf 138550679928886) (lf 103366442524836) (lf 103366442524836)) (lf 13758980293) (lf 68727060930661)) (node (node (lf 12819095703) (lf 3375473) (lf 12819095703) (lf 12819095703)) (node (lf 1548349) (lf 139652607492186) (lf 1548349) (lf 1548349)) (lf 990910679573102740) (lf 1657386792661942320))) (node (node (node (lf 581639) (lf 141304359002337) (lf 581639) (lf 581639)) (node (lf 10920724719606218145828) (lf 14362001415) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806208974138999439392) (lf 53332690034775)) (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 128653061865496) (lf 7449600047) (lf 7449600047)) (lf 963883583378350214) (lf 130307766132933)) (node (node (lf 102815008792731) (lf 3490121) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292311) (lf 116561118134336) (lf 12819292311) (lf 12819292311)) (lf 7449731147) (lf 130307900350637)) (node (node (lf 123705863954585) (lf 3506557) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187765) (lf 2031718) (lf 106115557187765) (lf 106115557187765)) (lf 119311441666201) (lf 132506789224625))) (node (node (node (lf 630801) (lf 141303956119745) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 10200743953) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 140202833862875)) (node (node (lf 117110136348821) (lf 3522857) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446959) (lf 128654135607336) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013001) (lf 136904835899593)) (node (node (lf 4093911069) (lf 3473751) (lf 4093911069) (lf 4093911069)) (node (lf 106115288719513) (lf 13422608456) (lf 106115288719513) (lf 106115288719513)) (lf 53331750412361) (lf 1957999)) (node (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 1794139) (lf 17249018073))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 14362001425) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 53332555735073)) (node (node (lf 100615985504407) (lf 3408183) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607913) (lf 131953475846196) (lf 132504104607913) (lf 132504104607913)) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 1302559) (lf 3424613) (lf 1302559) (lf 1302559)) (node (lf 9150449853405433594024) (lf 119861129461846) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 99517413499043) (lf 14630821978) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 51133398294605) (lf 1040443)))) (node (node (node (node (lf 73733) (lf 17249067231) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 10201653272) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588483047582) (lf 139103322218709)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 92369177608216) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 9445746397716005191888)) (node (node (lf 119309428007061) (lf 3424579) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163456660) (lf 116560715481146) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832771277) (lf 68727060930605)) (node (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 131956428636256) (lf 68723839311931) (lf 68723839311931)) (lf 188022327394326) (lf 132507192107217))) (node (node (node (lf 1630343) (lf 141304358969537) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 15301927012) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 53332690001999)) (node (node (lf 46731190542357) (lf 3211553) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 139648178307096) (lf 12819243183) (lf 12819243183)) (lf 1477224663142154308) (lf 129757943210148)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813353) (lf 125357211287616) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 132507057823949)) (node (node (lf 123708011454621) (lf 3408255) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665325) (lf 16644915306) (lf 103916399665325) (lf 103916399665325)) (lf 123709622493337) (lf 8892402629997261095088))) (node (node (node (lf 9887797121271134814212) (lf 9482770504547611443392) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 123710025162911)) (node (node (lf 7822230220957683957892) (lf 3457327) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 139649252048936) (lf 62126769446953) (lf 62126769446953)) (lf 8560262138234951729288) (lf 136905372803241)) (node (node (lf 6241624093) (lf 3391835) (lf 6241624093) (lf 6241624093)) (node (lf 136901614297241) (lf 138551887888456) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192781) (lf 62129856897103)) (node (node (lf 29139809902627) (lf 12214902838) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808193998979228) (lf 121510733373595) (lf 16711884985))) (node (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 15033171985) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111478853827) (lf 1585320401323032608)) (node (node (lf 7896026202252887867526) (lf 3522871) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855301943827497287824) (lf 102266795671606) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314768067) (lf 130857723322538)) (node (node (lf 2080595991) (lf 3359079) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 128657222615126) (lf 1531963) (lf 1531963)) (lf 51132995510293) (lf 1144046262788374702)) (node (node (lf 125905692598437) (lf 15301910628) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 53332555767837) (lf 13946306041454304903226))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28444fa8a0507860c6418b80d103fa2f940398619102931265068cd713a2008c0108c490f961f243e389dd13e2280450a87f70fd61fcc4f08a11140a32544ec830d11d223bc478887f10f221ec4bf8979129a32e464487e919c233545048cbf13d132261b8837313ca32244ea4c95939600741b583c318cb2044407831902e22f92624ca0d19ae274401280230042318c4f28c6513f21f2c3e487c70fae1f644ee89f1140228543f583ef0c8228444238a090eba206c4dd887f11d2251418689d91892325267ac87f12a2166a66ac6d719a9322610c83ef191132e62e28cb88f2b1c1c3ca4cf39362233a678c9bd12e533be62b859a99db26944aa4ceb97fa166a674c9bd12a131264e5801d01aa312418c8ce7853e0c6a672c2df0479338e625897299c31b4466a4cd799ae2832485c89b132a242a66fc4a50d9133762c6831c92c7269c4b1489f876e0c5a439c07d10e6227a66bccd701d21f2c4ee478d903610d43c6867c99b7158433e4cd992fe26f44974cd78f9227c266accc513f9334e4a389b112d133461e18814999f051c1ca4ccd8e7e01ca665c3cd1021235e43e88d691a326944684cc998f23112663c8f510fe233411c4cc5804a008c3594cc38e7e1f12660c743195521de43b88ec997f129465ec75d0d9132ee25286cc9973322c4f64cb78eba1b2a65ac975119d32ce633896699630b240484caf995a2442482c905076532b64d888ea92eb26c44ba4cab8e8a01ca654c32517e22332459c9711165329e244858e994b23d44de890e916f269c45b4ca38336107a45cc9ab117132861de838e993f1c5c3584c9d87860e3a64dcc050d99326660286ca992f123c0394c958b0a27b2469c87911a5324e33084fd0bd53246241858e991f1d240394c8d8c4e20324d7c9b1135d322e01280210b0932260118021061a0c94643cbf111d132164ba86cb10ea2602641c4ff0bd5320630585e491e721f44794c7f86de0bdc12d4c7d879e01ca63dc87b129931e62c28c7792f2267c4a54c63907e212c6314c75861a31ce4a68c7192e223c2637c93118db26c44a34c6b8d6631a661288ee98cf26f44dd4c65907a2124631ca150fd62842464c9a31191240643f890098c320e44064c5f891a138a62ec87b126d316e399880e98b312ac2cd853d0d91315e4aa89a5138124b64d1892c8c931924255859a98ab126c3644c53879a1152628c3a30611313e19f8219061a1b34626c8e9189726f44bf4c498b22164c18c8173188f148c0394c4588ea1aca61ac5191869310e36086bf0a4a1d040394c4184ee1c1261fc51b052e01ca61ec51b0bd130ee19e82df043207ac3658c39846e25fc4de88cc986f178c61ac51b101930ce133839097df119c2c04be797ce2e743f98bee986303bc0768bd8983b23ec602c99f13092ffe1c585ea97cf2fbc60e8ba317ce301413a827704de2a0451e89fb0fea2ffc5c484ff09fa13dc00d809100e6051c30d8c2c983b2f9c602827504ee09bc5408a3d13f61fac3f78ba5171213fc27e84f7003602440398c1d028e1044617c173071d30b61c78c2b8336179260ecbe7180a09d413b8a81147a27ec3f587ef174a2e2427f8c1d003630a60a385e4984f0ffc1c74c2590f225e2611c0e9064d307e23a8580982f08641924ab19562303e07480c10b3a160c5fecc1712a12f9e602827504de2a0451e89fb181e2f9c5d287eb0fea2e8c5c48145027e02445f280730dfa18642a885e297cf303c602827504de2a0451e89fb17ce2e8c3f78b89028a04fc60e8bfd00e6178c609c5270df92f9e6098be7181e304c54089fb02ce2f9460f8c21903a203a60fca8113f6059c5f286fc981f303c2f58c02981f304c602827504de303c5c487f5174a20b41c74c0f950228f44fd85e9183a2e943f58ba3181e186c0394c1d8cd2199c0484c1398262fba60dc87511d60c2a60cc0bb0b05305e43f8944982b1b0c35e86d904092fa643f8be897e7001c0f68bf2982730141c4826f150227ec3f587f517462e241e38073181f18642f44c098c3201ca602cc05072628f45408c09174a303c5fe87050dfe30144fd8c0d17461fbc5c484fd012230462078394981f30245d28c0508220e52606c3c717c930266028a8113f61fac5d18c0907262ffe3f58ba3078e2ffa604c70317ca0f1c1c94c05950228f44fd8c0502ca300c0a28c0717fa2e943f58bff17462f943814c078dfe1c14151851b00e5301654089fb180e051c09d8b89071a1fbc6028ba317ca1bfa603cba113f628f4540838d0326301437f87050a36301c00d8c09027e13f403980910542302e16481da98132e240a587f50fde059c5d28ba310662042603ca81147a13fc27d8b8901221fd42078ba4980b064c5408a3d13f60b3404887790a962e9438187eb0fea2e8c5c4813f17c9300e5c48c018fea2fbe5f78ba497ff2a044fd87eb0fea2e8c5c483c509ee01ca5fec77b0ef2024244bc8971117017c434c86911152fee3ac86ca97f3219405d886390c6001a5fbc4ff0e052fd60038bf380be218c4d3888897e326f447a4bef8f8e2e825f6c29707192fae43f84a517d325fc3644be7902220cc5d04be58e761ce40394be389fa2f8633385e297bf0edc1c74bdd895e2f6e27c846497b3087c1108bd7800e01f443389ab112d2f5644b807c90ef21dc4d94bd388c21bf25e8c0d50b25) (ReplayFast.packedGroup 6 0x20c0328a9d0f06190468d8809100a1f846aa89c11376343c4d289bd08ce2f4c248894912aa259c2c385cd0b3a19ec0838a589aab2a246b78a910eba379470d860f150238443208dbb0bbe1bf268dca891ade2a4454e875d1bca386c3078a811c2219042f6861514ea360c5368c531aaa346c5304d839c22386c6f2861514ea17b43078a811ade360c5308e231a3727044dd89a5137a25244b38d1b12ee29c2711ce111512386c6f2860f150235bc54e864115221d747114d839c222a2470d8de50c2a29d454e8d6f0c1e2a043208a910eba17b46c18e2390360fbc6b14d83813e02744e089bb134a26f44a4895512ce160c2ce867b1b0602d408380e302462962710c1070b0535be3e38de51c36185453a8df9150a211c708860f15022a242f68a9d1ade190436e8d9314e1387e36e8e069c3b0b7c3cc4e1b953238663f58d9c9c2f1b5c27184e1090212e25f5cbeb1289343e051809d138226ec4d289bd12aa259c2cd8dab0936343a62fc5c118bd38564d2894892ef2a4454e86411b55251e4d28976915f26944574937928e24da709c7c914f138466db8a78926726944994e0f8ece36b2706c7f714d123fe48d88fe9a2f1c5c68b4e0b8eb22a32704cc0512ad381e051809d143a020c27084e308fe12e26dcc0a301421d5c3b387c10e5a2a326cec7c7153935be05180a10102020c6dc8d9d0f89355e050809f07c2355c6b784529aaf028404f8d5698bf1b5c051809d18bd38164cf899c9c071294700c561097d37fe3ea880e9bfb18dc6cb4dfb9ba2166a6fcc73d014602844238c718da21f124a6c94d18e20c2a6fbc0e9068a36041f78d95064d379653e8d6b1bc9314e050809f06ca314a6fac3271be72fc44a24df1872e203a6f7c32718620c9244cc89900f937b607484a50b3d37ae2528de98b36255c4cf89850d91379e39e8d649bcb1fd454e4cb3996619ea6f1c67f12df25c44b74d67802e051c6b34de18e121ac26efc47f0dc9377638b86ae9bb7038c2d04dd9843212942cd8c9b9936255a6ebc7070d7d375641486fc9ba7038c2ce4dd199d2259a6e7c9bd132d373606a812c9b97235c11e4dc9935e25a26e3ca8d1b8b1d643644d73893635ca6dfc0b51b7d370e067831c9b830ddc06a837c9b7f119c2c94cf183d61ac243cc98510f223ec19248f5843207ac19286b119e223d26aac0a1013e206c1f087f71aa936f64238a949b77206c3fb83e1071e29a26dcc0a301421f0c40287be9b1b36346dbc7c9152936d63c186fc90ff028c04e8065139e136c27084671b5e1b5c4bf8a85092e21fc5e989731b671c1c3574d8386d60d946c18a589b6303041864daf8dc629746d6c2190d9536ae2b086789b5327046d3c9a511f136963658da3938236864d289829b3f07ac1848c691889367639687849b371d745444d99843e1b2a6cbc4a512a315842cd895110fe259c33c4d9592b2251e4b888fc822f047c08b80b290eb21d44a34d93894a11d46c8c59b17fa16026c6cd8d1529363e3f58a9c9b1b020c03f87c7153a19b4337860f1b171fac54c4ceb99d6160a6c4c1eb0d65361e07481ad0b3a36164a8887f12ce19ea6c1ca6d035a19ea43dc87b12b216726c0c0e90b3935fe4a280e910fe25442ce4d7181d203042ce8d71061535f63e38d1c9af70b7c3c94d798cae1a926bbc5611aeb18dc33c4d738eae1b226b8cce911d135be1ac8a648347068c33e4d6d9a3a35ae3e38a949ad3183c40849198b0624644a54d1d9a3a2a326b3c5030bd5359641a880e92f320d4406491990f225e4358487d90fa24626b1c7cb14c935864dd887f12e61ac26afc7670d913576050809f010201fc22987cb0f8e10826adc5610f2135662b087989aaf0f841fa8d5588a20ef45344d538ece1b2a6a8c0d50639353e0748d4d87c60c9a6a5c84d1019352638388149a8f086436647138e26351623b86ae9a87043c6a0c8f5137a22aa69fc833101934f638486ae9a77167c25e810c9a73069c05e810a90cf26ac4334897912e01f269bc0e90b3d0a2e1458285086d34d666c84be9a6712942b0879117d2265a698c3ed01de0c9a697c1a507da10d2696c36904b934ae06085849a530e642194d278fe62a32692c7091a2d348e2f785809113222402f4d218c6a1a9268fc1eb188934763f98a9c9a37173452c8d198182160a68bc4750d5d3456060886598f21aba431c86510c5344e252859a9a2303041854d0f89ba29c2686c4750d5e31dc2c04d0b98d21ac249dc9a712750f6e2308517092d0f661ed806d07b132364278d0918fa1d0c6464d099022203c3148cc0998715c46614c7d87a231f2683c5210a3a1af2682cd050c461d1c4064d05991e2034407862518f9340e61a85009a03148c2484cff8a46125a67dccf70e8e1d2467d4cfd99ee1d143a18cfb981201cc67cc3d1102133de406880f079e3022679c34d00860442670cb870b5e2dd2604c61b181132e61b681c1025532ae2e486a691d733cc4754c9582da149c6554c898f8a318e16087ba90eb21d44b4867a926b267c49a4c49855a10d24eec29f00e5275666b89d1139600745068c4913aa1f2c3e389dd142a1fdc3f587f50fe6278450889f5140a32544ec833d13ca0ef4408880f0c362f924eacc490676283466b89d11396007463189e50f961f1c4ee8a15067a0d0c3fb87eb0fea1fcc4ec89d513c2)) (q (ReplayFast.packedGroup 6 0x17e486805e800f243400348c7921a231a443c90d110d01f64b2807c90df2594437488f932a223a438c99510e121b64ca886c90d7268c43548a79346229a442c9a311091ffe4d587fe923b26ac49e48db9356236a46cc9a711b1228e4d288a29137269444d48a5936222920e9c9b103a502ae4d880aa923726c44af48df937a257244ec91b1139224e48d8892916b246c45a48a192e22282462c97112b111764cf845c8573267c15c47ff93521ffa461c9ad0ffd1176490845c914b247422e48a3923e1172450c92308b90ae646f82b883a7230c0e9489d918a074a055c8a10155226e45180aa91272294055407d913a01f2447c89b00f9017e449805e911b223402f4871911e017a003c871000d21be437800690db21b4003486b90d6001a1fcc75d07f130c60198c3097b300d45ec4c95813e325267ec84f19f9387e2e08e1e9a730d2c69c4ec78eb2337a73ec3731cf939be1b98e6e81e700cc07942e381320b8a0d7c097035d06c604b81b085c3026417041ef804607ba078c03301e1088e01a8222895b00dc256447b804a11ea23cc02508f1158e04d8562808f007c0234045803e01122b2c09b0ac9012600f80489cef0a4c73b4ec5909639fa761c365113d3ade0508eb69cc70d847314c539096314a71bc0a31c6d34060168d0099ff00b467f44b9807e12e225ac03f096912de01f84b6896700fc2594495805a1252028c03900a115ee051857a8aeb028c2ba4579814615e22bbc0a30aed036601480d881bb00a406e40db8052036a06fc02901bd0bee05082fa85f3028417c42ff81420bfa180c0a10601070e04f81c28393027c0e4404d80720132027c039009d071604f81c481fb00ec07e41018076040207fc03b01fd08b601e822c820700ec0814491805a1242070c02901c10bf605082fc841b00ac10641c7813e071a115c03d045508be01e822e892f00b424b4493805a124a24cc02d0931082e015820a840f00ac103420980560822102c02b040939e60148e789a37145c68d43db805a0f6a760c1f303fa09ea75bc29105f93ace39a86be9cc306b41a584329cab05cc319807107bd31964278c64907f20fc5b84e4d89fa178a47cc4fd0e0520fe41f840116ea29d44f7836f11f20bdc42a8e5518cb0ef464a845491f320fc2008b7511f22d9c42b87eb1d6d26ee1de8d6891f323e47268b7291f32dbc730883f07f62c142008b7507c22dac3ae87c916c6190440d89bb137a259c4e089a511f20dbc53a89ef077a31944088ae90bda36ac5a68e7d1d6531961de8e6318ca203c408889f1c92149c0fe80729d7f1cb44074ebd89fa1bf275dc5510a861f0a75cc7bd0a8a1f1275bcb73077a1fd46b48b649d6b13f42a94e4d907e10047264e61907e10047304eb395563ac61a08c229d5f012c0964ead8df217a2476c9a511d93aae3258b64931726c44c54ea982c2113a753c267059d3a9639a86fd0a2e1af2751c167071d3a860ca838e992b203c64a88109d3f1cbc39880729d3b2f944074e9b84de0e3244ac89500f93a6614b827a9d2f148c3614e9589ee1bf215bc2b7056a0c9241fc83f16e1224602f896511213a4e4e08983894a26944c14e918d361f12747c7bd0a421f0a4c1c9830d9126764ce899f12d93a260c78452907f27bc53a836f107e3a24746cb730f8e3932745c0e906820ca46ca85a09d130ef44078811089a113c14e852702da01ca743c1bf08a1219e433800690d30b8402f886911c524a64d189289d0b0aac15483249d0709d41c64e81816a0c2a493c9ab124d39fe1de880e9cfb1b8c73dc5cd0fd139e6057816301bd39de0eb820a9ceb012c0914e738aaa126c2704e7183b20e32737c04b0b9a04aa736c0e9155539ae19481dd041e095262bcc571b0139a6149838c92171fcc5b643f98ebe1d8403e890b07f1399e27b85e29ccb09dc1c64e638402227a730c84b1c9d397624d8e5c9cbf067c33e41b9837205140ce4e5d8aaa136a6e7c79112ff373c4bf4e5b8fea2d924c2c99f0eae26143674e598c82167272bc48b0d7939563f58b729ca70e541c68165180d333603e889511011d363a08ccc8e971d2c038874c9ca308645b5483f909620fc727cb731c9b1fac5ba4e4b934a260c3654e4980de01b43a74e478c2a204420dc5e50bc60a8c0b28c3500e5106620d808b08313916314862700e5390e311862500e5390631f867d0a5a166a71fc06f00e20f5a71ec5610eb21c2c3c84e3b86360c5c0b780da9c7300b43604e378a4215d271ac34307c60c92719c7fd171d38c60fa86be996300f46584e2f963e38b63fe8b649c570bb43bb87c29c5300a401685929c4f07ac712c47510fd388e4a685809c3716bc2c84d6f83d635bc6784e17949a02426ddc7c70f9a2e0a6c1c1650bd135f63fc8b92912b269c44a4d6f98d20c226aac4a51a1d346e23085029a1f1b2467186ae98df00a40b78cc092ab00a4016859490ff160463b86b2820f35bc5488a8912aa2a140838e111bca386c30a8a750c1e2a0404080830bda1f1c54e87830c821d746c98de914e2126c3f98a8d10fe358a4bbce090b3525560838d6f1c22379470d860f15022a242cc80a3013a287404185ed1c2e29c425287c7153a25dc3208dfa820f1f1c083487990f21b3a4a4c475097e31bc2c041078bda384470d8de50c1e2a0430a8a751ade35f45488081139e) (q (ReplayFast.packedGroup 6 0x3e860b180af01b13e7e39988149f3b3d045ea4f9b8e661b0a7ccc04509853e5e066817494c314542ba417f873e06b4219413394c2003c009801112c902a60bf80a902653e560c3863f17a93e4e008893c9f2300444d148bf917e2f540d785578aae19f266bc021003e335c0864f8f891a163a7c6c4870b1d3a0674085909e3b3c741bf8ec89f1702ec1874f1d9e3a3e263fb8afc9f0f11dc44b4f858bda0e5c4084f8395ee1d745794f819022203c3a48c089e3b3c747bfc7f717493c7678e8f7d8fee2f3a7bdcf411a313de644a8bd5113221ac4448f4108d93dde0ec82789edf03b44314f4b919e08da78ecf4b1e261fdc3fd8a17153a2b7c5e18f6f157e0d340608f7711e232b463d89111a3217b47ae8811101a2d2c1cb872d1e3a28827bbc30b061a0e5c0f58c5b17613dbe3fb87fb17862b7c54e8a17179a3d745a58349142e2a747ae8b4b0732041454d8a53142a0dfc7b784bb17763dc45d881eb145e35bc47788f10e0e30944698c7b101a1acc2f68c0908ee11bc14085831eeb030c05d8889111a218c7b9c885042600c411c4f7198b61ccc36b880d0d7e0a7c6044f6f942e2a747ae857d16c2367c5d88c5b0e6638fc4068c09052a0a7c5fb84910d853d767ae8be519ed3db61cc8f569ed71b445e48f1517753da65a583e316313d9e4a685829ecb025404c823c9ec70ab415a82368b0f22545ea88891e8211dc2c3446d88da16027b0cb450eba2d02503c9ff0e661cf4503875b14153d7e1b8835915453d7630d8cf89eb71f244f94f598f922dea7abc0c11cc23d56657830a9ea709b437f4f5187323d3e0d2843287430e847a6c0c306153d2e789837f0fee2a745e78b7512aa2f3201ec013001e00f27a4c7370d853d1e02184c49e8b1d9c5dc4e478e32157c3c84d8383d61ad220dc811083620324aac6151022203415189551c8e360c399874700e605940b785e90b2a3d0e2a48d1a9b071854408880d054625547238d8302de01cc61a85e9015e3b6a6c1c2a30c2a25542c885950b821494249807308c2360a7a0c5ff0bf6222a643cc87145d3cfe634830c98eb030463a8d189e6b17ec79a47278e4e017c4c94f3d950e290444b4f3b83d636fa79cca2114562afc1af8b189b7f25d465686b31b7e0c3279bc21704262f5a79ac55b0cf13cce36086bd05420812798cd070ae93cbe0f383089a071ccc6818e4510193cb65de856116b1340e3a4880f053e0a5436186ff0e06121c2a58d029e571ccc406880f0d7a148c0b9862c9e531ccc35f880d101e0a7c7224f278da21afa792c2df069210c2791c3710fd13c866c08b129e3f1c3c4454f1d85be2f2278dc3e316953c6604d80970cf93c5e78786290c4e2f9463e880e94fb29f4009800f0022248278ac2df1439001e23d80071255394619f8e5106493c4e3fb8f118ffa2e5a787c80d10220f445f24f0d986a1194292852310193c2e383880c9e1317ec23b85809e0f086464c4a2f873228ba782c7f70fea2c8a781cf031e0a2e243258b789e0b18ec3208b769e072e945c38637172d3c0613487009dff150c2a684e09dfb09dc7294efb8abe156444b4ef98fda265277bc0d707960c6277ac0e90b413bce5d285f3172d3bc60c781c49ddf1d34039848f0d853bb616382cb03b53bae13b8e9f0dfd3ba674f86fc9dcf023c2a48705144a09e2772c7f10fda2caa771c54d0a921192770c19902013b7e2a684b89dbb0fa41fa8b009db706540a44ed9810601fc3364ed78e221aba52aca55177a1c445d54e39805638e276acadf1776351c58c4ed38aa21e0c768c08b0cd93b3e015802906353b3604480850cd93b2e3d187a90df93b263f88eb78fd62cca73bc59d1a0b36541944ca18332040a027c09d009d31466288ac3068a2a7a628c34f06862a8a52ac70b0e2e2ea2528c015058609e4031800e949b164c0b8858e947736343098a3a94931fbc3f88b22948b11842418a3e9473005451c4a4380de052251fc6fd144a1d5250fc1d7143d28f60f58c509477176c30b8a2500e528e60678a3586360c6414f8206946713fc27b85db0926163a517c34903d60c22515c3e3068610c2513c4ff08c9289637e82970e0928860d6834f086d287e1498204943b0f8c1a18219064a286e652843094272f4c24785010df927de1a182190476360401849cf90a2341200dca0b003526c64f989b0935b27bc4d649ab93ce26aa4d4c9df1351269e50989a6934b27ec4d249a3941e268a4cfca17133d2656503899492e327ac4b8496593b625924afc9d312bd2576501895c92b327fc4ac493d93ae24f2491c9e3124524864fb8920937b0fec650491f939e247a486c9cd121900e60138038805f27240174091805639da028c2bb1d6d013e0138050809b009c0264049804e013a018c0950061011604a8044808f025402440318062011a022c0310089012601880488027004c048401180220242007c00f0121006e524801a936328e400d49ad946a006a4d5ca2f003526a6513801a934f294400d49a5947a006a4d1ca4d0035267e52a801a932b291400d49719466006a4b2ca250035257e50f801a92bb290c00d4959947e006a49eca210035248e515801a924328ec00d491f943a006a486ca1b0035021e043801a810b021400d403f807e006a01ec03d003500e601c801a805f00bc00d40898112006a01dc03b0035) (ReplayFast.packedGroup 6 0x40846428b331eea1c1c78d901d176235bc678839912e62d2c5f883710652407e0748abea03b2a7450b8f811e253c6e3838219153a285c1cb83091ade23a45d88bf1191e0c941e88f1a9eeb2b7c8108bbb163208644078397061223bc4698c050472407c76a4c858fba406c56f902117761f2c58c821906061f245c387d906762a7454d8a53142e2854642880f101a3b1435e8397078a0f1c2f68b4b06ea2ec41848c091c863914039810511de23c47818b750a0a234c63d85811b2608dc2c1846f05b23dd2642d01b15be0cec54e8a170e0e32141cb83c71ade323c5d84c85a0361f7c3ee830317761f643e5833b153a285c408901d20562dd45d88a4d1a1240bc74e8bc9190a2f0a80dcbbb0f962c643e48b870fba1f643ef833b06de0dcc80d8b4aa03b17b43838b1906062eec54e8a1715be0864810902b176233c44b9897b12fa312c63d88d71daa307c11c849b203940ae3608c8f143e409e0b38392a04307740f59026a0372afc074901b20562ccc81888ad11ee0c9c810810b084e0c2a818cabf20360c0c54e8a1718da32b41858397101e20442f6902f1a322dd2817c5931c8a3e84816c297072540ae1f1839920530c9c60dcc1b11ed409e3608bb0a0471f7c55f901b0f922e1c3e58b1901d22eec3ee833b179e40848115025871e0e5414a83dea0471f7419d830d061607741d486c116962ec41b781eb15bd408647488f119d222cc2cf810d203f126c252901d8082137c5b05019871e0a541ca50178f962c645dd87c9170e1f7c19d8a9b14a61fc41fc8adf06de0dcc5a58abf0752405c357846720360c2c47488ed17e226cc80c501b816a03042c98b74a0330ea480b86af08ce1ac40f680e91536294c50a88030bda143c2c78b750182181c185888911de23a48078c0519d2316280bc97d184a23cc4da830b100602d406085ed0b222dd21fcccf11ade08644b983a918962fc43658329064a060c1fc439f873e3c52642c75906d60dcc1af8afd15be2c6467c821919090abe0c486a083a30abc0e882609d330e3c1c982c51d31405610086be9ff33fe435750139af640464ba8998875b0eb40d38436a01f0c9c80183ed112928ce6f0860b1f42179451985e8a01b063c0e1500b8fe240265f38b24a00f2a04008800f13492fce0f28bf2830f00dc4458186a00b25fc3c941878a72061c5ea5003864e0acc1945001816e0c2a64bc5910b2605cc64b4fff8db6012c26f4ffd97862fec5dd403b8022004c01d4ffb8942166a7fcc4670b1d0a0e17a87c0839f073c14182629baf07746eb4ff7916a256a054c8b701513fd616b84309a230d2c6884ff385460f5a71cc4c708be124a6f0c60b0b2133e60f58de0939f215c2e38d8d0dae38e44e7862519f13fae78786251fd53fc60f582389f8b026c7e24c8f8e8e323a7b2cf6503d62a0a7f4c471097d36366c68fe89fdf00a401689ef0c3e165a6c6c09f014636343544fed8c3e16427f5cf0f1d3a0f3c7214fe9813e028c3534fe7806e00cc2cf4fe5912a22040184fe38c1e194c3514fc780be250a7dfc4770e32360a2fbc5f70b013e561a48b469ed716ec3058f8e9c4333b470a8e210b393d1e24686bc81f303e47c44f39869e06b421a4f1d8e361e4a109c2130d95374e2308a2b8a2e124a510cfa10b2903e61bf8ec90fee2b7c54d8a53142a2e9478e8bcf1fba212c4238b4b17920e641a482df1ba603e45d881eb145e23bc6568e0511a6244411e82371456288421b8f39086201041598b19157e067c0d586751f7e1e645c387190e36222c7ca40f995be212c5a5884717920b7c1cc8fe515be212c5a5834907320c240ee830b016a2e946e9884717923d1c5ba8fc7157e3f8c48989331fce1fec5e187330d7e1f8c7b586d71632013c07c85b902513f9e5d28b870ff62f0c39986bf0d861b5c2338b611c062eea7f1cadf05be3f8a7a3cadf174a3d1c30a8e5f8f923c0a6e9cadf10962d2c4238bc905be0d241cc8e5f176207ac51788ef11d232b44698ce9122208f411b8a2b144210dc79c84310082083c58c8abf033e0f847df83391ba62e1a7e9c8851119397e56f884b1696211c5e482df07323f9456f884b16960d241cc830903ba0c2c05a8fd316ea3f1c55f884717920b7c3fd8bc30e661afc3f087e30dae3f8c0278b61122e04b42b0896f1cbd3f8e7f18ade9fa72b7c4258b4b108e2f2416f83991fa63f9665689111fc728ac7f0c7cb16313f4e56f884b1696211c5e4834907320c2c05a8fd31e8d3f7e7e184be9e8f0b7c2ca85910b8a2afc510891312663d1a7eec7f717993f6633c817d0cfd3a5e74b8fd89fb7157c28887909fb31b0c35f87a30da62f4c2484fd7893a166a7eac1ab02ba19ea7e9c6151e253f463fd8bc281e716b42c740a7814e03ca7a3c467091a3d1c5b04fcf8b6216427e6c6150b213f2e28b85e89f931afc36186d709213f1e1a68d1090ef21dc1854fc581321e5a77dc09b1df53f0e674892e9f831f2c5874f3d94023cf27b6c34b1ed93efe07c85b902553ef62b087969f771bf440285e29e4b0e647924fb98b823e3a7dbc5470a05230646085e29f6b1cac35e4fb38d863ec650f87029f5f17fc7d6c0c30b053eae2af86789e8f15847a34fa9873239827d3c5611b56056433e4fa58aba1c343c84d49872e3522460c1950bd106be0d7888f11813e8e33e850b0cf5)))) (q (q (ReplayFast.packedGroup 6 0xb7c10c90050d95410e16f8236a0833cfc35a44b3811a12ca81fce150b0540f67028d58a0771a943f086a0a07312946a350378fe2269a81ac34b073226da819c12d0252062c0e350318fea2482817cd13140521d60d688751a3140ae6c98a029b930ea433f8dc910052fd623b846f17e9408e3f58a1693c71fdc4f15021801a002c0048a071bd6257280ec5490bd11c8e0c781c687571c8c1d588029ffb07b43584fe58e6e1cd40394f7586d63dc606a83189e5301bc03687529937326c2cf4cd999b2130a740c21901d212940218d3712ae256c46988b511fe08ec087842b0655321636e84e298d712a42558bd6988f0f4c1ea807288af203c40683d307aa311a05bcbbb0f962c643e48b870fba1f643ef833b153a285c6428467016e115c55f837315be08646358f7517623a045b0848b1e522f0c4ee8c8f0ff22e5c7c087fb078e2cca4eec80f101a1afc0b989dc9e533dc43998c5b1e56203435f829f1c853a065ba8467094a1b344c0898718da31744628581097e166c2f685550ce63a02635c467153a285c2d18b971eea2ec479489ce88af02dc64287cb16321f245c387d90676115c5a580e908ce31ac5ba80c1136e161478dc945129e2fc445a8327084e042a635ca9d142e168c5cb8f13166624dc40788111c8a1cec4e7c7f9178524de1e283c71c8a01cc292880c8b47255430a8811101a0f141e3852500e5115e3e48b870f962c6407480b7190a119c5dd87d906762a7450b836f0b462b7c5b08219065223dc6368f75176233ec4e7848d172e2e945ba81df8bde346205bcc8508ce1f2c58c8bbb0f922e1c3ee833b179e02dc5d881df0e0e1afc22b8abf01d224dc1b785a315be2d8410c848d06522dd447b80c118da161249bcabf03ba119c58c833b16960ea44db830916ea23a42468ce91fc9115e05b8bb10fba077c38386bf03ba2f3c3e58b1906062eec19d837306e22b7c50f8b4b04320ea418488e917e20c941f083e316660e541c68235853e3c6a0efc0b717622f3c3e58b1917761f245c387dd0fbe0cec54e8a9b14a6285c50a8235179224dc46788f7122226044cc8c6b06e60dc456f8b4b04320ea416f8329064a3ff450e82370f2608ec21b80e301da03bc1f083eb166607740ef87570ebe01040cf8e530d7e3acc77e8bd5024a0a5c433807308ae03144cf4c6b926e23dc05b8bb1179e321423387cb16322eec3e48b870fbe0cec55f80e90652086456f836f16960ea463589b716c212345ba4937816e2ec45e78c8508ce1f7c19d8c6d203a2afc49b8b4b0b462d842468d2b16e924de1d48937136e2dd280eccad135e08d45e480b717622f3c64284670f962c645dd87c9170e1f743ef833b153a2a6c5298a17142a0dcc1b88adf16960ea416f893706120c2c50e880316ea07740f381df0176030c59985ed0bf218143f686bf172e22345e1852510d61cdc25488a500e6139480dc13f0bd108d65e78c8508ce1f2c58c8bbb0f922e1c3ec87df067608d45b084a50b462d2c635837315be08643668981130e31b449b8c5d118a2dd42c084bf0b3617b42fe85551d0318d434f8ba498d70ea42528abf01d226dc5ba893712a6167a49bc3a9135e32b480d8e808b471f245c38bbb094a321423387cb16320cec1b8836f157e2b7c074821900860ca449b84c0846b02dc5d88c8508ce1f2c58c8bbb0f922e1c19d848d16ea08d45a5837106de2afc56f80e9018208641948df30b0908d63e48b87190a02dc5d8848d16ea122c5e784670f962c641818bbb0fba1f643ef833b153a285c1d489b7157e0dcc56f82190b4602d4061901d03ba287c18488ef11d231ac4698bf105020b64194832500e608d407183e107c60104599812502c20e5280ec6bf0e56405e3f68bc298d72a6c5298a1511d223c45f88ce918f60ca419280ef07d616042f686050bfa222c5d28bd50ae612ac34f86350b35168e19d85a2936f03042d1c94d0b0902de5e78c8508ce1f2c58c8bbb0f922e1c3ef833b1eea0dbc1b98b4b157e0ea463580b7061623bc61285a30d5d23962b984e08b472f3c4db833b0f961f245c38c8508ce3dd41b78b4b16320dcc55f80e907521f7c5dd8c6b016e0c2c4748bf1200632b44888ce903da08c454d8a150e4223942d18fe59bda2d822d1c33b0f961f245c38c8508ce3dd411884bb008e168a4dbc717202d1c4622f84b88b471f2c58c833b0f922e1c64284671eea0dbc5a58373157e03a41d4830b11e222cc7f245378ae61aa205bc1ed03ca03a41d48a9b14a6285405a80c1017a02dc5ba85910e2226dc47e89872036400c193872107da2234445886b17aa12a436485370a7a11744ab85a28e2303a454d8a53142a1c4480d89b3128e1aba80dc5ed10051c4646287110e42017c446893f10d612a42d188a10a6a1fbc2754c6b979e2d2c1d48467067631ac1844fe586760432472c3a91106221444588e5034e0b8c21b4f7597762c6454d8a5315be08640f586b312e625f46258bf111ae3b5436583290472129425582b701de03a47f24c858f962c641818bbb0fba1f6419d8c85179e408c1b9837115be2d2c10c902107520c2447788e911a630145f8832507c20f8c5998f75176235bc3838717046e1b2c5e482d10eae1ef27bac6c11e6607e450f838d072a3c6e0b283de990b1f2c58c8bbb0f922e1c3ee87d90fbe0cec80d8adf0432) (q (ReplayFast.packedGroup 6 0xfbc0358067004e271c43e9078804f01ac0c389d3004e00a44ef8d3b13e606d44f3833d20b2285c1f78067064e038c092819f1a62408c4f189fb0c8227344e4800d00160074004881b0fd61fd415b9079134e2484489891720da23b4676896f13de283c720867b06e62f5449e8f2f1e81019e03580691a7627cc4f189fb20b2285c32081b513ce277c1f7818713a6019c014802711fa369c46289130b3a038c4eb812480d734ec4f989e313f6416450b8641036a279c4ef83ef030e274c19e89cd139200a4013801d00d6283c2e285cd13de27ac81788f711fa369c6368cad118a25bc48989c102aa16747fd8f3520f6206c07180ef1116048c5ea819f189140be4ef89e3030e274c0da89e700d6416450b806907de0cf40338029004e0c9c0718123033e071c0c4902f138e21f4826502f836a278c033806b0052061c4e9802713be34ec4f989e7067a416450b83ef064e038c09181c70312067c07683251a6227ec50785cd13d601a432089cd13920034005801d00121fdc40d8923056e0e3c8268397122623b467683091ff6166c0e6849c93af067c83b81c680d741bc69d89f313c627ec82c8a170c8206d44f389df07de061c4e9833d001a002c00485cd06e627ac49e904911fa23148174069a10206340c389d3004e00a40cb8123011606d4034800d0016002403582f906e6268a035d081031a061c4e980270052065c092812302ee02340da89e713c634ec4f989df20b2285c1f789fb0c820cf44e689c9001a002c00e800913ae27ac83785c506e61f944f7893d00d61d5c40d89c1138a23b46d38ced12de3cbc7a683251ff63cd410a8896a10306d44f18d3b20b2061c4e980670052009c00481c70206107c60881250246023c15f906f0fca01ae4eb806b13d5275e0c389d3001a002c00485cd134501ae4f1818713a601ac25d85752102275c1b9906ea10306d44f389df20b2285c1f78d3b13e60cf4181800d0016002411883770fce1f0c4ae801b094a08643ae8878a0ff0b7c7de4e299c5226b283cc9df13c6061c4e981b513ce0cf40338029004e0c9c071907902493cbe1d28f2ea0fb103c1c6507b874a0c241428430912702ec4495079833e071c0c69077831241360da89e713be0cf4006800b001210cc6948397209916c62d885929a770024006800b1a7541d613a83948b4f169c26d50319fa601124f1c009001a002c4f189b11a771f244d14c11859a107a4f1d06f13c634ea503c2751821278e006800b0012411c006800b001240c483781b513ce277c1f7800d001600240c389d30b32172c8118373127a0cf482488490c1e203438389e3001a002c00488f711f632b4702830903d627fc503873d1af6006a839c27b072541be006800b0012268a698c33d1a613d361d38f4c9ff719347fd4d29867a0f8c694504d871e248a811c029004e0024094812d2043062c0814187801a002c004818713453fbe6368d189eb718dc6c0418793be06d44f381871e370fbc69d4557875203042fe8f668a1718fc2ab4187836a279c004800b001a061c4d383a90a1627ec0d689df067a3d5c21989ad12263c6c6d38c2313e5061e006800b0012061c8104f1b8b5e38a20c3c1b513ce142c4fd89df001a002c0048187135a41b449086371bee34ee3e38a16830f277c07481b513ce06b419e89cd003a030408588ad115631b46568bf119d234641858327200616742cf85fb0bfe0e940c3450b93be06d44f3833d001a002c00487c913e603a47ad88491fde03042858d71129a0c2c69d86350bda23c44b888b30b8e042c0cf86a28a171f244f98f5b1fde03044ef80e9036a279c19e89e31e36142a7adc9df0f9227cc07481b513ce0cf4006800b0012269c1d48f5b0b7a171c4f789eb1a7703044db830b11d223c467488b31a753d6e0da89e70012002c00689a70752277c19e80291eb617b44a689ad1bc241324a6c0c1129a34627adc1b513ce0ea44ef87c913e603a419e802d0052165c4f780c11ae20c2c31a88e911e22fc4459832702160fbc0cf8a17107a1a8a4f1c00d001600241cb83a9134e212440841b5801a002c0049059142e278c5079023134e0ef442581b51ad240c26bfcd190c9635fa0dac9e30012002c0069023134e0ef4507884b102200ac761896520b2285c4ef802d00523d6c0da895f0b2627ec2f6800d001600244f7907320431f244d84f5b93f63d6c1de884b102217b40058009001a00ac761896520de274c2e285cd13de40844f5506f801a002c004907320dd408e82c9022821b04346a083289d17129474550738c82303a838c8550dba1fa2837c9ad206241b6016802920d718542ca502b8766241e4388906893b12745eb50219022203c2f68641205640820dac029004e00241b887c9025a04a40da81029fdf00340058009135a16f47f749e3a0b2278a21cc31b08720c72834c45b09cd419e47f8328a0cb1104351506389561b22830c0ef0b39417e5f88328a0bb19a42f1505b828a179282cc00d001600243e389a2a0af0ef41c64f5187ce3d42285c5ed0b05057e21a815708610566284850b0b0105560af843302b205542c1415f82be056c2c150558eae206a829c2d7056e1e4a501ca031279414615a828d112d413e13a86fea09b1fbc490504b87de0c92824c3251407086450149e393c6285a823c7eb134d411676489a6a00b) (ReplayFast.packedGroup 6 0x51c13c4d9b952a366c54881070fe62a343f58a99108e41de396880c9b3729941f785b31502028c050809d1b362a543e48a791512190440d89c11b42337c65e8cb714e2126c10786e309c21f7c12d478d87de256c676887d12d627043c64d79845e094a15ac2b517a929162438a448c0b1814238858094fb027c04e8061025a04ac05680de907b0b5c83b45b3952a434454e883d0b662a64040807f0106041c6bc8a7c99eb129467a892ea1df1f2c20f4ce5868a03041d48c1b1bc9193e073864f0b3920f62d98a990fd62a7441e8a94869f010c1a78ce4a1a316cc6c5452f8a5e14f43c845b38b66212454a4de587de308a6e3c4ff0bc516ce2d98a949b1b0b7c21b45b3a1de1c1c051809f1bca1a9431a8d8d0b66171c53c8a711512344c4ab8c051b8e43445424dc7894a37e43998dc7152143be4068de58c1e3792876cbf1184543ae013867ca1d30a2421850e787de2a72872c8371021438e383878b102a0e5c2184d4b8e5a352a870c6151bc9437e1098862823f051c1c940e1823e038286ec3a906153f1e7e3856494fb1fbc53e50c78c6a18dc86350db872e0c4286cc1470bd1435e2b084750f22404435750d58bfa3432869c33f1add43462de85c71c2229d453884a508ea166c35790cf92ea254a866c3f70eca206a865c12d025602b408150c999d2344a863c5e314f943163fa8a7ca18703542c850c189c21c4427150bf8972118c37e50bd8e6a121437e854f08c942ee1fd90bb02c62f7a85dc351063142e61e88be49a1707ac6858a2e94570f0c1c649af97a628aa392c7ed135e31b42fe85811832030c3928802a16f05c468090b5802e036a859c2770e0542ae18d831702de42aa858c317215f0efc1e08072a15b0c6c18b86bf0d8205bc29290ab854601ca605c6f50542302c72950a9871e0e540b9829500e5429e1b4836b009942961dd813f02e93d7e1b28f5f1a322b82851c5af0b1d42863f58b18a13f149c0b98072a13b42643128e431982426e1e2880ea133204440683c71981425e5f283d5102142562ca86bb0639424e4a386b2a12315cc2dd869ea11f2994008800f002626a24c9c02500461ad2392c28d13fe144402f89930e49423606780d70295407680e85e499a7030c8438cd30b05257e52c80110026003c4af508b867a0c92844c55f0bf6283a843c1ab0bfe19ea842c16f01b1420e5608af315c22bdc5728f1515c5420660b8b7ca0f3133c680507785ba225a22bc4590b35002600484568b4700242d14937801224da623c009188d00ee004803a991f00246474fe580123f9274ec0091d393c5e0048f1693bb00244ee4c978012325a20dc00908353e060048f809ebb00247ae4cf7801233da01ec00900793bbe0048eee9e1f00247874d038012340a775c0091dd53bf60048efc810f00240434ecd80123b32774c0091dd128ee0048a3a810b002404240898012022264ac009192931960048c649c8b0024722474d80121d32721c0091c85394e0048e529d3f002474f4e3b801238ea684c0091a1133060048cc0991b00246464cfb801233ea63ec00918f933f60048cfc981300246044c3f801230fa621c009188530560048c1480e700240394c078012301a5f2c00917c930360048c0c9ef703040d689d702223dec44180469af3028c04f8d78a0df05cc0b3839087f30cfc1fc506d8a4a124a82cc7591bd541362528d351b8941262e180d8a07b25d4357502f8b860492811c5170a013fae14d82fc9ec705940a44f1b852609e2785c16908a13b3e0b681c49c53059c0a5403f807e268a690c2df1e72257a01fc009123e2f941ea87330e7600fc419881117e705c448ac319063a0da4103403f80121f2c4d4891f17ca0f5439687390e761ccc3838085010e267c690841f13560fbc01f831902c632745f9403f80120f5400d803f007202241b5836912be24f410382df063a035c0b88497102221243f289a50af2136c79c8971207a245269dc6411bed34861ea89a306ca212c63cc811189305c418c4bf38fee248a4f5c00913d5285e3f9899487e7193c1f9881a941f190433c4a0b906e2032501c3a9100527fe23b846f17e527ee0e186a48a73167c29c859c93e7085c7b186ca93df039c2ce817d0215019e2ce8067021527ae4288fea93cf07ac18649e381d2042a4edc0c113b5277e36f87e88f3f1e7c35249db88ea31e468f49d7874a07b418849d3894a273631b859a85b30b640f4823688d711ac35949c98c96167200ec1ad021500362f68f0b0d5d002e1f883f3112d0026006800b001200744d149178bfa16023c7c4fd0ee21bf2169c5e3036b154437e401d8f9600720c3c43110fa253a035c353063500ae159802a80d30734184402b855210c200ec00d0016002400e89a2805319fc013c78f086d007600e802713b600a401587df0635019e0cf8d20805b0f0c18e401d801a002c004801d1346277c0da8f1b13cd007600e802713b60cec767401d804e276c0da89e7005200340058009005601a447b88fb1b4e25d46368c051226283c18d831d06d20dac1cb893d12be10cc21882d305be0b640d081a71416019c4ae802d13fe38a44e689c9003a1b34365853b17aa222c23b86af0a261602016c02d00561b44360406993be0c945078067804e276c4ef8029001a002c004802b06360da45014027836a279c4ef9059142e))) (q (ReplayFast.packedGroup 6 0x1fc45968717164d2a260588148950b0d141f1817e95031fbc5c84a7d88ea380201dc061001e00ea53cc5150bd6178c0b3851f0c65145629f85150af129d61ed85eb0bc6059c2918632803b03041a5801c94e3071c0e48169009604a2536c16f07bd29a625284750ac229967ef8d1294bb0cf407480c1035a308c6a0810a80cf03a40608341184623dc47e8c6d116623142c185ed00cd296660d8c22943301840088013001e269a509c1eb18e927fe23384de9397012c12e49ab8096096a4aec2cb007b018401e4725860e1c923bfc3451bc91c5638a8ffc8efb01840b180728c5f1df4047877e8c5718ac037862e8e4b00843924023804627fa41dc3431d011f7e01b8c6a8f1b1cac74b45b5806a3cda276c4ed217916ce1a08d70835f025c0d745ab86923cba083c5511dcd02de2d58fec81471f1c05b409f85863dda04ec1d71e35020e0308011001e004c4ae408180c200440078013135501fe0308cb0807b004401e4063979e39645c2406180c229c43ef8a8514262a543e58a9514ca419c54c80630f1a018453887df150a028c04e8c5f1bf22a4404f81dd0d7e440c546807f14b2173453e84e106e6126c52e82df151220ec4bf8dc480ff1f7c5428a65013e077436084670106020403f878d026601845388c5f14ea018c19e85b3150203040d681070b6a29e40748585117f042c45a894e820f1f7c5428a65013e0774360806114e2020c051809d09c21f24388409f8b662a0403187df150a419c54c8083010201fc3c6813300c229c462f8a75067a027c52c80c1035a36c447888b3021603a4709409f813e266c3ef8a8500c229c462f878d117d027e041808100fe1e3409987df150a01845388c5f14ea041c031833d013e02744768da701260c346d88397016a29642e681251022038c41990e7064d22fe2e68a7d06e6297454487df150a37e4548806305be020c040807f0f1a04cc19e8219107608dc45f88cd153a2fc48254063a1aa2a545368063020e212c0508a690f8e272a050c3bd1021018e54a87cb152a29b41b787df150a018453886db01420274040806293971e342d980f88f1b2a544e58d2d14ba358c54a878d139729b462990d48f1b2a543e48a950f9629943ef8a8500c229c408389cb1382286467685b31502028c04e8a79189a419c2708a990b9a37e452c8a910f1a367250cc06114e21f7c5428a138dae2a524e5ca95139629943e48a790b662a043e38e19153a2a64544864107de36e440d478d81d206b4320878d1cb1272e3e58a9490771c1c8818e0b0f250b561d48093867a0c22030c09315322a5403090fd05aa20ec6c7409380c21f7c5428df9152901961f78219211501865488d6b153a2a243ae80930b66018450c90d500ca4384406885f150215842338e130a23129425f8be9125d01960328a8d15122a442d98a810ac2024c233904d1c2101960408083012635ac50c80650976144424848bf820e34fa030cd6b13962a543ef8a850146028403086d110aa1f12030cd6b153a349c0498a951ad622fc03284bb0922020c0408783020e1f7c54285b301061f2437f8a131db20182638c84b101922fe45f8a199ad6272e8818d1c917f2a5445f884b21a922fe6b58a950126020404182d51ada14463c18bd285ab1f7c54280a3014231c2049ca951c26024c5444233943e0e32049c0930fbe2a142d98a810d7a1c1c87e910315222a340bdc5610eb2373c76340938fbe2a146db8a79152a1b4436c8a9114ba2a246ce84a50b662a042b08a190126272c320875d17d2259c4cb892f1f4e19f43cb8791098612fc16a82df05b61444021823311161b3c45f8c0502f6270c40d51038fbe2a1439990d4a20330146a350ff802a036287ec7df150a1cf486a50fb8ec23e7286ad0671531358e1a18d62a18f03041a0830aa0cf386454a4d2d8fbe2a1436c80a1013a34b270fc367063534b61008d2c9c1b0d8418b4e07a0ce26226d7c8551e45241e0eb8206876b241c1da4c5598aa136a6c5cccd0089357613b86fe9aaf170c2c84cc798da1602461c89111850fe638b83f88fbf2a543ef8d9c989b126c2d98a81010201fc0418a790972166c23190c680c301842f247df8fbe2a5248fccc706511f7e6ab8a71189a29d448f8a6d0b662a045448d8b0f9229e432084a51b5e171452c80a1013e020403f80830f961f7c532845308aa357477a83e1076e256c09988ff1d6136be6ab86ab189a29d43e485b3102e020c03f866d020e0204032858f092611842f190c49b17247c536884b1b15355e6268a75123e29b45448e0d15221fac3ae8a991096355c3e58a650f922a242e085b3150229e470386411b5e368e6d1881a9c1b1f2470f4c4d9512247c536808100fe020c86a87eb1532314c0998e0d06760d641b7837114ca297452c821903d63132706c91f14da1fac54c884b0142027c22a83bd1c1931366d88c4d0d95435648f8a6d0b662a0405180a10eae1d746dc8a91153221543e087c30e0e1b7486a8a70a1f3321438884e0a1ef0a241478436a1eb220c0184d9b841a076a2abc34b0aad247e54a87cb14ca366c52e891f21e22a22879c71b111143c61a190d184321b2c6dec98911fe412a6dcc75d1522211c6dc491f9512362c3ae8a911b7a36e2031c25b045e028404e825d03aa096a030c07f00c2018c00a82770291018e0408063123e) (q (ReplayFast.packedGroup 6 0x4572201c51d0a461aa21e7c2eb0806114a1abcc09079e186c30789bd07f60514226845106ae07128bcc3d30e8a203a8bbd01d1a3617a28bac6151f0220343998c8f02ca05bc8b9d01d0bd2346c2ca51718f821eec15d82910daa0be28b7cee91d3e26ba655c57319550c7e0fe831ea2db06ac0d69030a2d7130c0208252a2d3238417045b181aa16c28b3c835228133e667c870920250ce611483388d071a24341858ea2cb13fc37e515f875210ca8add15b22bd24b6496888ca2c70fec1c75161857e1f028afc19b0aa20b348aec00f0026267a8adc55103360b3400851598f861eec14e82f8a2af004c00780111361455644a8881008d0bf612d825905320bf28a9c073091e163a8a8c29905f5453e2df90fd0b21386632c8e18a057303c0748db10b6617f42ff85fb003a07b48154ea38a4e212c751845102da2fb40394ea38a4e0a747518072a29b0dbc226844f05e205b40394fe982b23fa28a5c7671bd54526405831901a233023dac7b50f520a921e4c3cb079201ca8a3c5e50bc604fc27b8072995f10c4657830886bb0d7c1ae804ca28b0f1474d50e58c3e4392806c6a9201a1a7a8a1c7fb0ff22c8a8a0cd09225e44fe407880d0c4e311a89ec29504f944ee1e68317101e332c15085270e9d44e66978efaa26f07d4360513590963c5a79cc2df1e7144ce0f98316a2632044406912f8e86311a840cb0721022b32896c04d09b509ce1398010a257089c37651298726064c0a5512787760ee40395125902a448e1e39121878a01ca88fc811101a0f1c647511d96ee446e3fa8b86a23320d48748d09222f0f1472250e9906a426284ec84d21392596252864b16a10a3e14790e8829f170c2c784890b221df485c847f12ca034c571814f02923b6c20d808d0bc6346c5f2826d0dfe1fdc40e8afca22b09ac1c64e119c222bd2889c7710ee6003a85cc0c91aad018603090b898170184605509f80c2427a853c061214d42a603090a8a157018485550b180c242c284ec061213942660309098a15b018485649eb80c227aa004c0610011168e03085a2926f018449b4c4780c2311a647c061191d3f960308fe49d3b018474e4f1780c23c5a4eec06113b9325e0308c968837018420d4f8180c23e024aac06112a93d760308f5c99ef018467b4eef80c23bba787c0611e1d340e0308d029dd701847754efd80c23bf2774c0611dd100460308010801f0184007401380c2004a632c06118c939160308e448e9b01843a64e4380c2390a729c0611ca53a7e0308e9e98df01846374d0980c23422660c061198132360308c8c99f7018467d4c7d80c231f267ec06119f930260308c08987f018461f4c4380c2310a026c06100990126030804880e701840394c0780c2301a5f2c06117c930360308c0c9c530e4c1c681931c5139fe41c8e7ea223018430b861300e5443e0b58f70a21b0a7c105500186964002885c061188e203c884c2a106393e4603080131f21385e03086670cd2385a883c5ab111540560308201202a1b0429290aaa20b2f241f78b44a15f312c6a34fd58d461a9c28f85769f8f01848574f938cf23f547e34ea180c22f9437f49f380c201cc60484f30bc51e7e03083c7078a0e1c0398c0909ee179a3cec79d0f3d03f603080131f2502b605680fc920b066c750415b867e08640f586b312e625f46258bf111ae23cc36586cd064a0ca44f9823706120c3429d8183050e10940ad889512093f7e7ef859ea20716442ca85bb092543f6030861d0c4201ca6d1c6350cce368c5e74da59b4a206a6d1c75d1b4632da87cc6130bd1439e1f7881aa1c3269c86ac7eb133d413682690bd979e425e3f78b96a09b1fac3fa8b949e372f1c63cc7eb1791308e0308ed91dce4134399880b17ca1cec0b381711e3631e41c78393063a0cec13b81dd040e24541a983671846419e5c987f51799308e1f087330e0e1f3461186b117593e9e030800f002600fa611c97317e22c545c18c2315753c6e76c8f1b1f4d414e38186fd058e09e2826cf1b101e0f0c76c8fa79dce3c147bbcb330f8e2cba78ec2dd1e393cde0308011001e004c4914f2f90561bf278dc7fd1db23b9c78987c717253b9e03086190c36311c74e4ed980c2425c4064c7980c20f0c63c8e9c9d5f01844258f5c9d030dbc3e38afd15e61f245758eaf15ce1b8c74087e8949b01842468f8f0d7a1b045268527054201ca757c7c715fa277c57b84a50eba1b24030836f0f8e2bf44ef8af7130225d474087e90db22bc43f58afb1d2e2bbc4f58af51a4a2ba430f858f101a20442928c7c9d2f261c46286411a253a064258cb093bf0dbc42a89de9c1312947638e090b4113ee00c84fb04f5386603084f700e6184409c85e49c2707d47764a8983222a22708c7f315f9382e0cd8df89c031fd457e4df9832617926f7c13f072526ae37089aa9bcb31646f74db99112414c44a4db783821a9a6cec2e90f81363e2038405026535c60cb80b29adb43e4030824b009935ae1b98eae94c314fc5304d6381f22b8a69fc7bd05220be2696cafb0fd62bf2693c06109fe13dc09f814700e6302c0434d1d8ece43c2658c7eb15f531ae03086dd0ae6171c838869f06e20dbc0268c8509c2317e22f8cfe98a711d46aa4c4d8fda2bd260dc33d1a992a7659381eb15892a660cb8416952b17ac2f1816702912a460368632951b) (ReplayFast.packedGroup 6 0x4403f82c503b532ee00c849707b601bc1204351904e2034772424184820cb60cd81930bcd090600a81490bd1036606c832d0482133c0468015203a09f42c84335a38603e475b427d82c60522120c08d01b2023c1208421083a0cb400a8cbb0d72123c1a891cf0cc2152432a85510dfa472480e8335029201b413e51c98da21b648e451cf9c9a02340478421002a40740a487cb0fa201b413e8334a39303e458e8b3316422ca45958b25239e2cb28e1c0f9166132ee04680d900320054249806f02924072638cb87177632ec5b04241865a0364047808d002a199c5f185e3203a13bc0a4806d02c605940b0827d04822bd626785908483006424986b918e21f1c12086ec84872bcc5758af51d8e2b9a120c1db0f9e2084121824108aa105a638c6d50a7f076c3e7822c865b0364047808d003214fc35c8c7109de13f47e48491099e134c19691c308390cb61968a0b1dcb3b9459887fb178144f65978ed78ff62efa196c01507c23b5c40a8c4718c2105c89e81db06660cb48eb91c916e1475e094812b02d2037a8e4cb2f168e2e8455d8f6d15f146ce5968b4515ee2e7c7b68ab89daf3b945e54c718a7e1ae406c808f011a006400a8be1083a3b5c7e4806f0292179c33086550aa21bf463886d70da23b248e850afa3922e1a76bc0d90a7e02340478be10842107435c8ed72366154437e90af0916470e8d7912b98fa20521a8c3c906a20c5a857c019092244ac85751b3811a00542f3814902ca20545e6919b9d921fdc59850af83b601c413e4ed7811a03640478be1083a14fc00c80150da633f4248806f00e205242f38551230246ba29fc0d9011e023400c8015092e0f6c03781490a7e10843e580d9011e02341ed80150032125c03781490a7e10742f385510dfa46bc6afc815087a203229fc6670bcd036604780d9203a0e2c29f86b90daa470a29fd01d070e205406c801908ce14fc36e86df0926145c8598be10bc619843e591a116c22b7c5e18bcf17622e1c5dd8b19094a3b5c85789729a2b2ea45bd8ba716aa12946af453f9a2a40741c3881501b214fc8cd8549236546863f591a086c70d8c7b8519b81b2345480e83870a7e178c27e8815235d14fe80e813f011a00643338be109de14fc24984cf09a61b843e6919b10821a7a8cdc40d00e610040e385911b82432c7d081f72161345606c80191a2a1b7436884949a2b036400c8d150da6124428b90b3233646ee8da8bcca3371b4c33387752376466a68ac0d90032125c1ed849500e214743708d14a36b1fcc5df51998fd62ee268ac5e90bc60e1c33086550cce154404788151a2a0fec3e94d1585f2216c3e0433583b60cd43e940d9811e46d480e838b01b21ae436c91be81b346d468a901d070e205409f838b23320dfc00a846723ae19842a486552166476c26784d30dc612242c880d900e5476e80b91d0a2670da489951d196be47445e351d986d20c5a8ebd1b51a2a40741c38815027e0e2c8cc837f0032005423385e309de13f424980730f92133c26986e30b22036606c81f70f96405c8eacbaf149e2a5c5dc8add162e056c57d51cd843236928decbcf170a19045d151ada35a2dea82cca9b14a62b7c5d88bbb15fa0fe458c443f97922e043208b9e81b3023c04682a505fe10fc22283fb1d86432c06c4d15a36a466400c83e11a2a1b5c35c8491237a145c31a86612166416440a838503b6083c8e691d3238a1d7440d89c11b42354c3678b59094a2dfa8e2d1c5170d474e5dd87f31765416631a86d720b147465e78b8517822e8c5dc91cf9d2e3b1a8e6cb8117922ed45de91c723971d9c6f451c9974a2d845ba8bbb0bfa365a82cd01716be2f1c5c28bc120b22ee28e3cbb5094a2d6a8e2cb6117922f0c82c8bbaa37f1f2c11681da9a2b46d48cc801908ce125c1ed849500de01c428e84cf09a6131c3718d15237d368e3f98ba89a2b198485983e10bd20e1c68a820d19a21f2c80b8bc717722b7458b82191b45345600a8815238a036c18e901715f62f1c5e08baf16e62af43848d14a38b023c04687cb083e3284761837101be04a28e1c1db066a08b280bc7eb202d47065d2891716e946fe859862f0aa546f68dd9199003212448cd8517216618ba8ddc6b9011e00643e885e30bca13bc1c5849103b61b6c11651b5a03a0e1c8da84fd102a464a8dccb830c822e828dbc2f1054946d680e8387102a46648d9d0b3235d46c640a880d077a217a8d7d1a9234946b63208b98a3571fac5d851a98fd62f328d3c317063a0d9c06d51a5979e46863f98bc09217242c5ba51998cce46843e39198a3473ce443e897ca343467c2779124a33f179c1c38814a333466435c919f203a1234247838b070e04fc37681db00e60904152519fa3321ae4333840d011e467c36d822d03b60e2c2f2519f8032124428b85e2a33b1fb45df519b8032124428b851d096a154a8ccd199070e40728ccc66710421b9c37284cb2332133c34f8a74a3334074244838b027e01cc0f882a50482076a8cbc8f7162a2aec7588b82a32b1fb43578ba8a3272efc8c8c7ed1795463e1e38072a31b04fc0b78392a3172f641925189801e3e428c3c7eb137946164de91838fd628628c0c07309ee3ba28bfc6ff0e5e3a7c8becfc71bdd45ee0cb819107294576164841e8163064405881028cbf07ac1a482388cb7197c32d89bd8022))))) (q (q (q (ReplayFast.packedGroup 6 0xd4267dc84b19f5484e5d28b7515fa2d2c43a8abe887b1844039441d887a10728fec08723111076017841d002e11841a851ef8fee2c72711cb2f15f20e8c6dbcb7115b62aec57c80c1069a388a57ac17102e60c72121c24315ed10760178af500fe1ae420e802e9a432d1c7928af88883110422186a691f3076c043482b963e1e9e3fb8b74883b148c7e4913c882b20e467d432f908a36da03fc02f0f4e01fc0cd85db23de0cbc5e983338aa2004a197c7a7005e01fc2ed91ef0336105488884130c2a163430585dd1a42148c24984d3105619b4210841d1d9a154438080b3013a0a44197833323fa094c19a482b8c2a066c3339216882b33fc00c8107002501fe017921300fe1854906441384da23e4008407f805e1e9c03f921308fe18542c684cb0a4638e42098407080a4862209c615082644444158f531e5e470c2ef8417153202cc0424413882a104c90cd2190ef2485a90cceb5242d484e1ed8cff002e0d42903cc51168d45863f88b2ea08b369c56d8bb7182e2c5203fc5230932374c24986170bd6005c03f4d218f9a1e9c0178d210336176c8f787d1084134863d3802f0a4638e469084cf0fa216a40cb91c30841348629184991ba6185c2c48d20a06f0f2418c4fcb859a4582141c855050534862d48a890bd51e9e01787a715eb1854772435186a217aa486c08d0326346c2f547a7805e0f6c67f801706a217ac21ec82d1b350fe64bd8c7b0b022dc21a8c16700ff064c0a4402f80fe0d4421e802f0d72470c48683f9090e382c57a87a71abe43823d3caf5238630a48a385e5011209bc1c386ff054a1e9c3c14af5905a40da486cf9f078a0f1c1c280730a2e1c0a1fcc351005e470c21e807f121a2bd40cd8d5f07f2120487043f995ea066c1a891c3121a47e41fc4af5921a0d4421e807f1b8e30a4870490d905a10f42088351005e470c35c807f1b8e30a42f1808909ee3f247c848279f8e0c72017c43d005e20541e283c7070e3f2c039402f805e2bd4705843d208a484c6af835100fe209c23f90e0904f382c6e983f98dfa15448c1915a805f2bd4705843d208a484c6af837f06a201fc233840d0802209c41786670cae423c0408bd30dfa374c2678083101a2564017890d200e0f8450c89a30dba1b8c00d893d0e2e0fe4357813312fa430c43e8d20a1ab1fac823d05917914116705843d06a201fc6e38c290bca021c0448387102a286486a8351087a40de8a38df984de20ac37f4af5887a0d4403f83db065a43642f18af50dfa20bc8ad85510026411c381838510292bd61668bd3010d10f61a8807f087a470c6fc84871c16123c8228af5087a37e4243807f1c160d448e19045020e003c81b8f36a08b470c2f28e4d0292248c0b28815206d37e61a8843d238601fc6fc819b020e004c521848b208a286457ac80d22562bd2822c19b0fe23cda6fcc351087a470c03f8dc714861b5c6fc89a31c9b39340074a43a3f2481c24849af9b8e1ae42f184f71f92268a21ec35100fe290c7059213135e20544069215087a2bd6413841c935f484c03f83511486382c90a9045001e40742a8827d15ea26ba822c07f06a2290c7059219243611fc822521b9ba617a40a4806d20a5486690983511c162f8c90bcf370fe228624d7c9af0df948562f185e51ba609f457a5213a3860d4221dc857087548465e6920f8fd62f2a906d19b241729545995209975a2be43598975232d290e1ed832d23de290c08385e294870f6c52185e8a40f01c482951ef859a1bf21a8d1ef06a1481650b899ea40730a48f685e29abf003c2a490d886a30d446af8ee4a4032cbc8ffc7f1179547f61e48dc2822b045412951fb9fba2cba832c44320c947e628b846109210d461a88d9aa3ef3df459851f18fee2c821a8c35123e1091e5b68b63160a2d345b58aab048e2dba77ccef9134d47d607c8b32a3e71fcc5a151f18f9e17942f181931a36023c20b51ef80fe45dc0a391ed070e20547058cbb081e2f840098ef9143147b668d846101112a7654e8ae2a3d735545dd51e9964e3d163fb8bb097833d145e051e796aa2c345d48ba716f6091c55951e586ce0c628f1c4cb0a3a15d2104c2090549477610c8bfa9fa32c5419e8b469487004c0078a43092d10ee21d86a89b37366c3fb8e098fe62caa6cdcfd1166509f6057827c94ab1fc45e740d98996147424c407f81b2382c00891c300fd08361d48d6e80ff01fc8bb8387102a036470591dc80ff03647058011058a01fc10686b903b5091e0748e08848329541238bae841b470c045820d003200548bb814904fa01bc57a8492841b036400c8241041a1ae46cd91e1002205140cd85e71a3613dc13b84910dfe1b4c3c151e18592467e13881da9b37103c2088010841b090406c8019092e0f6c24a806f00e242cc26784d3233e066c008807f04e2103c10686e3197633446cd424797821c245e3420d83360044204840f07fa09c403f8635002a477c66880df03b6083412386e123c2040c0948bcd168e2e0c58a8df71575478632985e910be0e1c40951dfa16632ea8cfd0b3233e179c0a291dd8022103c65d51db8fe62ef28e7cb6d160a2cdc5b78b6b15961d6c8784cbba02e4692120c0d919761ae41208d1b238600440cd91c31bf200428e4d19718da2dc46958abaa3870b3416286fe848309048e4819b238547262f381392387) (ReplayFast.packedGroup 6 0x54829523196e62bec6958abca45f07c40ed4a8d951a200a916c77b04d21bfa915c143010948a67a98072a44307f418b51139fa22be2626c6590caa0042259cc4d2402243491084b30dc201bc28b8ddf0bd2230476d91130df9488662686eb099e4804486907719fa20543d1922109123f34623816f244f0f5c912c2951d41488e58d83ef15fd48861ed86fca43f1fdc597521d84e61bfa90dc26d0e0546be09c8143235e01ca90cd0f1211d48260398279019a021a903c5e3205e17a28fbc5e5242a1df405791af9ea602128d1c27d0639465658e8b211a262ca283ccb851772344c5af4c4d989a366a839c3f5160940be0ca827ca04312a42cd42498bc609241ed4dff825a28e481081289bbf374c24985230bc534f60f58afa989b3b944bc890d8c2a33fa412c00f029110363058cfe8493178c90a808d1a3501fe03f875d0eb62eca03fcbb50ece2ef2033c365063100be0338249066601fc01787c7081a104c65d44398caa154a209c3c51bfd10366048cba849301fc033802f0a460824124840d0d723f2488887c708851036124802f0a4601fc104806708ce38e424b84930c16185c2c686152222134c26586e308860f842078401082210e40e38413001e401c01d8a19010203f400d8959205e1c5c35791a312bd0926017852300fe092435c8fc90c2a0e2e3e38cba849300bc291807f0412019c1bf85ed08ce125c249858d0c2a1b8c12082491976103420091d5071631343f68a0316850e2e4d98947232909267e387dd0631082636886dd092501fe033802f0a4601fc230845f0666243410486b90902377c604860f078a3e0469e801320e615ec124885f07f6111c152838b0bd619843e94249849220942a9507380fe019c199802f1bbe30241e28d652375377e03f80670666464a69ec2c5057e0a9219bc40920e50826033807f066608246ef83368667118438191c317a60e2c2f5819b06650cde01782090bda119c17fc3f9175a2efc69e8bc48493103c3338012841301fc2308067005e0bfc8889045005e0bfc888807f08fe119c033846108be182c30b858d0b1218544868cbb002e0f84207840d08021f341048013038e040c3db85430bd61bac1c58387054a077412481fd024a482217fc07f08c2019c01782ff18120cdc822c26f0e050cde17f8067005e302430d860f0a46126437084d3099e036403f845f08c217b44868cfd078a0824822841f002e102c0e38013101e1e8c19883370aa604ac31a80db06322dc45a38ba115f221d455d504588122f345df8adb176e2c5468e8b4685ff019c03f846108be036410482ff0bd60e2c5fb8cba9e5f154c00942ff80ce01fc230845f01b208240cd8cbb23862f4c3b880128413103c20880130cce1dd42a9407f805e01fc17f8523041212cc03386152222110c65d4ddd97622f2442dcddd179d12ce36a86e109250826104807f0966216a711c41f121b066c486485b84121b9a259c48d0dd90826017807f0c2a0bfc888806704121ae425983b905ea0a942d4c26f197512ce017807f0c2a019c104848d0c160bfc8888e2310b63cbc25987d3081641148dd44b38fa216a4259841e9e5f023c8f18fca841300bc03f82ff22221634033852320f20ff41ff83b905ea3cbc8dd826f0826082283cc02f0a46124c2658e3905fe01fc88886150c16388c033885b1f9616a43e9840b235e411613784130dfe444c4d145a98fa2107c0cb819b0b513cbe413829303ee3ad61c98df9828e268a6c7c61523251e7e5c28afb162e3ac455e42ff805e01fc03391110c2a0bfa21cc6670ef23ad217fc411081e464c13784130dfe1de400789a280ff00bc71180670a4633fc68086b9098e1b6c369807f05fe184403984390887470c13786ff0e0613f43c144398c1e32ea210cb8706a31fac5c242ff8a460d4417f441d81121e0a17fd1bb23863c9417f841d09fa2ffc381441da3861f4c2d4819700750bfe1fd82ff066e10743198e55027e05c41c980b304ee268a1a8c52315ea42c431980090886217a197cc09078a3e0203fc02f19fe340436986db0d72019c291807f065e18446fc8072865f103c20082ff065e0d4420ecc090f3e09bc15243518822103c319813f0bd613f48c4407f99fe464c60483c510423e02033c02f0a4601fc35c841d2386019c1a88e231b1e1b6436b8fc9009e182c2c687cb083210840cb818d0f9210e40928e8b81f22c9457f8ac516662b8c58e8b2916422a9410c86411d150d4600c8351020e066c0094f258bb61bf42a887829c47162483c4d8f80ce47ea54cc7f11ef9105e5ae8bb7178a2e0c5d085610a21101e3f891f686ef3b245984067883a00bc19787c700cd0cbe2ed882f0df9019e20e807f0d7200bc29185ed08ce1f341a88a990c22182c3078d0120f2134c26586db00e6470c79287cf00ce065c0c6840706ee04ac7118bca80cf470c1f08417082621141978f2f09fa363c8479157001e257c03389ac9e4b1f3c79284170792110418b4f25831a20843534a99805e10741a88a990c2a4802690c29506392a6620e807f0d7200bc2918d0120f2134c36d86d32432470c29187cf1532101c20a863302ce17ac27e921695330f841bb8417153206340959207208a244c6908b1f15962dbc59b8f2515d134869039045122646cc5978d2115b548664108af51dce18ca1a8c01709fe)) (q (ReplayFast.packedGroup 6 0xe5270fc09f005e493c70f85230b1a4444734cfc71cd2209a70fce1f0fb6493c2c880cf222a027c70f8eef19a200bc77c8ddf0f8e1f247668e1f013e493c6688eef005e164477c8dd30f8e477a8f3d1e717553be606780d70f8e3be288ad24f1c3e16f46f080cf01ae00bc3e3809f1dde334477c8dd321c233448ef4ef989123f1c039911521c13bbe35c848f0fba42c270fc09f19a2493c77784cf0b163be46e98ddf21b2497c70f4363876e0d8a70fc6eb24c2387c0f989a29c3f1bac70f85d50cc632ea930d0b31345497e927809f1dde133c2c58ef91ba64364668926923be268a77cc6b9091e209a777d24f0b22033c4d1809f249e00bc66890c30b22035c0678eef24be145c24480490dd62304936926121662f8465d4eefa4da1ae42478eef1f8e3be2936d26d0dca122492f526d891e497e7e3807324be0e32930c1f3002209c411282ed071a0c4c1294ef9871a09bc1358ef8a49f027c017924f0a4633fc6808fc70dae0e3c0a39260a49f027c017924f24e2436466887c724d949c604f8cd1005e493c86c89a32166464a937cb7d159a2ce45bf8d1d160d49b68ef90e0a4d7051432c85e6a4d3195c2f1519fa33e0042933d0b30112498a932c6551976498e37e92450f05498635c848b1f8e209c1c6838f0efa497e13589a2a49f145c1ed8fc70d720e341c78827028e1df4137826b23d9027e04f8a43249e243492ec7d510193b460478ed0a4b7481c2c8525997722f1c56e8b49162e495e3ae90f0a48f1f74929829f06310e7e1cf8bce9487027c9278a430faa45d2521c09f0dae1b449238d011486366a92acb3317762f2456f8b4b1e2a2c62929c7dd063549465608dad15c1493e923920ca49b481c8bb8d1b011a09f2924d24505a636d21cfcb3317762f2456f8b4b073e2c62923c7c7013d48de4748bf11c6948260f5887e998f49245dc414f863a0c5c1b580da813f47ec0a7809f2402185468086db0bda119c20a8b2f176e2b6c5b88b47198e47263e78b14998f38d466388f69c6b086471a517197722e145e38ba31c062d7a04fc09f23f5420e32985e28f6f1edc229505d8b7e430a706c3c91c193da67b48b329d5346e45e64e4b8fee1fac5984dd581a61642169c4fd05a509ce17382a4832309cc0c841b589fa06d269ac353062d290e8fc849114861bf4381924500de0054923808d0f0523e676985e2882f13f432a85e283231bfc4ae88f90f05048e59b8b49122e2cf204fc14f013e1054406881512f2282c69a81230f9e36343e6881f0bc6145c62384670322105c59687fb1779105e5df8bb70eb2105a0c8c467099e134c24686db032136362f285e90cce346a0c8c3972106059413e80b1038e064269ac09f101a207c04f8815101a17942f181650a2e01cc14a881d1d4106460928b2f2392064456d8bb7168e3c5458a4a5196fa360455a482996fe360455b42899c96244a13cc79705121e42124cb411b1a2b5208bc13900e5027e04f8669029e045c091808b011a1ae4233905d0bca145c0c48143235e02143ab86fb0f9a20740ed853f041e1b6c2bb86a516ba2e845db8b83178a15842528d350d9d048e334808d1a36178a08bc669011a41742f285171a361dbc8d7409f829e0924247809f0cae17947728be31d520456007813d245a01ca04fc14f0492123424786b9005e3b945f182790f9a3754376809f022e003c3bd922d24120bac37f80730b22294409e8114822f00bc0a786b90492123477282790f9e1f346ea86ed013e2f8c08181170bca20a490e89a2822f09f40a4859102ca058409185d4813f2f8c4308ea9001e1dec91692090dfe20c404f859100a2178408ac5d5022e04540594ea9a46e485a13cc2491dca2f8c8f1814f0d721dbc90e86ff1d52179440f87c122e20bd417782789d531dbc37f921d249a493c77749af82ca3aa2091c36d0246093c22544b39606344c58742498492195c0a789af1dc90abe5b58b631a262d32124c14f005e119c3e68ee517c60abc25986db09161f3c6ea89af103e20a42f0921d0dfe0924007922d057601cc8fb8f0b01662f2c071863517422e0c5b8891717fa1672785c16f1e1526be5f184b3091617944d7881d243a1bfc9268073249f48b4412524d80da04f40438278a3fb3c6453f51f797962cbc56d8bb7178a2d1c1cf8b14935f2f8c01788310ef6003c00889ae9bab37542f144b3a3f2290c9228010855f1b4c3b7921d1485092633391fc83232d141f18b12829f480448684b3049202344608d1b09ee374c40a8c7d099e132c406814f10be196415785e4829f4804486824911820f6c6e984cf1f9a02d40468d1b09ee20541cb84d318fa311c0bb84b30cd21f342f291f70dce06240c881431f421d5c042814f0256072c19d835b141a2a4c5978bb717062c545a3830b11de23a46028bf10d961b2460d9241844248ce07687de8493092492091faa2572c646c08abe84930924900890d09661b949198489101a4854895881f10bd48ce48683db2466178a124d201121a09246cd924b903e2032924c5fd1735491e0a482730aa2179a904d24509ee487437f82692411491637e82c70e05490e3fb8b26a483103432b8ddf0bc6179426784cb07b61a840c49214a47f48ec3ae923d8fee2cb291dc7f7165148e63bd8f00a46f1dec91ad21d010d48ce67f849707b601bc03885e91db6) (q (ReplayFast.packedGroup 6 0x290c13f8bd317ee0a54610427f89961f3c1158a43090200bc0c885ed0412027c139861b0c1e11842f58a89002e05240c487cd082a15ec37685cf0116023460480190d7209fc3c088311012469c15280df049e04945b88dbb165e2d1c58a8abb15f22e841f18a5c8af712042e7801708ce1b5441a8d65009e00241cb80df024a36da265c22b1486005c0c882730c36118410485eb0292023423e809f032209cc1158a430d7230246cd878d17ee0a5440744c79dba3da223ed2631b3509ce900822b84e61f1c0c8802f0f6630248a2802f03221ecc60490190bbe09cc11587b30996131c0c88c09078a0824291802f18420e342a9826708f908ae3d98191181209cc307822b013e0824291802f23f212442bd845f0bd605141e28c210f6b3cbc1c647b3813e0644291802f23261ecc319813f21511ece308928100e509ce04f82090322148c13986d723f217ac0b38073208a32ec1e287d51f011dd67e3814e84e708ac35c809f04120644291802f0da6302430d860f078a3e0442f82730f66131c26592810c5e1dd423ec4811ace11f23d9d1f9092215ec822845f0c5e17ac2a9814500251b4e0c88523005e1b4c039813f185d1dd693285528da700bc941819088fb3e440a2847d010908ae04f82090322148c01786d50da61ecc8fc84910032117c3e790a90eea08ac0b38145002601cc3bb82e91d4d1ece35c809f0412064429186d323f2124422f85eb02ce0514039927b078a3e043d987a31e5e1ed293dc09f0322148c36991f9041217ac0b3927b00e53b965658219160916a62b58438813f027c3e385a8813f064430a8523005e4a2477286e508fe027a772c5a90322185494592851dca1dbc5e9528583224a2c23091110c2a4a123bac77510621ecc2a9528b805e06442918615013f027c8c99111208a177c854528983221854243802f013e444429190a90bbe4a168229192a45f0894917528399764a069329044a4f7411465d4f2f84ce3cba2d4c1910c2a44442d48cbb08c2411490645a983221854017809f0b5232ec888870324cb177c80c45a98c2a16a4888525d8da21b7424c4661852a1c0a104c6610f9208226cecbbb15be2f0c5a58b191666477460e8e34866b449c1c842098cc21f1c10481910bba00bc19a8c090c1e3b44792928499ef212c67b4335841206442ed83351da61bf465d4335841206442ed9264841319843e381910cc21b4429186dd0932185465d81910cc21b4429186dd0932182c30a91110b1a1b7c1048bf704de0a4c92983348cc349ec6ce8663005e06442ee92831812198492e4d9d83224a046ce927b0bda119c17f8d9d03224a0c307925d0c6a17b42408ba117062edc5e28d9716b919863308c331b35478e0d28bd498670f146194d9d9b3a06449418c0924f6177401792849b3b0644941860f181249743338669106a478c00987771b394a1e0ad8b14a50b40646cd5283a4f6464a940d27b03221854772802f032249fe2ee9019222149ee92e80190322176c2918bf7036a491493b80130cd249ec93f905300da0a5431992631d973b2c407527f8cd209bc6049210a4f749740c885db248a06d400986690c2a2fdc888826f241949760c885dd0a4600bc854809e88fb09ac1ca419188fa49740c8466581b628d2330c6610cca004a93bc6550cb2004a936cb6f17022c4c2d98ab8a3470edc1b289ae9db71fac92c49af871a0aec2264273a24e09cc039438b935e3b6a0c8c47d032211846c6838a88fb0644230847d0bc53d8e7b191a288fb0644230801708fa49b42f488c11ec62052936c19108c211f46c68ee488fb064423085e9027e49dc93688c1005e49ec333801321d21b94373847d00e60f141728813104608fa890cae903d62b2a241c8150906448293dc19108c236348dd526d890a49b293bc19108c236348c95269877209ce1338272a4bf2c541f78b46847f099c11f82a49b1b23041699245002506466c6925d032134565bd8b551762345474b8b989d373a5c66f41919b1a1f1c0c84e1f96222dfc2d98ab6832332ec6c6809f1d36387c61485e30bca451c9348145053e1f1c28b820909fa06448704e1f9b1a497474d8d8d0f8e00bc04f928124fa497c017809f1c3e145c2f083db1ba6449c267859124e705bc812525f805e027c6c68e1f0dae49e48fc85170bc20e54893826f0fb640940b78c969d37027c017881524be3a6c8a3525f9b1a1f1c017809f1cca49fa6c6cd8d013e00bc9399277005e027c6c692732502497c017809f24f649ca940d0b30bc23bba93bd2790a2e448c93c85e11dde4a0493c85e11dde0e54137827500e605bc87092771abd4a0693a89a2a4ff49ec93ed0d921c149ee2f0838ea4f317a41c48702a4ef066405952758cd2051c5038d5ea4e7363404f914704de17940a285e309fa00bc1c68c29053e268c77e8eed002149c611282ce9b1b36348dd525fa1b2268a901c5e30bca145c09f80729bf32c441f78b429b1b027c6fc802f1b1a178c40f880d232536366c6813f0a2e01cc135838d078a464a6fcc09f24063d0c86c899524be027c6fc8d8ca4db49840395269813e451c930c3c51029497e3f9899ea49f09ac0ed51df9536294c5d88adf15fa056c58c511597762b7c5b08b8716322d2c41d8abe847f08fc1674d3d9a7a2b72882d105162522fe07488be9df312cc5834eef84ee) (ReplayFast.packedGroup 6 0x9dc32a86591f4d13ce27784f309714b563078be5001220543078ed9188e201c969c56d1e9d4b4640a91e501a22f92967c3e114553b9e7738ed892c707f40394651944a4a7a0bec8891116258c4418651008e05f24b0c7eb178d182602f89610c114b360488252a59718342b6869e98df31bc40652c98b86430a963c72f254d4b1610381d722f94b0e4268d688d731ae45e652c184de0e4a954d2b1137a267c13a811e8f571eac9548cc0a57f1acc6348092a54304fc2f4854925420e3a95ec2c5071d154e27785290f36154a8b9c267071944b630a8d0920ee20346608c6f02ca45ca345c68b038244b2803c013200d4a5e74f87731e01483e89383fd08a11ae68da920f0d724a5c90f46b98d72483c90f92bd25054a5e3968009257e4a5c03780711e9e1e948c052bf9812176c82252bd85e61cb494983c52569406e77e916513461cc474f84ff2222406a95dc09b012a29dc25284c2a5730fec95bd12725114a362b8928c97ff1cc45ff52b584de047c95789a2a5670efc91052b18f1e00443b9921ca55f07c413682a4a55b0db40e08454a55713fc51252a982d61a92953c4f721654a960b880729ae31ecc6b8800ea2fb45f475a529389fe1e3c369809ea50f04fc2f5517d89ee1c0a75ad17d00e5352e2b8928697ff0efc179826f03fa0a9235cc6b9241e1cb48da46eb988e204235cd1b5241e002436a86eb25261ae430a88150b2a05bc3fb8073078a2cba35cd20f19fa487c36a86eb241e4a940049293100212ec3c3837f1d6a2be45ff909d17421ae48c7819b08121e3c8c44bffa41e1b54375800925263ad457c837f254a200425d87871a962e8435c8bff231d1ae656d8f95175a07ac5a38b71176e2a4c5068b151bea1ae410c90f1211611dc3b588f711fa32b44b7830d0b5615fc7c94eb5988e4a444078c090f4609bc7a98bf71d694a9667e86351a963aa400484b1243e4a0c1e2826f023e268c7328f5317fe0e4c0a28c10a2cb3bf48b289a297ff102c204918909fa1dc45ff8700a54742cc73284f7224d068e02f888b1286068a831c76b20c5068e5ea856503454a861fe83ff23114a7e8889146896313fc258529d9f8e4a2294dc72f09ee15bc24486130a514a6604b809908694a5e891872d10294a5607c8b2681fb003c07e52938e5a13dc2b786190a51463e9449145231d4a466238814a51f1fac54b5289871e0e3409f9288a0131fdc804528d8e5e0024943528b842e1db436550bb87920fec85d838d251309bc03952878e5e13dc3068528a50b00dc01a86cca50730248a34d4b8c1e352a7a7c4f70a5111f62dd847c9b67119c6d98008876b222c1da8f4f17a9241e1498906a5033d0493dc1ab0cfd14d629a9068a4cb030c1d38310a4bf062492ec161038546ee2ca85c31f4142463059090a2c72ca43b38b2a8dab1b545e6504f819e1652824d049209d1b5636a921ea09f080c6048f9ea0930a7c39981fb188e13dc8295035981220527eac6590bc91b5690886d50e6646d27ccc5c317a13e464428f989e5f1fc45994a4381ae290a0bec18502fa043a765c6b700113a9e89391629d0746643ae8f1a9c733c6c3f58bb9162e2d243ae90e69c1f0ee45f64df5a4be2f326ded1110bc9357e6af8c2884e709cc5f04db7802209ea36ac009242246ec3618bdd065e1b545488da318123e7c1e3807309ee43649334da3853e110c9408f9e8dab1b543d18d89943e1bfa197c32f101934d63f98b7e985f08646de8e0e859f0e54167814500212f76668820318112a4627f84650dfa153c9314a5da16609dc0ed84fd0dfe0b2c3c14a43a2221652258c4b108c91ed62f285e3027e13cc03947b3828e30a480c838f0bd6444421e81730a3218ca3c6c5952092163a3c0cbdd01111bb61dc8e71249d135635284d50d451b8621e91468da71dcc82745cfa3863a0a21ec60d087915ee3f58b5e88fb182c2c744138b1e165406a85d485ff0a7c888427389f2022211fc4f9002508ae0388a9084130e3c1c982c504f5064614f83de813f004c0a285ea805f2d845d28fbd1791002600487c704e60024104809f0322148c115849724ba0f6c2f5861b002e00bc23e40d99b462ec2017c191001209cc2098c088013027c11583db0322148c24b820904e617ac604861b0032005c24c84d3099e17b4233802f0f9a036454481490116062400486e705fe2fdc14a82910526203c41c823f1a6a08bc129833b06ce2dc458a8b4717062aec59783e30b0203a46fa423f81be04945b88b4715f22aec81a8b2e8013126423388350dc200242e740d9878a41146b282fe805f027c11583db0322148c24b820904e617ac30d80170bda119c0178149011a036493182fe81b3027c11583db0322148c24b8273005e30246cd8bf7052a3b2a017c09f04560f6c0c88523092e082413985eb1812036471c802f078a41140a2857b0dce18bc2a9801305ca08fa2bdc09f04560f6c0c88523092e082413985eb028a30241e280d91c7200bc2bd880e8d73292c5498bb715b64a1c5d645cf87f22b6c5d68d8915f115ee3d187b484e709cc3e386d3013e0644291822b04e6497424b801707b6082453a85eb0c2211f2139c7b3240108ae13987c70322148c104809f0456290c230827324ba005c2f5816708fb0524046847c89971f6c3ea8fd484ff059c2f54273899606441398c090456)))) (q (q (ReplayFast.packedGroup 6 0x11bc011830b10d632bc477821f0f163262054c3e31ece46d40618023111202a446c81ce84a34804604873b1ea60a0430d85ed168e0f3c90a8b71176e2eb4597827f178a2a4c5258a0d0bae48947dd8ea109fe097c4d187cf0f9a029458a825117060f8c57c8fd107323d9c061932701530e641f183f90b021abc4a2871917e224044448c1b01520e0a994cf67018631541fc9327804646d2128c3cf242a4c5437286e70f9a09428dac09310fe23bc8da88e89bcb30145f88ce91bc94c86604880526414c965968ac51af62c6a991cb45162638d456c532184061b0a98fc61525414c760b081c6a637023400b84f9029217aa98ccf9f0bca0a7c0b28072a62f05942f253158c1e20dc20d51bba376163a85fc81d1dcd3a5641c8f5c8ba73a5494842519dce0f3c60486190c36201440481fd00123d4c98a808d0af242fc5138085063a0c5c06382510ba54c560fe922d2612003c8d352258836302430d92251d39485630a85e5242a371c2f1813909ee2f948d753138a9e152c2328088a62310f42f14ebd8ef23af2987c43d1c32178a986c1ff1e914c2e90e8115010d4c2627e8a24a60f13f451f5305895230c21eecc07052a0f72981c18d032e04aa81bc361206d304e27b8c12a6030bc422552fd8a4e178a97dcb731a322bea97ad2f5176d49fe41a912ca4eb12948cece35183a351a412c4110f6602120c4c18902c220928b2c5190bd509fe1e792fd25e209fa80dc40f21d230242ee90188f5330243a2909a84ff0f3c97e827f1c2e464c3698e9f027e281a3d1ce170eee103c80d927f24e909fe1e792fd179609fc3d992fb0f521e8c8b2919c84ff0f3c97e8bcb081e10448c4919d09fa4bdc13f8be28ca313f432852ffa3723b5a97ed201079e44f48dcc72d23714bee418876f2339434e1d190d2a5f3190c5ec52f79d3e1e3a97ace3516294aee54392bb14dd4bce008801312b14bc68748c090e8a0f146b252e5a5ca2d52977c7cd079d4bb632b92eb8c1e106a972cba71a262dea971cb6b16c6337c5a652d395a62cfc71a8b0ca56b103c77e8086a42b4854950c5e504fa16528dcd1b92541363627f8d8ca54330244bc51b980da1dbc75082951ac9290e0368a42a36b30145f88ce908de37922e9c5d309b50f3e1e78bcc9aaf034c6ab42a9980a38143b086cb05521e4a10ec21d0d953f663b087891fb22f52852c26f0a861b565fb899e836302ec011417982f206c235cc615102220341e18c470a4a146c258d2070b290f3e1e786d517590f3e8da86b924220f3c2588be50e764294030921f0c364a848a350a590be487c7d3cbe50c36169e606881089631ae490883cf0b4e12c262ac6b100461aba2d3c0090d72484436a86e718aa169c90f4c55879e1ae4908885f07a2487a1e7cbb70d722f143ae8fa715f20f3c90886d50dca42943838be50e7646e495a85bb1bc211f47d080cd09a611fc64089a318aa18d43fb881b165e0f8477752b597062f940a887070ce22aec5498a4b141a20042eb8b71256a27ac5a352b58182219423b875d256a254c4c089990c9e32dc3c982a905ba22248318894a56b0d2c0608c6d195a34644eb8608a373194c941921ea14b484430786b90daa1b9400492d325ca2052443c88712553a9e7d085908b6f14542bc85450df9150e137811e87a31864891880e879f0f3c8da41d98586076411743cf976e1ae45e2875d1f4e2be45498a4b141a1b5437386e524224b8c1e78ba10bae0f448dc8b830b6e1c1c39c8be502a2186c0dd85430b862dc46f487f7095212ac597813f214a3a9c05a8b1510ca4ad44a989810b3a30c465b52b588ee1fdc4ba86b103da008c43880ed015622ec72c813519da0604544c9c11035150e9719211176e0f442db8be50376186c39d870717061b5435c86e70dca0f3c8dc8bc50eba0db4025812d025602d406987f716e237a459788650936451c23384db0a86066433645b78daa1ae437386e524220f3c00487f7165e46c42d3c3bd18120bc454892b4896346c490f43d18daa1ae437386e524224b8c1e7836d009616dc2d386d50d721b942db86e724224b8c1b6804b001212c41e886b90daa1b9c372921125c6002440a84b1896218646048c7d05e24ad490f45a78e722f9430d81bb025a04ac06981631926169a1e8c3bd18fa0f4427b85e9240e2a240944fe38fe62e722d3c5790bd217941ed85a69973051c04443cf86da012c30788510382172465c84d51fc6195432c90cb079e00ea971d2e323694b9e2e1858e96db2e745b68b7f0c82283c1f9908710360fc477d4227844e094a971d2110daa1ae437292e325ce217c90f8c0d22464ba630c880ca5cf4b9c606921ea5cf183c00492d325cb448c90f52e38d724844971885f25ca2f9430d8810a5cb203c90852e3a422183c9718be50e764b9490f4c559382270c4a38da11c0a3152972c13f228e195432c918904ea0e4a971d2110c1e2052970c64121cd4b7e891923ca5bb034c6f04c558f2215543ae8db318a94b6e3ae86b112e625d462589990d9239743c852d597ca2052172c73b00a20b9475087030a961e0a7d3d2110daa1ae43738fa725b246d41e688150e762f9439c8ead243d3e9e8da86b924221b543728ee710be4b547d3921e9d5b04fc7568eb4a5b30d841e6922118114b5e4288d689f4f183c037929100da463c75a9147058a) (q (ReplayFast.packedGroup 6 0xb7c5f489970f2d1d9e3ea853b9f02105462344d581522294665853b1092183c6b4880d0f560a8c3b38e3f07ae1d3c0b2816b0bce1a9427e84d50aed1d9e6b4860f186e31f229dc0a90f9214ea374d257261914ee90588a5015214ec37186df1f3a0c8e98691e913f20c8a29dd20b1996229405486e90dba1d9c4158d9b1d5e14ea3b3c76717691ba63748f9c90ff2cfc5938af117622da45cc8ab307d23db2288c75d10fe22148f784750ac214448f849f990963d746cd488593f229fc5a983cf16f121fe5a68b6316ce3a5c971482b81f22ca2005c7871056366c7578d6301f247d44f08a67164228a45628a9d164a2c6c3ae864105be37a4255888500160e5c40a8707264a4044678400b85be0d2443f85ff0bf6002a43fc2df0692190443f8cd308ee002e6b78caf0e36002a442c3490c8217b4604887f10ea334c1408477111a22144538031047a233c4668c6d18ce33a460c83f301e23962713c84925d51d9e05486e90dba4c32374c8a501521ba442387672586183c3d5880c8ecf02a445286e9108e332c94a91f50ece03e42f68b21163a2c9483b84a50c82458c6f44d1595fa2d847138ade8ecf47d407c8b21163e2c743b38b24999722940548fdf24164cbc96c86e3217e3e7449cc9391996345296cd32b1f39438e3fb8bba9fbf21243078d69101a311c28d92fc9a2b0c8c68a4ccb90964b646654939a65a3b9c757884923d20c8e9998b8716c22dd45a58ba516323da423a84a50ac229f44a48fdf126224bc49c85ed12ea312c43e86af18e21b2419190e2a6671d743fb8b21163a3a6c59253318eba2cd459c8e9b167944ee994884b06ca44ea995d32b1b354cbe05488a5265b4ca4986532b8152229499490bf1dce3abc424930d0f9614ee29d8b33158a2bfc92b8b1a8a7714ec8e6cba515a22c2c92b8b3c8a771ba476e8cd50a763d163fb82df142a294c58c92551c6a0d0c1cd839d11f6369c70282a9122644e470e4cd58fee2b7a29dcf450e0e1c6c38c91cd043238d478a834307c623dc47d88fd1b4e0e5c1ce8975180a25bc489881519aa32dc9428ed51b5a4a642f6888b0a763f628e6c7f716313b765a58b3916022b1c7b08edd0c824732994c84722f23024898512fa25e204250dca1b2115373e6e78cdea64f1f1c906530da47a2f22985ca11152e2f1c5d78b5f170a0f3c97dcbc70eba2f3a979cbab0eba2ec26bcc09104d201446bc52efa5f62af2974c5270ea9313e0f580c1189d4b6e38b90d2a44b2dd44a68abe9a7b2ebc5e78d3d25b5485603f87591785482e3e580a8a36b182c8cdc5bd0b1d336666c86c88203040405951718fee2f2287dc47516c142fe3e480a8879f11d466f8d5513021c6c38c83cea0e71f1c764502997462e145e38a97149e28445af8475094a15845349171129218fc3218931125e25d46258c450d5e337c14690fa9f77003c9794fa58fd62eea7ced23b1775229605487c7114a482a6ffc0d506d617146ff4de59b7e26023dbcacd16722bac1a48d9e832f214c36e86df009e0dc40e085cb02561a9c86581970f6d33260e085cb0256432c0cb844e993311d418c8317016a077466448a581521f1c8cd47678c82364a1e7cc6d079e1602372d073163d0f3e1e7858489cb2d643b38b6088bb185420d44158e8e4ba21e7c15d0c110e8619f8af8815302a489e425181d20d1c19441cf83fe0a920c3c561176e1d645498a4b141a2e0c66f84a5130e36846f48c5d12de266c321863f09861e5c7d2827922da0b5c7ce867e815302a47658b2f04fe2f145db83cf24021ccc20a86c3168e412457c8399030e2b6c78a91c8830f1ccc361930d03ea302482984f7263102a689e80a9079e3a5490041779e823062054d13d2402073c1e790bf015248040e783cf176e2eb413f86e5165e2f149778b8308ba2d1c57c83990ef61de48c481770eae2a4c5258a0d0bca178c144813909ee1bd40e587cf00e6002458a8fd1050246ec1f1818716e209443ef8d0f0d9211bc23b898110d632b41d0888c88bb2e0c5978b4715f20e645d68a93149628342f6861516e21f3c58a8fd107c61172054d201039e0f3c85f80a88513371c91585e4815348040e783cf176e09fc3728bc525de2e0c5978b4715f20e645d6870700121c6438d877b0ef246240bb87571526292c50680a91b8e17942f1814309ca268c0e587cf162a3f441f191bb16e209440c387df0d922604656809307421ab444688a510d5061e16b8221051210c2054cb83165e2d1c57c8399175a1c6438d86ef1526292c50685d70bda18545b887cf162a3f441f18251236a02a435682d7030e16020e7cb2f039e3b5a481c5830f17030c0d843f9968e0f8c8e441cf879e480474a81ce84a303b405d9028839f0f3c12885e309ee48042f28be31b8e09fc373841b07f22f94403813d1346073c0b181f30639073e1e7825117c648042f28be5027246241538707168e2cbc13f93150f9e2c542f184e5025e48545b88ba10dde2edc5d68bc51526292c50685d715f23f443e68b8307320f8c22e878b10ca4afc05d81ed039d1e2e237857f061623bc6f288e888bb3d9c05d932887f346bc9859188839f0f8c0e793290bfe17ec4448c5512e6312c5f88ce918b234c444a425f87f231520e7c3e30e3202a42ff888d1112236412f92bf03ca073c435838309521174481425f8afe) (ReplayFast.packedGroup 6 0x23bc47488f1195a30946028ce918f6244462c85851ea213ac358871b04be161a275c1ed0d5a0aa42c341b1873206c447788e911e232b46128c0519d231ec4888c5518b23c247a8871b1112225412fc76100561b2a0d8c39906160c240f681e5036213ac38c85fb04bd13ae1cc8889111624ec43184a90eda244c7a884eb130e1b34364802b10571d7c5ea44eb918a22842cd863f09d51db62548ced1b42228c62c84ea8ed32f145498a4b175a1c2462a46d580161b5459746e987e21db440d46d580160f9c2dbc5b723723f722dbc00b07d22cba288c769083b088436543e980163b5a1f3c00b165e002c8ff43238e561e3a005d3271c4e1f24486932725c61f1c191800b0bae02a440082b3261a48ec288924285671ccc35e91e90d7d002e971890d0f8e4c9c054800b1dce3f4c159836b20223024404880506320c5c063829303ee2fdc37f808708390ace99392e306463abc486923d0f961fdc5948b2516422c6c5528aff0eba190462b90e680170c8c3e3932725c63abc48680a900161ccc35e86bf091607742db82b305ca17349868a1f0dfe1c0c3ab854b0e22138402087cb01f22c945908b1b158a2bfc32082df21ce319c6b18349119a08f2159c7330d7a1afc0ee84671d5e1fdc58f8b2516422c6c5528ae30c8203041a58d2b10ea253c2f688f321b63e7a005c4bb06461f1c99392e31d5e243405482b305ca4a5498680f910562c6c56286e900150ace19187c7264e4b8c757890d01520fa41598b29140229045438b6b17362d045be8af307ce2ad2159c3e910fe1d743fb89e114ce2c7c5148b2516422c6c5528ae30c8206b4060834b10ea37a42f685ff093612ac2f1851507b613740208111115a22c44558c6d195a301463389d7196e0fcc40d82b30b0d0fa61f48b2c86471f1c971890d264e02a45c38b75177628545298a9b174a2f241918fd317621b543d58b610bfe17ec2528a6908ea29f431f8643126224bc4ba8c4b188a1abc638905119bd1b56054932725c60c8c7e98ee7121a1f1c25d8d7906d640446048809100a0c6418b80c7052607dc36a4fd38e66412435f4d798f8e2afc99392e3121a2f245d28b75170e3abc5d887cb021f2d2c0d68a9b142a2ccc7b48b191a9e0d1407488f711fa369c63688b312263c24087815508663ce47e943238f8e4c9c9718eaf121a02a48fa922505ca0c8c399905286471f1c48680a9264e4b8c75791f5244a0b945dd87cb06450b9617287330d7a1afc24581ff18124c62172c3730b9a1f2c0258e7d1d5e404430c861b1812202440282e5255e16dc6bc84e307b61c0a995cb871776294c54d8bc316962e945e48b610eb212947638561238a33646d0863f0c86266c01782df05ae362a808c5cd0bc61454808532595de2a8457080e91cb13c865c08ab9087e3c82528ca51161d4c5e28d874ea60b2ad455192fda60a1b2a912cb7525b22cca3d5cb75244a2f221f4cb4507d21eaa96ccb87142a294c54d8abf15fa2d2c5d283e7179148965d88b8717762e944a48b60a39f473c5ba490d8f8e4c9c05484d7908e4b8c96187cb02271cb4423880f20ee302414a8bf70c1e4bf43e4829b1d7212e43de8773053e243426b8e7d0b9a08b43f484df0226047438181db0bbe02cc01c44d7908e41dc396880f18124ca430792fd0f920a6c14f83970bda33f496c80f90f8a135c19d8f890fee489226bc7e909ae097297ec6190c363024660880f05364bae3e28eb90ae94b8e3e38d9aa5b32c945908b1b16662a9469d8afe9f533ea46528eb0a587105439e89dc9cdb39b45b150ad83f642b2223c44704b548c6918850f0c112966060834114b135ae2e68d6aa4bb21544ef82f709921f12905c5cb2415495e2e5836b0fd14936352925d0bcd3ec639586bd0d7e47e47d8520b86e61fa27efc5e50bd610f48fc87410d793db67ef8345154106f642985c70ae61fa4353869f1ada06f421e8c430e9a0a643e243e7873206b4060834b1eda34447b383e707ca23a44788cad19d225bc4888e41086e2f5416e8f40a3e31fdc5c350538d7a1afc8fc81ff03ea414a8f7c76117a906be3b081aea3d347e48d9d245013a1c0a0bfc17f221b32946a74cab90a6171c3f48cab1ad93c8e42b85cb1e45117e34b845f09c542fe2f185e507b602c42e3804b1cde1a742714d4f868a353a808c3db09b2118c2a384b89957214c2b98cab0d3e0484642845f89c2117c2064d6d90a615cc353869f02da10f40e1808d011635b47f1c7c50f861cc43c24e9181d2086464d469b8d5a0c3a105c2f704b609740ea910d041611541508e9088a70bdc12d825d03aa08bc16582c90f861a6c2294fdf867a0d045534fd3808e0e6c7e949b9937221f45424fa597461fac5d24d1d853e01ca0b1c0af02c6036a665c7df0b352b465d28ad1167a2e7468e8b0a995f3f8c5d24c87986e321c3194c378a4e30da643c17302da1152624ce9f0c6630de28f87c487970f2c6244be99f4a2ee2452d1bd20f102a605488a509aa255430a87e10b2217942c7816300122f949264949894a15844a44b698ff62eca54ec33f18e9221656c8b2d176a2eac57b8b45190e4c8a3d5d1b316dd135605487c70152229426a87ab1092183c6b4880d262e323a3d5c8a5015213543e4876799f61b4436c86d70ece4c3441591f50eba03e45908ac5163a2c9458d84a50ac2))) (q (ReplayFast.packedGroup 6 0x12a42aa855f043a137438d846710c92da6773831910120c64533ce67188d25e641a9179181244bc4bc4407a2c2043e0d88407021d1d9e58c8adf157e44ac10c834701d23412203c4070ecd27868578bc8880f1f1c49c83770f8e101c49cccfb1d5e44ea3b3cae30f8e3e22087c1b1021e2ca48718b2915e61fc45dc88331dce2da2087c1b1021e2b8c3e58b21164a2c6c53389e1001618d457f8767165a1f1c599875d07de206c4e08ced1b4239642cd84ab25f91d9e99490731661043e3e587c723e21f1c7bf810f0362002c71f87c71f123d747698ed122e23b7466a87671e8a1c1c79285d28ecf36747c987f321e22c42087c1b11c7e1f1c7c48f5d0ece043c7bf476786d2002c7688767040242b411782551fd60c5a087c1b1001640ac71f87c71f123d748b889390976063c3fb8abf021e2ec27aec7c715313aee1cf87f124b133366c08d951a9d216616f8e35068623ec47e8da711a63014462891318b221646978ccc9c7f1f1c54c93291f1113ae6fb8abc84bf1c1c3de41b18362044c597825f0cae3f7212fc113165e13ac12f4cbfa3fe20e43fd8f5d177d097e0898b2f03623f743f88e171796097c3fd8bbf0e6648b4604924a94532fc46748d312116166c450c21f0fbd0ce61ad833884bf044c5b88ba1165e2d1c0d885d71fba1fc45e592ff0c6a334c3fd88a104bd27e630788490e6620323d3c36f0dc61fa2224c5c70dae456a21dcbb10e662f0a1c5c13d02e909162e388530dba1fa42b98c890f8a1afc0088299048a0812089c1b10226195c7ce81b10226195c32a86590c6a10ec5908b1f16663cdc22488571c96183c67d8eaf19ee33f496b8b2722c61c1c1518c7d18a64c5c292852107162c72224c2a716662c7c1818b1b1c96183c424880d10220a8c1eb815102d6112458e8d1312ae30143d38cbf16591e9e3838b1f1ffa1cb4593916318a5112638388491666299c4f08a290b8e14dc3548b2d0aaa1d746cd8733164e1e444cd8997128e368463386af060a418c1f98f86887706c408986570caa18d48dd89f90f4d0e2e32a85c70d5210ec22487e90dc61a2c2f484b9002e0e2a3d3c8490c1e203440882a3072e0c0c71f83d702d648543d392250aee1aa42e591f10fee2d8485b8ebaa44b21242e387070fee366c5a587331762342c56f86e322b50dd63f487cb06e94856424860f101a47a63968d9a8a6f171c29b51bb8362044c8d1c6571531462e2e3857313be45b602690c084170dbc10589dea2b7028c3f44ebb9696344455f4c8990a61b742b98c8892930bb44a44e8990aa0dbc17b8ebb0cda066c7444e378f8638dc3de411382262ca43e390e28227044c3e3915b1c132ccc7258eaf1c11456e3e389f91531442e1b885cd20e13df668c8abe89af003c00984d6822706c431a81131efa2c845968b1b0f8e2ccc3e5875d14ce278457f83ef067a439c4e08da719da34c419283270b36088410f9232a203255c25291008fff1ffc5ea50dba46e28ba7bec1b1022640ac839863506061f1c7be80f921b6063c8f890db020a1fdc5d28bc916c24cac5348bb10ece0aca0c7c5cd00961b8c77f866d0332063c73750db86061fdc96c50c9801e004c00889709f0b16cc7c28c0e89af00444d64113836241cc31a84d716422cc458f88471ffa2c9c3e38113232a2c744a984751b2625d400641139ffa1b7408944d7a0e60c0c3e380f90dbe135c7be41138f96044c6cd47b7969e0e643db50b7a19223a2815c7c70f4d3ff642386d125853eb660c8c5498bf3bec33e49498dbe1ef21f3c2f103fe23320d8c1b107ce002c90f8e27179924363088fe48b6f138462f84e28363002c59781b109d71fc44868bca87d33c24182888b1e823eb2182c71b1ff906c60058b2f0fe2002c5db8b83165e0c0c2758b5d094a175c5a38ba116e2292c5498a0d09aa2f2c2db8bc507d21bbc815847514fa2524498897518da31142c280bb02ba0c140d8502b97960acc5d645b7801616dc59749f7804227da08ac1430229007e04b801e9017202c7624f938f0e4852681d1751a053dee42691791c8644c26dcc32701de03b48c54993932636e27abc34b1ef50ed694c83b483473c640d14ebd868240aa43fc09710fd27de78c8f9290b3344c4fb420b90b2082a756cead00e535c60a38d7094370d2c7ab4695867a286a08acebd0229117e34a845e8d171a3c3454ea38c2a46ea0cbc1971e4530be1a48c2e935f0ff44d7401f803e45b2405c80b1d45349e37c8d2698d72154635509f80e2442a605c2771815334e2ff8cd29ebf0d647af5069a64214ea829c3fd234539a60388e689aeb17bc6ba4f2b9a063caa828c5bf25b9355e30b8d56a04701b494b4f6d8ef64ad2263c37f098d3a562118f6c9c4f195c98a465d8c2a163a29ac5070a69196e32e865a89f7023c27d4d798a0e41a26b1c58d216d20be417915a9997118481149cb8546427a486c7fb177e1fdc74a8bcc843b222c4448bd5043a218a466c36d1395228e7ed847a8dab1ccc35f44eb8daa0f9c00580a916e22e8457c8b471fba0e641f488a309d622c606185ff1ecd228e57c88a18f9e3f4243fc1a50cea332a3b6c6430d9b069433d421d8ec20872275c6ef07322dc42eb825f0e661afc35e81dd08ce122c18488f118f616042f6931884bf2f141cc8b7117062edc5498a4b141a2eb40d880bb0616) (q (ReplayFast.packedGroup 6 0x391c0c2871b0a2617fc1d380288a27190c31f81ad06960304444888b112a220c16b80470f2e04443398fef115906161a587910f2619cc16b818489832afc14780e91fc10a3e00e8ff70b3907464cd80351f263f140e886410fe6334c50283aa83a3266c7c98fc51c8e263401a8a1517861c240e8428d897608c44a38ced198a0a34172828f0c8239643ae8ced1b42316411886c90f96130478c899d1f8913066d0882526090a3e54d8825157d0a366d08f930d92126c1468641051e1fcc545428f99da16746d086c909521b2c62c8947198a30c43f987cb16210a364a38cc50dc612ec1188a9b178620943848abf0d5e012c2e689fe834721643e38063032a2ed421f81a315b207ac1468d13219e3112146c349173e10fc6698a8f14122f245da8801051a244c4b589c10fe6299c40d84c1051e1c9c2868513141d13060f5834919e235bc4b9897b12fa0e946748c7b11ae23cc2cd8f091b621b1c44590f50cbd0a360f58a8f1412251c6d38da10d66418c2378978834706543e38859173e10fc6698bb5151e28245e48231140e244c4b589c10fe62ef40d191c716b6166c23a8f3512a6255c4ba8c6d126a1abc6228d2b09820a3481841a3832a1f1c21f8bb517921ba45238a09173e018c25d8a6710361dac1728ab9035a39847d183a503450b96371818f05c9299e3e59104940f2a3c5048da719da27de2cd84ab095225e645f89038f962c4a42cc1950f8e2d8c5b58b6710b22dd246dd01319e121665b7875d0c822cdc53989ed114227046d38da1197a418c2548859117f0fbc19e8db89143439c42cc7cb160902fe0d6876d1df602fc45f8582817303a44a388af19da368435789e31b0214e4365846f01724be20c2c1ad01823fbc33d88ad003a04440c29154904b385445788ed1ead00d601b8033006a326a1e8c3d11019018e0318afb0fd6072e3e38afc80c706543e38fa503962e145dc8b73169228445278a9725f62ebc5e38bcf237a334c6f483ab095612a46768da100c632dc61884e78f960e720e8c7930f220b7416b85590a6a190c6698de91122017c25488dd127e139c379826103a200043658ce318a914d62ac875917aa3bec46d891d0186334c7d788650a6a25143798c4b03a22fea3d4c4110f5114c62988147140d1ea60a28eef011619a4412856589fe027a298c77b04ea3db427f8704875737a4255896b1336270484486e907e6225478e888883971fac7d28b7514a62a6c5a58bb1179217f41d48717100626cc4a38e151bba240c64f4195821e065442387a9213106563e38d2d032a1f1c0878531179e2ee45b98baf234213f40e585ed0bd204fc97b41cba37a2a5c5278a1116922e8c5e78b850f0e1f2c2b28b16832b1f1c696810f0f8e072c33681950332066c3e586350f0e0eac5c28bcf17462ee45b98b491422293c54b8baf162e46842b28eef0bda230427f8ecd120a406453680b283971f1c69687c7021e14c45c28bcf17462ee45b98b49175e46f48d081cb0f962c5a0e5ca97149e28443c383ef0aca17b46148dc7134e072c39089c110361d5c775806d228d1c8619e8da719da34c484583272482166a2b2c33d07de364c390896b138219e43b686e910361dac44a89410aca05644a28bf11452000c6dc47219c2a369c6768c191a62422c2cd8221114114c63e383ab8fd61e1c5dd8b4b17623f845ba8ba5075217f454d8a53142a2e1c19e8f67116221644b589b30eda200c1d585310e42222431f889504420fac84588f7195a1c9418445319b2619e428689f70a6214b46f4485996ea2e942fe8f671536294c70a88ed23821e2e3c583088e4713f494392f68ba7022c0a285e50bd6146472a822b0c660e4c0b88d7109aa140c00c827a89ab13fc13b8084880f171c36b87e8873b1fac58b41b18b96432a005c1b115c6002c32b839d06ed0e6e42985c70ae61fa485390c0836306c4005865707360e7630788491db2366a1cdd1a3001506c600586571f11043e0878b2f1fba06c40878cbf165d06c60878b2f03623f7215ec201215a0af215ccecb0d8506c608781b115f22cbc2038bcb057214ec1cd8e1710461fec5df873310b2174a1cdc10f03622be4597840717960ae426a8fd31dad0af612e8259057a08ba15cc10f03622be45b88b2f080e2f2c4bc8ba117062eb43fd8bbf18460ae431a863f0c861f3c5a38bc5165e2edc5258a93141a2c543918adb25ea3c5447b88fb073a0e6c6368c051e1236b444591ee8e472d1c5978b1507c62f145db8a4b15262834391833b06ce2aec0d68d4f01d20e0447b88fb11fa369c05c80bf18da301446289131e12167c21a84a905ba0872391cb15168e2cbc5b480b507022aec0688be514ce30244049220870306b41a28d4f1a82278a15cc7cf021e2dc45d68b8303622be45978407179625e45e28ba1176e29a45ae87fb177e308c5a38b15199a2aec15c8adb0702199c3348e171046216439180c701a22f9490e8d8d13451c8e1b392d107aa311c39184f71cea02c42f448598bb63024402923887032cbc5b88b47199a2aec1b38bb709aa335215ccb1507c62edc5258a9305be4bd478a8859043223ec1c08761057133565978b47199a2aec5e28a6916ba292c5498a0d16d2012c05a80d117ca33542f68a6794ce205266ac583128a31b46258ce912d216742cd8c59210e1db433c80ed0936) (ReplayFast.packedGroup 6 0x2afc52b86410b3612ac25488bf08571f2c55144158f9649421f4c863124a001c451855f1bc626821d9c6ab000e084c6cc86c6875712a4364428d9b4233b46d38d310d921b2c62c84a917b10a1e01387c7051a043c5f380eb0f8e33b46d38e15004e322c1d5828704b333b46d3825887573854400891708ce405c78d82b58da23ed20d4c6d103510ac66d082131b4e086469886cf21160fac3ef42ab827e0e52146caf715fa3ff465842879ffa2a3c5e4843f13ed096654b8bcf237a166c3e584ab095222fc58b42178db2173473e804b10ba138c3d786bc8353119c7da8cba8347155c3f58abe81d7009c5b580eb0346270412c8b3716ce06a410b41a3804e03ac0d18b6b04b31d7410bc7c716e906a632088a083471f1c59b8b751b42369c5b58ae914e627b43e58b0520c61b2425488be832b20cc0c1cf810303105489140eb96de3ff47464027832a1f1c0138a5f144627645798aeb15d22bbc5728af115ee2bf47c186411bd203ac4b59087075503ae25484ab13b2297c6768da11cb232dc61880638f962b82013c1950f8e009c5d88ba7167e46b497980eb1382439c03140eb96f62a0c4fe8ba71b4e33b42cd84ab095222fc031c7cb1619009e42c81950f8e018c400810f06fe009c5a08b3916962cf44f28a2d14d62d147b0864103462b1c0f580eb12d6266c4e09089103606a438d8181018617fc7d7867b129e055c12c418183d619046f484a90956222c448888912120ecc0c08bd52516085c1588981131222746568f8b10c506060c181811cb2255c4ad8c051126437a0d4ccf10f221e4c4b9897b05560b6c6748c7b1cb23ebc0c18efa81d719046f484a90956251c70a8ced1b420c147df83e91f5e39649458213111a2f54075886a8347009c59c8b41032a2d1442c8b3d0f8e2d2c7b086411bd212a4255933114d627940318801021e0dfc11881a312d6266c4e090890fe6206c5a182e5154e03040d482870f261c6c4488909076616cc014428785560a1c43441a98bfe06a433d428783da0c14143897d04b323cc18741a394d627946768da11cb232dc61880298f962c02013c859032a1f1c031802913e229dc51b8b7d16f22e1c5c0875d004e158486b87070e321c6c12c89471a3e068a12cc96b13361e5c16b81d10c8e19145ea9281107907464e0899b12d60ad433e41a388ea15844a38e1511da24cc6228a7d098a079424f85810bda17fc7a088151112220c1cb886320020112013c19500522e045be87c7170e1d7442c8063004e2b348788248830b13dc95381d0804f2de45c38b4f0346270412c86450c6a08c44cd896b12262e045be875d146e29dc14681ab0bfe0e9c33f855505322ab41a5802703090a66371804b0b9a16dc808428d96f22e1c322864717022df43ae8e47146e29dc4f8883d0f2e1e4c33986750e121c6c5b68efb05ca0fc4556834b086909665c08b7d170e1d7487382498f962c1a0e8d0d91361068e5c08a7713e2251c46888ed060a068c566834903d60b7c7df823d24ca222c4418db10061068e5be8b871702368465b820f169e08c437181a300960dcc0c7825904b6404414c8c0883472de453b89f1104a2ab2014c859032a1f1c03181a3005228045208b9b1776190466981d115aa0b7c124828d12d6266c21590891ab21d943b1876a851b11d40f5909284932b5416f81eb06922eec3208cd3150e2904500828d122625ac844842b0eca1d8c3b586b112e625ec4be8ce918f622cc46b88f3047a092401880c113de275c2c3424995aa0d245438a41140222044418895111606941d282488ed71c6c3c48f3d034a19f2215c9c113360b7c32083f310361e5c6bd83f10e363bea146c2df03d60d244a388d111da3efc4f3823d018200c4883888283a32e6c5dd864119a62904500823103a21584146896b13362704844867d034a0ad43b287631e7a0b7438d8d58856b206c2158796851b11d44a38e15126633b46958585098a3f5c05d80451102218c0f28c4483a32e6c5dd864116ae1fcc5d982e5156a0a3c0748fc08053043c5f381a310b21f1c031810f006a00a43b581d10c821d746698a69056a25ac8fe83aa83a30a3425d81d08ed7322c63b8cc4856b251c4688cc5056a296c1a48f64856b369c320875d1bd212a425588bf056a1b1e3e58ac2856b0d2416f82b483a300d4400837f0bae285454d8adf06920b7c15a89131336074437786c70c7e190c3b587610ffd230e93d888a8ed70b7c1a488db0f2e1c1c33a8437086a0e5c1f088151cca429460446c786920b7c15a896b03d600d4669876b0ec21d7c3638cf11f7e0c143c4888b23c619f2363c97312fa33a446b859b0d8e08da3b5ccd306920b7c15a899b11b6391c38d88c2856b07ac4a38e1511a223b44f383e9047a030487a402990b2068c01a87c700521dac4b5828d0c821d746698a6923fa27a41d5428d806a285454d8b6114d20a3431f8643126224bc4ba8c6d18960fa463882b519bd1dae4a3893319da368466292bb18b20a345b08e59197a32dc2548c3109831f2c581428d894a29f2014c859034600d40ca87c700c6043c1bf85d709760a34489896b1336074417280290c821d7466991fd0756275414789d0805308c401a8a1515362afc060834b035a130431f864300521d845ea88951102011c08888ad0a2725d463683e8805318fc0d6834b006a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x441a023c5fd07522a6c5298a1512d626cc3b68fe114062f5419e871f0e3a22c4445402f8eae3ff40ca8047179201fc399802e808f06547fe87570d561d643ae8f93087600be01786fd0dfe47e413782771829001e013810f000e011c02ccb490fd61f1c5a54047967a3ff40ca8b4b0fe619045a1802f1bd62cd2017c733032a1b5c36a86bd0916368c00ed1232069001e04b87c7000e27040318027003a03ac00389c11366266c4b58059097612940238e9b179e2b7c7f083a90bfa280c1a482190eda1c1c36788b1130237ac63680950c7e1814368802e808f011c2b08e9b0f2e0b7c56f405981d6001c4e089b3004e016405f802925c217f45018b610e0e1b5c04a40bf89ce3f8202cc01d000e27040758027021e011c02c89c125c22b7c16f8a53142a2d8419e8321133625ac4898d7b0f2e039c55f8767035a19cc07890f7017d039e4cd82df0f2e35ec3838913067a34bc36b81050d7a119c2459123102a302407382810cea03c421b83a71df5039e4cd82df0f2e157c6bd8fc504320cf466980e70b0225144a58c4b17e2234c1d58d9906523dbc0f340e78e0e25ac48985ed0cee20541cb90ea80b320044e0899b12d6244c02c811101ce19047f040e793363f144b5891319a6048c1a581ad051e21d433e8fa30066275407385ed0ab220f43c98d49086d048e4e0899b153e2afc6bd87f3103607443838ab707c215548a2918f1812122c7a7411193d228c45648b6115520d246bd82df0c820fcc37481ad0f2e334c87b8efa80b33f1435581050d8e3f841a48d7b05be19043f983f30dd242243cb8cd30ab200d403e889513221ca402c85ab11d6079a00ec7c7003903c61f582d70869007600e80071382018e57e864110360fbc031409587521afc35e846703ba245c6398092808f3ff45e4843f14ce206a00ec02701d6001c4e0899b003a1f1c5f58faf1d362a6c52984a509761f2c58c833d19be26044c38989195a317446288ff1fd2344c698863f005e1e1c7fe8029075217f47b38725012500be54d8a53142a2f2441e802e803b03ac01386d90462001c4e089b3133625ac00e81050f8e02544a2894f18962fc467488f30756011c7f08b61067a34c47a680f100520ea42fe8a031bae024a078ca9b142a3f9c087837f0bae3ff41728bc917862fec62c8c3104422f64447889301cb22ec09a40479fce190472c83f30b363c64374881b09560fbc0234095804e03ac003896b1336270400e87c7012a3f8432083f30dd23c646f480350956226449480e50b0216142f680b50f9615fc58140e5800e19046f484a90fd6266c01386ab08ce228c0f791db16b60b945e3409586424b8436c8b610b9a02545e78ffd04750256400891708ce085a023c07d111e1b2c46588a9044600040784029979e46f4873401d84621f1c01480c1069606b404a8945129e312c67488b511e60eac7f38cd7003a044407280471102218c36581cd1b61025601481ad0696030411886ab012a255c4ad8c05116a0eac12c40958346322c11886ab005203041a581ad1a3234ac2fd846703de390409189871166044404a80470b0e220c22b8f410ce609e421f4123835a0d2c06082310d560eac2c3847b022224ac45688c7195a048c3e58fe71632298c320864f0dd221ca0f7cffd056a4692091c34b1b3234446d883a503dd00a655f864121ce10aa003c0271c2a369c6768da1000e2cf453589e515ca1f1c5a586411cb2344c2cd849b00522b1c10987cb16020cfc077821901da0c941fb87de80532cd436b80e300522a9c11e85cd1ffa3ffc2338122805303a40144007804e0a1c3e3800715fa1e1c6d0841519da2bbc3208d1315ce1b5c2cd849b1cb2038c11e87cb2649096668c8d2b022217ec2c3423d86e6012c2e68e6f1ffe1384538848b011a15e211dc23b08ce16042c285ed016a15fa11dc04b1ffe138c2a08d070af1001e003809797ce043a003cda101d60a1c3e38027021e0dfc2eb809719be1aac0038ced1fce38546458faf1b420eac46882590d8e08ec146834905be084c2fd82b103ce2fe42c241e79102222401881e704790ac66d088ed0d560eac23d892b0b56017a146c7cb14c508ee6d086c704260b7c1a48ced1fce385464588d10d56160460c83ab07660fa4431886d00ae069444088a9006203c411d85390b6909666768fe71c2a322c7d78da11b4e1aac19e8d311b3209642fd828d0b0a02ec2ab82b10432412c54d455795be296c322425999da3f9c70a8c8b1b42160460c83ab0766015c2af8fdb0562268456f896f141d001e6768fe71c2a322c6d088af01820d2c0d68d19003a34ac08885fb01ca0eac0038d1319e6190456f40078b0e084c00340979b42337c3e5802701d60a1c3c387c71c2a322c087855704b20dcc36c8da119da0dfc04b8b0316320b9402585cd1cb22c440718d531cde29c4107808b05f9025e6768fe71c2a322c7d78da11266369c35585d71a62366404b85ed0bf60a342c280b50afe4aec5b086458c820fbc390457f86e6012c0c785cd0bca02c4094428d9b4236641d5857f08f6001c49280ed113622dc09a40979b4236646768fe71c2a322c355858118320eac1f480970519096642e82591cfa16de3f58b608aaf08c46d088af1c2a1aac2ab80c1069606b468c8d2b022217ec1d58cdf0b0f011c443847a8aaf38546458ced1b4e) (ReplayFast.packedGroup 6 0x9c0f7802726520962017c7c7000e00bc994809f197500be3e3809f1976085c04f810f000e0f0c89987cb05623344017870717762d2c5e48b1915be3e4c80242b1802a186c60481f7029d00be0178217000e043c1e191330f960b9404f80d9002a33443838e49029e07740eb8a2b07c2358410d4217813e085c65d421b8c820a3a10bc10f000e0f0c04f8217028e047c1048e990526084c4074217821e001c1e1809f005e085c3e591cf0436051409f814f03ba241c1038a2b05420f8420f8cd1101e021c2f685df05ca1f6451a80b50562160c320843f128a2eec5e18b1915be312c8ee42e5973647345cf42b18b0633ac4a2894b0936319c612846508ce0a3c3598bb0851f01fc40d421b84120e4c038806d120e1dd210bc10f078647640fe8c0901d6082466885250a3605142f1821b1d99027e0878007042e032c3e3809e819709dc197917f0ee200440a28393258e3f1a014c7eb0051027e0038217265200bc08787cb065e0c4c04f814707660a3c04680f5070a032c17287d905621f742a1838f05f2312470542e5865e0ecc046814701ea0e1406580b5216201c427b918121b217ac3ab85ed0c6a0fa41fb409f8626043c0038217065e1f2c994802f21c213fc17288c1011a17b4115809f040e0be431a890515ea3f1c8c085230eae289c24d84b70dba31243ec8a35016a33ac1fbcb6b166e2dd458290f115950c4e0878007042e0cbc3e5932906d22ffc18981470766023407a823b070a476485880b502de1cbc27b918124f217ac3ab85ed0c6a393c1f4c583128a319c67480290fd644aa1d9c147083e003c6af838f13961e3a11dc147011a03d41c28315023e241411d4385828e02cc7708d7081eb031c07a80b28627043c0038217065e1f2c994831321c10cbe3b9827522fd0c4e27f8007042e4ca408782e5011a230404f85ed0c6a24147e38c130a461d5c513849b096e063c2cd8ced12d62704014900b0cf61fac5a581ad157d00a65a48029162d0b96009841f25ee01bc94e42178f8e085a158c1471f8e0c4c27b80b31dc217aa147c907040e0a7c08f41a9878606a42a19145010e02148774217805e043c003821704ee0a3c52e81db05621f2c11682c90596394a158c10f23b20efc1e089cb180e3b4c8a3428f821e001c017821704b23e9413b81dd03e607dc3e592c51d6a1c1c974851b18823b4c2f38145182239941cb8287051e1fac40185fd16e90a3e4d989470fd61ac45d84287a4b22f3a12cc277002a0f0c5159133072604fc5f2814f08864b1210bc10f000e1f2c0f78259050e0c5c18e836b02c60e4c1c7826f04ea107c10b808d010a382c3c180cb051b304c03942879f8e0efc27b821721c2051c11e85eb036a498a12cc10f04b2081c48382a1053e110c1c64259821e0da40fe821721c2051c11e917d047606d43369263120a13dc7e3423d8eaa4ba461e423b828e451c3d985eb070a13dc9528318842f13fc10b875525d214946e388c104373b8c336421789fe492454892451e4a29d20f7c3c31dce07bc109c7d9062d07be0f782070542110c8a241ef83fa06a66048cd10e723ab2017c7c7005d068e39f8e56832b01bc0368750826b05ec59a40eb9f8e01cc09f8208812b43644cf402f812a043c003802f197502fe41491dd153d02560878007005e1f2c04a86d106460ad439586d30d7e07ec10180bf253a3f1c0398333083e241404280cb1ae102fe27b84850a4649f204ac007021e044401787cb00b2048c94e83e1017e04d419d8be7012a2cdc5b78acb15563ce4876890e812b02540758b4117762ad43208d8681d703ac5a581858fd62d22075c0eb17922afc56f80e904323ce4652832a826b3f1c94e90b10632080c0b18eb500e609d40b880cb083e13542f440bf86d602fa091c73509ee491493192491e4a13b42f5814724cd044636c8369202903ae3208d8701cf1fac55e40bf9f8e42c418c820301a201ca04bc6d71cf5025642e8cc70bfa2d2497d91bd005227046768d81114a2af436b836b1cf501668508b16808f1cd475a402f8a760f0c0ca80270f9600bc40286190c3630245ee814f2162051c08f87e3193a099c71186c4805f0f0c6688c8f0e8e1d2409f8eb5193a3a641388c2b083d009e3998bdd003b1b0c00486be800f1f1c0038b8706a2001c5c38027021e3ff469a8733003a0cbc4048c0904de411422185df072100763998f9f1b1a06148914007804e03ac0038af30f8e2d040878bbb005e46643ab8ffd00fe1ccc37e86ff09ee09bc00e402f97762e6c8cc8bbb1ffa2ed47e0864119a62a1c5208a0125c20fbc19e89c1138627144e38e1511da369c6768e0512de21f4698908b064e166c844907b01da2234023821b05ae21ac01784590b01011e5438a01111a166c5208f3d1df6129c720867910d600bc2168068805f17b42188435072e19dc3ca8814800f043c5f3810f004e001c01780590f8e011a031c9351f222262023c0eb021e009c003802f008e018c3f58afd17921b447f08095136638540d48916812b17f450187070129018e0878027000e00bc3ab92fb179e46f43688bc11d4a0ad439583230da61afc5e986ff1432124450f87cb0ba62c5c0c784ea808f1e1c3b0875f0eba4bec57e8a1514a62a6c1d480471c2a23b46d38faf122e119c7f080931a6207745ea86c10dae1b645b08adf0c0a)) (q (ReplayFast.packedGroup 6 0x178c20b9147090a004460585cf053e2972269c0070776111c3e584d319751396101877489a7001c269841f2386135639b86e089a7048c00387b325124a7425390e11dde04fc7f281911f91129e27f8dc7087a272c82244998e2e3432242d0e109fe371c3068499147e289c98984b688f71c1c3ab87eb17762e1c5b08c5317611196777929d20320e5422cc6f91829111e00383bb028a1794306843d215232ec21fc44304de272c1c9442d8d820a8435e442b828a3f5220ad30b17710fde1f481450f663bbc04243e9811602342b243d1a03210f47ea43bb9092183c6b483d101420f1c8918521186a1a9434f926b0b96070a070c147001e02cc199816f01c10ece2938750875f285c4de411f9096047a1c2c14f06af04fc199d2bd072501965dc8afb16922b740328b1685831f143dd82c105f10c4e5ab84e5159243c458142e58c36330216dcb73175e2d7c23a91d4857b0e5c95f42b189c2137c28e857885332c6c56290f115fd0a3e91f87f72446206a12fc6d906d20af201ec03d05f9096603f82171382270c6d08e050d922d0412c8bb28437086c8f94259976a2b543848d7a8437036403f821b0fe62ecc8788ad684770cf41a18ac084372b845888b01162633e45614217851e1fcc6fc41ef8c36302464781ff0d7d001e3e4800683cf0b0412d418f85460f7a075cfa707a102fe92480970bd1001e3e3802f170e001c1a88eaf1a6900be3e3802e813f241c1c6402f800e027c67e8e4f017e001c1b2810f076e0c6404f885520a63b0c0178cfd01d6063c1c981632216079c8d58c990b6d063e760890681d70d941db8ec319fa032c0c781e701d6081c39887eb2149079e5d78c9916bd063e1b283b706323b0c88581630726063c48340bf8f8e001c04f8cfd1976001c04f8cfd017e2fa20c7ccfd10aa0bdc36f836f1d12321c39191470bca01c403687310772051436987c508aa00f42ba89ab038902fe04f800719fa393c0878be7013e1f2c017800719fa043c1bf80bf0bfa03ac8d5818f0c822bf456f8b1903d60cfc68a8c7522162afa0c7c5fd1b2603ac2db910b0fd61d9a075ccfd10aa0bdc36f836f1d12321c6e38723228e179439883b9028a1fac95440bf90aa2bec5d78a11237a03ac8858b5f114a11d44a991d51bd625d417b86df0eae097c357409f8f8e02fc003893917d21f2c0178007017e24e47278fa506ca043c1db8319016a3b0c0ee809f0bfa160c4a58c252356327c78d409f800e02fc49c802f1c9e0d9408783b706323b0c5d78bcf237a2c5c97d9029031e027c4838add071a08641f08da4831f058c55e8bdf1b020f846768a88817f1f1c05f40eb952e2c5c0758abc823f202c05040bf831e32ec0c78caf031e242c003810f1096028467b8c09053a0d5c2f6818f005e02fc57e8bb10f56047c19d836f06e22b7c5098abe823f212c0508cf718120a741ab83bd052e047c150844d08aa0ffc1fe81031d9e26f42e68e7d0fd2475c8df84d30f0102fe42580a10bda19040f7837110160f8410d80bf138233b452840bf86e20dbc320821b03ce270470a8ced1b4238847af80bf1e4107be42580a10bda0ef4226845507c2067c0f3c6411966086a0c7c7c7005e001c7578fa51c9e063c2fe810f06fe1f2c3f58afd17762ec48238a1514a62a6c5e487ab16321c5c04f8abf01820d046078d1910ca3d9c31f8643129611dc1d883af0552225a0c7c02f1c9e3e94087837f17722bec5d78a11179e46f454b8a4f178e4bec5348b5f0f960e740758abd03ce027c56e40eb9b02254c4ad8cad116a3af204fc18f14f20a62017c007021e33ec0178ec3076e0d940fd820303de1b443e588550f8e414c04f820901d6051c39f8d070d7a1eec24280890f09027e10181fb06460ad4395809f042e1fac4cf823b2551085e4d3823b143107be3e3800719f6043c0178ec304060d941db831919760edc091928900e61df41ff83fd02e246140d1c4fd0bd100be3e38007005e33ec0878cbb0f961b4467d8323056a1cac36986bf03de3ec450f910b03461204893811f04b20b6c15884d7042e26b216dd007042e2692158c72b0d7e077402c85fd0fd62bf456f8a9d157d096650c89a7042f0ffc95141ef90aa1b4417b925d1e621f12017c7c7000e33ec65d87c7000e33ec727800719f600bc5f44097827e3f92017c02f021e001c3e5900b0fd62bf458c809715be08640f78277042e449c9448393027e3f942218072842f1cd495341ef8fd62bf43e58b1915be0cfc091912725120f8419288f711f631b4602891718e2119c36b8f32812f1b64003810f012e09dc0fa8a5d1d663f948938dee812f043c00387cb0fd62c648058cfb0246449c94483ff07fa26f411784fd012e18d42f185eb027e18ca04bc36f0db217f44f08c0f157e025c0258446805f001c67d8ba30f962c5c97d8bc7149e2a5c8de8bcf14222bec0f3802f15b9079e19f82191cee1b2c6f58de901d203bc4c08987131230142558c6d12de235c4e18faf2112433444a81e705b62222017c00719f646f45e7810f0db200bc7f28735077604fc944839307c21be440d85e9138217b40b8816d1c2a33b49778d6b114900be35f81ff0246449c03992890b9e04fc1ff8a1909fa06d42f540078f8e00bc5c380071a69009e10091d8800f00bc5c38007021e009c1a8409f890a0ccc94e4027a652) (q (ReplayFast.packedGroup 6 0x150420a458792be03f47dd90c909ae276c099457f833a037c003909d01620dfc42985cb0f961fa416d85778fd6028a248c49105f1150621e89cb17d914ee07e80812432020a275c08d07ee1e121c2d1591d1e1ef42b5851d028a04fc07e80810026004404189bd211e04cc74f8257985e26520cec0df000e427442986df241601240ce86550cb24614176825706d21fa412d868705961f0a12bc0df000e427442987cb0dbe482c0ce86350caa19648c282ed009202c427583e11822457416289491d1e095c1508073027e0e4c1cb8385075d13ae84e885305da1b7c27589491d1e14ec812839504ea3ca20cec00701be214c36f920b00921f2c84e819d01160bb42a0836904b609748ae822503fa1ecc043843d0f69150606f819d05da022c00388530dbe482c02487cb016242742a08c1122ba252474782570542159621e91470ea5150606f819d000e214c36f920b009242742a045578ee632ea2a0c2ed0dbe13ac4a48e8f0a3a14ee09f8073031e45ca28ed0a90bc913ae045808f058e25741ca838d04ae04fc0c8419d800e037c42986df24161f2c84e80b1033a0da43f4851d083e1ecc71d81fd03e610f43da8959135a25c42758c988a3b02340a285e5087a1a4c1798fe2833b001c06f88530dbe482c3e5909d033a107c223856b082a184421e82f31d720a5c22cc18f0719067606f8007011a06743c281450dbe4274429842b0c2210f417987bd052e063c1c9439d8e621b820cec00701be06741f08145011a214c36f920b0f9642742f2930f05e609bc7f183930d260e5c3f483850147028c57e4385873a1fac0d9cb8516e62bec52c8abc833b051442986df24161f2c84e81138f6603fc0ce81b3204902c600380df10a61b443e580b10caa19641c2811309ce116428e8c11057e0b1466187bd0e823ad228ec51d027e058c3a68e6900e615c46318cc28a3b0e3c1ca8fc70576330a22cc6590da2214c1ba868708b23044272c2bf0f85044e1c280070162196432a86350f96037c368885324ae3ec4089845918220afc3e18cc30f7a1a043a6813f0bd247e428180191e65116684e8459027e310c0c8823288b340941ca861104e217a48fc8f32870b037c003909d0f9602c432c865510a61b44905804904be111c1c28cba875f2dd45c38b1915fa16cc55f43858e561b4a058c7cb01be1b440038853075e0e14047856b083e116405884150c2210f43a68eb909230a4414d838c88b315ac368885324161054308843d0e9a0bcc75c44158d4a497c2f24385800e037c1d784150f96427422c80b10922139c1c2860d0c2210f46b384e4870b214c61484eb070a07ec101851c8a7330a413882670a3b1ed404344eb9f8e0f042b889fa89cf02048ab90c90106423c4af883b01f9124605886d1213a214c22383751fbe04fc3a68c430d7a064450f91f9071a178c3498fca8163013c368909d10a6172c92b8fdf027e02c473c874d1886049435e8191143e47e41c685e31822107c15f86990f85116600386d110a6482c024825f088e0bb466184590c2204fc2f2445985da1b443a68073129207fc4ae8256888f020450c915709ae26f4847895f19ca04ca20ac853056a1cac8fc92931a0212442b8869f0b9649321d7c6d1000e05147ef4113822626f2121c00f075d044e009800f0022455c86480832296265206fc00701be002e089800a81bf001c22386550cb2037c42b82430d0a1834307843d230a0b9e173920e8487001c22380df10ae18d433885d70142105400380df10ae02841218cba849f3c8c1b881c10b96432c36c804e83630dc40e081b08487001c06f88570246449c1218ec306ca398c829820322a20c64039816908a9090e06f84470246449c00386590caa02fc95b91f90bc20ff41c9801104de116210bc85706e2332206fc007088e18d433885d701be183c20a800701be183c21e84470c22176c65d812784de3f9438140df89ce32ec223863509ce47143e58127000e195425b8659109220444068397078e0f0c891851b21b2328406f82170b963c342f48387071218bc902801104360dcc93887e9049e04a210bd1e70486270410b4243848e251c6d082431c3e49b46928b4f160616cc55444e7888e18d4093800708ca175c33884159c9e10543f58bbb170e2d845e48bb11a26433c68b4465909203aa093c007030232ec3e580070302111c32c86550c6a048c05f857723f2178423283e1083e0b1415391c306663f941cb8fc7231a05ac2738bbb16ea2e1c50a8a9b16962c6457e812714b22afa093c7cb0b961aa43ec87d5024e1b0408181dd014a28a4474809289cf38e44e08ced0fd641e20c0c84903022042223c0070776111c65d44858092097223dc3710382172c0934447888e001c1dd84e709d6175c3388e4f082a183421e9127090a0ffc1fe91851c9e110c23d9306890b10f42a18e65090913ae2eb80070ce20eec2738e4f082a111c6148dc721c213ac1ff83fd230a13f4933847b188113ae6148dc721c209dc2eb80070ce2393c20a92a308f6394a273c007088e215c09184d31b8e124404b84fd0aee1a9434f81bf0fb610b403940979b8e30a493380970bcd134e0918611087a3f941378443208a177c19a4447800e0eec22387cb09a632ec273860d087a09bc2758c11083e110c21f8d27147d13ae94490a91396177c38144e79852) (ReplayFast.packedGroup 6 0x1f2c0588007013e02b42eb86710976393c02c823102fa0d4405f86351c7227046768d8101cd05f65c38a1515362f245a58bb1179e2bf455f8e950e2e0ea44db894d218e16cc23b860711de23c46128e0511660c14297817c817f001c04f80b1015a1ecc3e5805906a202fc1cb8e6521c2371c2f687eb16922af49778df30efd02fe02c87eb01fd02c6058808b011e1f2c04b837f013e001c05f80e10227171c371804b24160dcc860869d219502fe3e58097000e027c424860f102220340758e7d072e1c1c10d8b4b17622c6457e8adf047635ba058c007013e02fc05680b1197503fe5a483ef0365037e2b384af047e10e2058c007013e02fc05680c1230a195427e87b301be43847328eef016242ca06fc0070caa371c253860d251102fe3e5809706fe027c00380bf01be038686a828681bf001c371804b24160dcc22f82fd217e313411740bf90920eec0758e7d0caa196409989bd0022003c12b40ad8b8e21243078811078e448c2b6900c812f001c04f85c70dae043405680bf009a0dd404b808f21821a5c3468c2901bd025e05f80ad000e043404f86d7012e1f2c11680ff088e19543d980e0812f02b4003810d0f96025a05fc007021a027c0898cbb04ea060405f8ccf010d02fe27f84811522243405f41819c263bf2089c09f000e1f2c056810d0dae025c07f84470caa1ecc089818f03ea06540c086c11ce2122c9278072831f38c40894181832a063a089c7810902022207fc10d0cb2051408940978182111c32a8096818319641fb40ad800e043404f86d7015a030407f808f0302037c00b8147066640641ca83df00de10f4281832e81bf06e4138838d072a037c09f818f0d7d06060478275070a0b2c0c08ccf037106060c08e6483733ccc24080868303037c8cf40ff8dae1f2c08680c1045a461432a87b301fe0382086c60f030103fe4fc8123230a4a2432a84fd082e129c4e587b324cd025e27e80970c22049c21e40e181fe04340ce848109161aec0708088833b08cc360410d84661afa07fc0ff0d821af40ca819081ff1204245808901be1afc070d24f0ea1037e50f82ab032103060a283d0815b1f2c36b80070b8e012c9058373109202b404590cb0d221ecc08191d6815b0bf411781f51ce23fac12e409f800e002c00380df10a6027c0568ec3076e0d9418c80c107f6038407f804902c60e4c48386df05b503fe79182170dbe013a070c85306ca03041fd83ff076e3b0c12781fb0406058c21e82090bd247e415a40c1876e2f7c22781c102c502b604f80df000e427442980ad07fe0fec1fe80c101c2013c0dc8587041632ec3b8839d05060432060c00710a61b44127804905b6030432a810d0a9603fc75c87410e9a10f40df879c8183030426b410d8ad619543e182f5088a10f435240c192be455c86480830266423c07e80e901820d040218219021902b606f8007213a02b42ab80df033a02b2197c3890bd102b606f8007213a027c056832f01c2013c3e581b9041613ac2c3877119750fa65bd8b55174e2c3481c8ad2865f001c42987cb0da23c8c02482db1f621e1432a854b01fe330c75c91271d0e1d3207fc2f5262102b606f8007213a027c05680ff19750a0e2b588530506002421e87b50d4a12d40df855300e506e60cb8659036103fe94692b6815b001c05680e1213a214c79187cb04161ecc19780ff0372161c2b587c30f760bd421e87530f6a13bc24a432f84160fdc2c3856b073a1eea105c6550cb2161a070c8530dbe082c9058048815b001c42987cb0da23c8c02482db015a15c489380e104663c9a070c571224e1d043a687b1087a06fc09f8f0b02e902b63e187bb05ea1cfc3a6843d224e06fc09f81750d4a1aa42278fd501ba02b432a80e085b7214c1b7845313bd027e00380df05b6027c84e832f19750f061c7838d027e051c483814e870b09d4729419d800e427465d8275033a1bfa17ccf2908b106761558e9e816304fc0c7409f833a02c406f8007213a214c1f4838505b61f2c17c87a50782107c3d984150c1a18447e3809f0ee90f063cd80090f4a023427584b70f0a0634065928d144e40ec7e380850a8610f217cc00701be02c40ce82db0f9642741f4838505f215c42b583c1083e003c0098011137a4a7450b43c19f8e051421583930c2210f4483826f1ace053a17cd09d10a60be41e0841f0f66124420a87c10c1a184421e84e785421dd21e0c853011a0f040c6903b0d4e1834308843d0b961f9c6b3877503ee19921e0c14509220e3c80c83950f820f0421e8c3f24d50be6065928d073a3f1c94e87c12526107c17c854301090b6e00380df213a02c40ce837f0f960b6c3f584e68a77095c09944e796ea2d845a58bb116322bf456f83a90476367a20ac4150b961a7a12bc0fd0102004c0418257211d125625a85a887d3195432c9184870b067405880df000e427442983850f96139c20f808d028a14ec3c283e90196125470580851a9610f47e385428a7745642b88fc7072634fc14b856489cf001c06f8853070a495c3e5819d016242743d984910a7613ac273856b1d721dc420a8f29087a036c734453b9d1e1ef47e3929d0ea63ca4150814e870b067406f8007213a214c2bf83750f9644541c2841f011a05142f285eb087a1a4c8ac8fe30f0a1bec14d8392870b1ecc24883850eae13ac29d856b1d72)))) (q (q (ReplayFast.packedGroup 6 0x289c90385d509ee0324069808717ca48a2162c16f06a1007e16d801f05760be200fc7c7177e464416d87c70c2a117441a85e506462d1c3e68b5d176e2f145df87591742158430a8a9314962e0c16284a51d8e1c3c3868cd9130e368462e896f133612fc7de907f08ce0b5c00f841320d619f42858fa10c8604146c5438585e607f412e435783f21afa1a8cc8f00e6205414f86be865f0e2461f8814864720e422e42db85b60bf693f82f98f8e464a16dc6570cc61f1c16d8bbf178a2f2c38582c485b70b6c17ac81f22e90b9e7248ff285b71f1c3318657177e2f145d6870905890b1e49b8810858b2d745c18bbf17422f140bd8bb6857720dc22e42b5819e209c1df82930725095e12b90ca85571c4415842878752280c19e8876850702d42f6859084e3199c3bc865084af071c0b4824f82da1642125cd4703d637920f3cdbd22223a9a07ec0fd211e3c5479b403d807a25740f342458192164a121d10d1509086e333821a847f374433e423396622d245d18b17157a2bec7d48b84843719a490b421793960a8466e420b9ba61c120dfc369256504d65a28135168506f66998ab9177a05ec589818d15b106e61938ca522bd06ce2d1865c833b185435c88110b4642142ca413596822cf409a8b38831b129474841818bd6178c0b3931a82fb147c2bc416b986a4362091cb8715fa2c647588abe82270484026410d9efa2dd207fc26f0e621bfa060c147018230a206fc26b072503068b28d66817f0ccc6b840b190960282056cb7516c22bf456f8abf13b62ec204fc64119de4b8202cc7c700b1025e42986df241501663e4800b800e002c003809f0b8e025c02c907122161b742b9836523161954635844101610166003809710ae027c2e387a700b23b0c1db836520a6454420384550632241c0e0816307250166003809710ae26ec04f85c70f961e9c1bf805907fe0ff405691850caa159c34f86a7087a070405f870708860902056c3fd07fe215c2e38cfb080e02b432a9184815b0ff41ff844120ca159c26980130022090a02cc007012e215c04f85c70f4e047c05680590e96030432a8659230a037c07080090fba26bc893860d0a521aa4279868a81c3215c2e387a71e4645b206fc56d0d1e449c173835700e5030604b800710ae027c2e3811f015a01643a5862f0f664b2c893851d071a051409f809100e61bb493490e101be461202cc097000e047c6968e4f0f96016406080e10c6a19548c28275199e040c1c68395072e39e423d83af06a216cc07340e1800e027c04b85c710ae4b2c95b40bf809a43545dc8bc723aa119c69e40ad800e025c42b809f0b8e1e9c36b8f23009a02b405886550cb243042b6868f224e11441c682bb052236da058c5c710ae1b5c3d392cb224e14740ce838d027e120450f80731c1e3f22056c123256d025e003809f0b8e025c42986dd0ae61fa43e580b1015a0e6c92b86551ad902c60708659031a1a9a056c0ad000e027c2e380970dba214c3e587e9213a15cc0588cab0caa196486080bf0dba39f412584470f861f1416382f881631b7442981bd0caa196412287410e9a10f409f853702d60e3a056c007013e025c36e88530f9615cc05880ad19561964070cc1109ca107a056c6dd037a196405640b1800e027c2e380970dba214c3e587e9213a15cc06080ad1956195486080b1017f0dd409085370c1a177485440b18dba39f412584470ee61f0a056c3230e56091204bc007012e1f2c05680b11976212430783c3102102c60038465017e02c40708fc70eaa01b42a184e681c3183427b926b1822107c1628704817f048c0588737087a3ad413a86f924d6107a056c7cb015a025c00380bf07820f0c7e38cbb0c1a0a1c02c84f721b2038438387eb17762f245a58adf200a1d5c77e899f1b8e0e1493b40e189ee43649538d8d21c102fe04b8007021a32ec091929c815b025c003809f0b8e1b8c3e583690fd2044442480ad197602c405f82cd057e0b2416282550e0a07f427b8754817f107c32c814520b610fc98740b1a386110c20f843d0cb2451a056c097000e027c2e386e306d21fa442487cb1976001c2e386e306d21fa442480ad253a0304038860d0ada13dc8a3841724c618d48c28525070a13643ab849b0fd62eec6f48b86815b171c37183690fd2212465d86e30b8e0da43f48849170a2f3c02c929d018201c43069147082e18d40898e3918ae2af204bc37f013e001c04b87cb02fa02b405f80e101fe0194058904681ff21243078811101a448c1c38c3c81c3001c04f80970f9602b405f817d06fe119407040ad8f96025c1f0809f000e19c42eb80ad01fe1fac0c0417d8f96025c1f08007021a05f403287eb17762f245a58b1915fa2b7c1d482df04321a52032cbb9179e2c5c0328add25f63c1c47d417d800e04340be8cba83032dd45c38b4b16322bf455f83a914b105f62eb80070ce2025c1f087cb021a027c05f80ff02fa470c39b8fe5087a04fc2f2863506660e5c3f583ae82fb001c04b87cb083e196426a8443087a10aa07fcb8514222f3c54b8b49162e2bec55e80ff1d620e9c1d288f718da48c497740bf8b8e012c1b99303083e023c08940b1848201fc3f58baf178e2d2457d88db15b9025e1bf809f000e025c3e580b1015a03843e58097000e027c05880ad00b2393c25d86710bae08c40be91a1012e) (q (ReplayFast.packedGroup 6 0x52600a86150512052201fc7c7003e03cc07e803d091211fc09c8161007e0594079803d01fa07143e3813902c246220e2c139003e11fc244803f02c2123404585310ef6021c90e875505460a847b1831d0b1a179201fc01f0f8e18541919291188e4b245f2803f01ae1f3c18e831903e60df207ec03d003e03cc24481390cc6199c33480fd019e003c3bd87cf038a42e477080b30bc204f40398f0104d30a8c1508dc2838b44442ed82db1e010526067801f0c2a0be49488c47217207241c58be481fb1f1c70b8139003e03cc23f8489007a05243348667091a1f1c3bd8087243a1f3c07e8755053a0a8c150837b103e20b485592c904d20c740e284511b81052640f8ee6807b1f1c0a48139007a079c9004115822a48b46de41e78a620fda0a4c149007a007c0798489027218542f2813d17ca04520a4c1390cce00f4334800f0a6205240c4c7c72401052609c8667007a19a400785310cc6007c3e3861505f242e43e78ba115f22cbc5c18abb162a2d1c1f18fa8807b04e401e814902c309c40c441498f8e04e40a4816102cb1ea49004117822e36f20b0c7c7029204e490085312311052600f80f3007a122423f81390c2a11742f2839d007a185419185e501e6007c244848d08ce04e43e3814900da04fc6ab816503ce205438385ad0f9e2be45978bad07f2112a0a4c0730736052207ec6690cce0bac008403d8f8e04e401e8445240100f63e38663003e04e4079848d0cd2199c30a82f902c2105422387cf06f20e042c884d108a6208c3bd803d1022020c0408885072e03f21c0c0b50701114e23f848d08ce2be45978bad13462c545a3921d07c61c1c225d03d232d111e07984150c2a007c2678fcd210a110640f8810882b185400f813908fe19a433386630b86355c5f2880d0012208c155921d007101ae06781fd206e370c035839717422cbc5e58abb162a2d1c4dc8a8c85b7272c88440f381e618543e392010c2a04e43e3853105b50fde13887a9001d0b6e13883d08313023427e8a9481e70b6c09c801f0f8e2f8c6e385e30bca13dc0c492c91486413c079859500e602d41df83f7254202140fb826d0f9e14fc706838087ef1f1c0a29188877f022c298814883130b6c0c4801e85b7110416d84470272086c175c77b14750b6e22384410cc604e400f82eb2592290c8278595240e13fc27b851507ee01cc1df86690cce04e400f87c705b6485c134c08704d248ba1bdc06f00da28fc3aa84ff24690bae3e38e17088e1654903813909ee13fc220801f0f8e207c3e7882d05d60dec066841500e50dee2ca858f0b861e34842808702d2112c1bd844f23ed112e36d913685d720b43e7881f02721dec33184470b2a481c1fb851509ee13fc05a801f0b1e170c22086690cce1f1c16d844b070203341758ef100e61144151922c8897163c2e185951f421e34043806d047a4872223c1390f8e11162988e168883198c09c801f0f8e197483585c302c202d417c84078f9e0e065d08b2f168e2c545c183811575058640f80ea8273007c09c860b0cae16ec6408f6b0576178c3a584071a36002404685670a8e1a7c35084e1108a05840e181191bc1101e09c847d003d04e63e381392279062697383ba8273007c3e381890272123452191930c2a323c6684139831204e43e38bbf0882464400f848908ce1f1c5df8bad178a1c245d0861506464b249018b4715761f3c20387cd162a02d45c182f5207a22b2220c7c7177e062409c91910f8e007c7cc8abb1742185419183c319a203cc83587cf0bc62d1c98b8297170602d458a834505ea0e3445583e121d910fe2079172865f14e483e41898272007c3e38189091a363c197418982721f1c5df818923210cbe2f28c29027e1e320c4c7c7175a2be45df8bc50e122a4c506801f0c2a17941918ea30bc630a40c4813f08ce346c19791230a561f343e7838d17062c547e883e1176e1abc3ac89731a1e2fc42548db885eb06b41a289e282731f1c5df813905ea464221cd273071d04e63e38bbf02721f1c8c84139803e207c09c44138a6635e209cc6150d722034408813905461d3a203d291188e44221fbc4631dbd0e1e28785090cf10b6e373804d09b9062603784890f1904e6244851b1d4617a200fc7c7003e04e48dc818882731f1c09c82db057606265e583f722c104e63e383f7165e0b6c054801f070e06242038dc70bc6179427b8139028601cc7f28357134506263e383f7165e101c3e38bb7175a0e1c5ae8bc51742158416d801f1b8e178c3e68ddf1706104c2528af903121d5c37a8d3319be1c5c4c08987179632b462e906b102a12fc05a83970d35062600f82db1b8e1f1c2f281431346178c27b813900e609b404687cd0826022c1fb8189032646bc4188c071d420a74150886108960eec1b6853e882b3f9491644078c2a47fa1c3c7c707ee2cbc16d80a9003e0e1c8ff43f785b6007c1efc7c7253e14c4138839b07a31ea48c4418199d237b204ecf53011e13f40c080890e02033c04e8d20878303fc94f43bf84063d221ddca210bc90e7609c8be5103a46ba1cdc6150e7649821c4c50f097d0e1e30a931f1b8e377c24793190da90be641c8f1685b71f1c00f82db0f4649fc90042db8f8e198c32b8667096e18d400f8b5d1c2e2e845db8b83178a14c43bd84a50ac22cbc67a84bf08ce47fc30a906b0cba) (ReplayFast.packedGroup 6 0xe641f1811482730c6485880d7054201ca08bc6710b322e5c78185f31b0d045657e8123157e369c4898e60821f05bc64740eb80d62e1a05cc6b50f32360c1428868803f2dd487d8bb08003007c02c800101d602e40878e27240102e608b80b90229045e0008837022b2f2c8b080eb0a620f42087c4fd0ef2000432b8c410dc217ac9558cb881d72efc075919081f7004c0078011132903ae713800081734bb4000c01f00b20002055caf5029d02961cc838280031f3400f8001021d00fe6368cad0f161602001c761083900060018001007e007c05283d10ef213f45f085eb045604fc14640a581d64a0c4109144806f2334002c1d5045d000e8c9801f0006043c41c8401077a203c7078c090141000e3e7801f021e000c9788bc48007007c0878b15168e000401f803700060cec7e8834506862be455d8adb07864794063831703fa07cc6048272800700fc000801f021e00dc2958b83176e2c545a38bbf17422a4c5258a0d000a23dc4a98981133201ac8ee8adb00062be41e187591b8a14446cc83ab01561f7c0a880a5234e36e476092ce80072efc5db8ba1003e2dc4035803f000200dc2958b471526292c5068003129e23cc7a680ab8eb2050c2888efb17aa1e44386888a800714ac7d7806b0eb2045400140058a56007c0878bb7170625d463680ab0172255c4ad8ced180a21f44b5837f168e007c5b88ba11496283440080050a22190c0d283ed210e04e205ccbb7174201ac002caf90eb22d1c00f8b7117422a4c5258a0d000a23ec7028c0502863b1c28883ab11322f544948f410172228c2c040e584020d9c18b400595f22d1c00f8b7117422a4c5258a0d01722eb407283e1000605442ff8c8f0b06334405a8c09040600b2001c7591b720c940018005075608847bc8da11336050a072c01f022e2dc205cc3c30eb22a4c5258a0d0e1240143588adb03ba00b418b80b506ce160c55d85ff035a02e44cd80fc815731b42958bb70eb22d1c5c1801f16e22e845498a4b141a02ac4ab895b1c0a301447f81431b8a14446cc8d310fbe05dc5ea40ab9706007c5b88c6d17423ebc2958bb7021e0dfc5a38a4b007e175c03580ab01ca2b6c0c380fb16b9039610c91dd183a3ebc3ac8bfb211636844cd8114815725d43c38a93141a2eb43b483050e2603b405d887101ca02aa01bc0372311052611083eb0649050e16e870f0f2504e67d1843505ba0ed208bcc9d027e323c66885ed17de41a208acfc5191601ac1f58bd501fa1c3478f40fd9f8a322c3c9879102b220f207dc6db03de30a42f2818f027e323a01bc1450822147430c85e4806700dc019859f146d03065ae84751759000600f80591b76007c2cc8001021e14c48c9406b8c864182000c01f0b32043c01f806b00022d1c1de80fc80d71ddc13f80fa8003166400f810f08460454153803f0bae14c45d08bbf022e2be40608bb7178a1d645498a4b141a0dfc5d687090002190c31f8bd50a26266472387910f260b7441e85351f5e31ec4c74001976e2f143ac837f1bd200040354117878603f2000cc6d1f5e0002060c0c1103a060a060c183081e14c404780c101fa20241e38807078a14e490189f30d86021c0ea82cf03ea0c0208ac01f16e103ee41a80fb057e1ef4172841a81fb0cbc21f8c0881f71ddc41a8830807f007c02c8e17003e198c01f8531021d03ce39982b90da900fe00f805901e6198c00f810f232620e420283bd007e2042079c01f00b2198c00f810f01e6406c8c940f58f6e2baa079c01f00b203cc00f8663177e043c20787ed17960f0c01f844081e7007c3318bbf17422be45a3810f06fe2f145db8759003e2dc431a86631706334c15385d71bd201ac00087ed01e62f2a035c7591bd212a42558a93141a254c4c0859d17f630c48e44001978a2eb43848bb70eb22a4c506897513161da438a87130002017c448893f11ba098403540f3903e060a054c81105ce2032035c6f308261aba01fcc090bba30ca01ecb9b16a6344c5bc401f803e00f401f86571082424201fc03d007e01ac3e3927f07be4802035c7c7007a09fc01f806b1c2e00f4421801f25361dbc177840501f61f0c30b8f0b0b2a13242c8406b8f8e385c01f803d01e600fc298806b0f8e007c01e827f25361dbc964881f0f9e03ec06b8a430b2213243e18e2b05a20df418c8397165e2d1c5db8b15143a2b6a035c03f007a02a403580f3a222176c81140a9815200f493f821a80d700f400f87c704fe00fc94d876f103e03ec6ab803d007e1dbc00f929b0f8e09fc40f80fb0f9e49fc05483d901e611fc246866903920de407a808725621c1c0358e2b05da0894266825a81f73a7c03982e90f7903ce3e3803d007e03cc88885db2046385a07ac13d1f2d03ce07980a90cc61f1c2ca80b5080d03ce973801e81531f1c01e87a3007d027614b87be80d72be45978bad168e342c56d403f85fa00f601e8657003e32042dd803f015e378201fc139007a195c640801f1ed60aec3058be31b8e00fc3e3806b007a195c15d81390c162f8c3d4818880d700444d1403f81161dec1bd83be807b04e400f87c701e61234244803d01fa00fc067814903ce02a40b08115013a02340a181170bca03d405985ed0b1203ec155806b009902760078e4d0ef202748884115803e03cc2468489007a00fc09c80fd029204540b0c2690ea9))) (q (ReplayFast.packedGroup 6 0x33440ea88470786119402881bd026a01cc3a780d704ee245209ac1d501a21494290865d026a013415987e309c506f60ea813319a21c1c423883310962124068827b0e9e1494851865d026a3c0c3e591c523a601fc9378313037a2b4213dcbe501ae16420ebc0d717c901460ea88471096014406883c30fca1f842e08317027201240eb89070e7209ec161825a88cb075406d80ab19a220cc4258849078628ac1c9819308ca0c6409c908d0a3614942f190a31da243ba232c3930fca084e2c785910a4a1df206dc0ab19a207541e180710fb204e2055c1d501a20f0c402845f1c5202ac7228293042502ae05581d70526036c0b884538fb20c6206dc0db00e60c6448a85230fc61af20eac3c31022114c0ea845f8c2a0162229c3c3101e20442938083002a112c74e80731d3202bc84f444b80da2fca0eac3c3101e204429380831c520a5c7228073015605c40eb891481a30f0c1b58f71062e0c6402c80d1018e075414980730896203c293881088970f0c1b5831901a23dc402c80c703aa0c5c0eb8293109620cc3e5844b011609ec5f282e900e6023442384f51b69112e0a58333083e0e3a174c089010e021400741d587860752099c84b10662d2c09980fa85670f0c18b83191472241c06b81d5a25228aa09ac3c306d244cc91083190272033c06b87391d32052c045819304f628aa099c84b109220cc5a5884702661854668870705d20acc0ea85c117ca04d2159c61519a2212c4198b4b05663f32174c61519a2212c4198b4b1c360ace06b8be523e504ce02c80fb8fea2cea041c3c3101e204462d8c8f0e92059c57a81fb0411020655787fd154900ee0d6867e80731ccc7d94011802209c200dc5ef18e9004e007918880233034174400f802600440078461200e117c4d38849007204cc3e5908f0f8e26f424a80810896006c041847b0eba43c449e836908a609a423e40398f8e26f42309007007221248c140398022003c00980390f9626a201cc30300721f1c4de8495064211848038011001e004c29d87f50fd61fdc49082b3134d00e618187c7137a00440078013007200ec3e5908f08f603ec4af837323ae1fd48c281b3124103ee3e389bd092a02041f787c922ae118480380130022003c0748eb10fd623f44d388c513921fcc3fb892101f60ace232892284e71b6439982730565127e4bb86ce892b1f1c3e48461200e215c008800f002600e43e581b108fb26f4008800f0026114c3fa8921033a438223dc461200e16f422944618f8e1f244de8671044a004c008800f0fd61fd43f987f7134e248407d892300b2116630a839b228d112e3e389bd08b2004c008800f08be269c423844a88bf1f1c8c3445d8c6e361a22cc4530f8e26f2229c0592189114636f8c7e889744b486244458b8e1112223c61f20ed111636e88e4888316ec30f8f8e887f213c75f4435894a3a5c65e441d8b8a012c73e837304ae023404590c10f7226ac002c00504b90e761ce8b848123024402882528837035c84a44158a460c7457a858d0c59065e3e487cb1e4607040cb81b1011a132a0e1d0c1011a3bfc34f86a702da070a209c8570b8e1e9a202c9cb02e61012203c9cb02e61b0c202c52308c21984039424b90aa17141b887c922161fa44ef8b8716c22eec3688adf094a092c5d840959b1a02521fcca7b00022a6a1fbc7f516310f7e2928c7c87a33b2c8da4199833204aa1dfc5bd1bc10e7655e8b49073a2c5a0bfc37b174a2d2c58c8bcf170e2afc5998c5102fd0ed67798bce873b34ec5e7438b9cb62dd21c1c5ef1b0d0e061c9838d032630421bdcf69098e488a1bccb0907de2cea1b6cb490bf22cda197c4c706490c8e32a85670d3d0c0630f82c685fb2d2c57e90dd179d0bee1cc8f551a510bbe3f987f5171d0bb67888b3285d74884039400d864200342e28da116960bac5e489df17763b543e484a5170d0bae5e7800d0b8a2ec44a387171ff22f3c5d88717001a12ec6d089471776327c35781dd08ce09143f88b33209a444480b82eb133e493c3e4820f18e10bae5138d73255509162e28244801b00345e642e78e3243ca006c4bb003e2dd470a800d05d62e92006c2e70976007c5d8894717920bb45d2800d10b50bb65ba8e1505d701646918b96801b251c5ba8bb10976007c70a8849001a1602173c4bb003e0b9c5d842e990221cec72142e796ea38544a38c4503d62b7c04b8d2b157d0b966768dec85b7274c5cb424f8dfa1bfc13b827504de287c17d8c150d7e47e42478487224e01cc4cf80cd0faa1f6c1278454859f0d5c03942bf925e33a44e942bb999a2c6215cc3a506960a2c3e5809316310a362be85c5203e3382144c49f09462f5a13fc7f5172109ce4248271901e20341e28e4284d33dc48618261939644fa117c199044908ae27a86fc806f0db4025803704b5089633580010cd9086e74e8d9a8403149c31641fd97261fbc5e541ef83ba1aca0f3c5450aa21a9a0eaca4301ae01bc2d18c470fca0c620e2c6d7031f1704526418981ae0dac2e2910f0259061e3e4911483070d0c10c8c391b5905de3388b871e06365a0b2c3cd1096203a0b0c849101e20340acc623188d042e1b480a2805f2f345a581ad0ce22c640748599068a00bc30a85c11f7219747e68bb108ce122405a91230216205445687072079053e3e48b8682872c645998afd0b32) (q (ReplayFast.packedGroup 6 0x300c78180eb12a625a488d859d0cf6038c0cf8e6f0fea2f246d58b6081d7016431581cb1066446c02c81df039618ac41984d906fe01642f681cb0c56211c4198c0318da16042338faf1832322c48d8f031012201401387f515362f245e18249074a0c842ec812f096203ac09888bb10e21414784862d176201b460a40eb81d637443b643218a0e116c444893b09d215642998dfb1ae9092654d8a53067a31b42c18cad007e024c5d881dd0db21b520e5c0590c56009c2f683fb04921f2c36f87c909ca072c5c48b0b16f2139c73e8b531736364c5cc87f904362e720e5c4e500b217b4315802703be0fec12487c90dbe1f2c2778511064217b402c862b004e14440e58aeb10ea2ab20e5c0590c56009c26a8aa11a76072a26ac0590c5617b46078aaf0fea04348ad85d109aa1cb43b7880f0f7615bc891451196722b945808c0f154d13be27280590bda18ac1fd82490f921b7c73e87c709dd143e1fb8b0889df13bc5cb8b61170e2eec6c98bb10ff2086c5e144ef8fea2d445bb8b8d1b261fcc5c5821b171d139602c8b650f8e1fd45ba44d98fea2d2a260c7f509c90c865708875154509263e4832104921f2c5854249864213641fd81df00b218ac01385ed049239f43e58aa3160221d4570424986423f0419083fb0bda13041248d9712050c8626c83fb00b218ac2f683211cfa1f24277850f16a21fd43e38b608a1f143c28884750b0225146368ce912d2144c6898b8d1aee2ed2289cdab170114465bd8bab1b2e2e9a287c6d90f8e086c055c0ab0a221fcc2878b8e8a2305dc5e4450f8fea2f0a277cb8917362de45a98d930ff22e642778b9c86431f2419044ef8db23caa190c32109b20fec0ef80590c56009c2f684e709de2a8455787f50f8e0432284cc6d09e6160c3838df1007d140e47b8953204236e2279c97518da3eb2277c4ef15d621d459c44ef9f0a361c57244e795de2ac45bc44e595da2cec5c48875155d103e208840f0025136602c83fb03be2cdc26c8b6f0bda2dac3e48b4d16ca2d9c5b184dd9aee374468944d996ce17b473e87cb0f922aac5828d8716c50fee3e383fa89af2e443fc8bbc89ab1fe455b447b974a2d2c5e4803b8ac200ea1fdc0591cbd077e02c862b004e17b441f836f077a3b144258527229a18b41f083fb080205b422a82d105ee02ac0ef8b9715da2e245848e5f17221d7409a89c31c0a3ef45a887c91cfa2ddc6078aae83bf300402c862b10963b1429383bd229a100472f883f08f6041402c85ed0c56009c4258ec50a4e0ef48a683e108020fec1b7862d02da115417b80ab03be270409a8afd0f9204320efce1503be380223dc0590c56212c7628527077a4534200847b0fea2afa23dc83f00b218ac4258ec50a4e0ef48a684011cfa016423d44d395ce344c575447b9d8a1fd43fc847b087513463fa8bba899f185c02c44cd871e383c0b38072895f16f425785911f1a132e06680848993163c2c884891f42449c1c744c79b8e30a404244b580b24132258c277072512be87e9152894f1afc35e8203091e01ca251c0d70c4216421b0c2a1040d0bae1ff838c810f0ffc0094085810a021a044c3611dee0f2417540878112021c009449583d60cfc6d88c691a3d001636f85c50f960124002825a88fb1c1c38b8ec5179d11ee5cb85ef16c234343838ec5209904365c3810d17fa44aa232c7f70ffa2e1c0008b7688a703541aac5bf1fd90c4e88892c885d3444425842c38c3e204215ac271191e18941e38810851f192c8e5427d86ca09ee42b87e884b3495c82e80d5248e43f210dc7330413203435e852313b9075663486ae829b2c74099c7fd16a1040640886251d39036678280a2805b1f1c013802d0202023413e80d8820300b406b813300e23dd42bc8101062e4884150804d101e1f548604101805a035c09980710af2429c3ee90c081b300b406b8133019e3dd4013810105d244cc02681f7062e0d9410486150b1a3c0c06c87d9101d0366383873b01b2075412c8e5d029908264088815203a1f8c383873b1e0603640ea82591ce605320eacd9d17910536147807f1382270c14c8da71c0a1e4499141339c8a01cc40a85250b1d040601680d71eea11fc257858f1c8a040418b92210542013440787d509bd040623f8027214e137c3f1821a805b3dd40138319063a3f342c88593214e3914314847f213e07dc3f182e9055602340a68100804f0f0c0ea8849109620cc423802d002a005c01382c30266033c3e48319122a0d5485387e30fca01c42c982b50926050415581a9811e107a099c1d5026606a4419884901a21f2c13d4027835200b400b801503aa211c419884b109203441e18027062601343e4845306660e3c1048f9f0e661f2c3ea87d7083e1af404682ab1a01114e0ea83c3005a02bc229420987860e4c104806d00e20a5c3168cd087071fd45bb4313805a07541e180cf1b860c6410187e51c8a16420d4c02d002e00540ea88331096016422f8c2921b2413c0d48f42858700b400a83c3193a02bc7348914805b0754419884901a200b409987cb00b209ee3e4911d1e06300c13d8b1916ea2e5c1c18abe84f709ec159c7f5161109ee69d81bd8fea2aba09ac81b0fea1d745c840db85de273c5cb40ab977601463fa8b8c805b02ac66881d507860144647874701ae04e401687e50d76165a028c0db0156) (ReplayFast.packedGroup 6 0x144416086dd0dbe0824423851301ea2c7c5908b1d0a362ca207ace2d0266144c28e851b01ea2ce228ec7fd1719146e6c985ed20ee1392289cb2716f62d545d392d31b2a344a288c847225a0162287c2c10dbe1b7410488470a1e1f1c0c3849502523a2c684861f18de3fb224ac7f5092a2c22287c7db058104a642381291a110aee5998abf05762d2a24acb8b16a22b3c5768aaf092a2d92283c50f1b3502ce059808485830b044238507213247a4423850721320b04396850f80021392283c7c705821cb43a28c0901b514160e58ace89df0bbc05644e5a28638cc59542c18f8e211c406880f09ca01c461b86230c32189c28f82c1004e0bb40138847101a186478242c1908e1f243e38f030f960e5c2f6820905823b1417b84e79e0a0ebe5d88b75075e442c68a42c182e60b0405583d689cb1f1c423880d101e05cc0398c4722460a6c3e284e50c1e1a4c27344eb96fa192c5c644e5908e1f1c97584e50c5a1704273c0d90fd11396423912d000d082639e86d1108e082226ecafd15422b945768ae315d62b843258ccc89b31ff456244cd8a4e272c26644d58fea2b7a20fc1c10b921aa2079c7331f3603cc20a42019022080440743cd90960f34787841f1d39130676c810113960582203c84924150fee1fd8406895b2c8c3fb8b9688b7066c11244579092058421d83d5191d059639681648887115c1e983d5191e110a22bc8370875110e7218a0a882b105440a443b901e20443a48e42884f1cac793441f86ca0f2a203c73318b620340b98073053e101c7e444198832016489185011f3e152c0558d8888331c0c8d98a1f224602ac7cf43fb8e72203461a852300710e2e4e98b66866f16f4429915a858b2ccc35586ef066e0e2c18186bd091e3cbc5e7832d0c2a3f341628f9e87172ccc1c586bd0d7e123c24381ff03ea01cc04280cd0b2218a454c438b96661aac377833788762952196c6bd0d7e46cc50f8ccb0a961bfa167c7710ee6004a15cce1911810ac64468f7317e90aae424880c835302340d4424f97622eec58c8adf03970cfc47a41938e5a1dcc37b87710dea1dbc00981930396093c1558bcf05620e4c20c42b187fe392a155c76f1d921cb43b986f70ede1dc400981930dea072c1c9424f881648320e5c9cb065a41320d7c6ff0a961c0a0abcc9f196a410a096c40920e904a689188470c4e426205cc5c506d60354094400d96ea17147918daf174a2f243e481c5170e2dd42e28b611776129440084230ac22a6c50a87cb163200344cd812d1c7a17b4301860102ae2f0c2c790c30b22119c57e80c901a612fc498892f12ea312c0d78bb10e2e000c05c41af8b1e3e342478fe5059e267a006c7cb163217145dd84a50ac21e1c4998ced1b4212fc4e68ec708ce2e5c5e18bd1048a163c57e9111001a1cdc7a48a9103f2267a0abc6710bda3bcc2c78ecb03962ec2096cb7506e204145b08bbb1366266c4b584230ac21e1c5298e3d178604b43e48b871aee36ac33f8b970c6a190c31f819f02ae2ec43f88b33253e0ee498087370885055e38b88031a66055c0d7412d96ea1f240278bbb16c2266c71e8bc3100217141b8896b0ac21e1c3388b871aee36ac33f8b970c6a067c0968dcd01a647d43f8929f00e24ae482390cb1fca093c04583ff09d5095e02c9096849341fc5a5410d97922e940178b61177604345ba817780b205dc0efc5ef172d0436017810c83972eec2528467097e24c4497897519d236cc4e68b96821b17145c38b61177612945e48ba50ac2043423384bf125e312c6748ec7139a2f0c5cb861503663f343ea80d302872f94924851706a2374a086cba5170e19742c78b971e0617b426e402f8dc6092457e81cb021a2dd43e487cb0b82456c423884b056200bc0258257011a04d4155858e805f04345ba85c10dc6092457e915b10962d2c4238bc90f962c643e48b8703962e9455f81df005e050a158c2490145077e5d281ad170e03a419e8a53142a2e5c7818f5b1b0e254c4ad8ced0bea32b447f887d12d6400c69882b918bd0436085857d00b215f43e486e304922bf40e58ba5172e3c0c2f781df1696212c3e58e7d021909263718369004e2ccc15887e90b820922158c7c91092211c1588b750f9617040e28bbb005a20246538c468563009c599857d0493016478941df8afa108c02c8b970f922e1c3718afd03962e942f781df1cfa1f2c4238b19067a0ac4071859d12a6256c67687f911fe25ac5e183270cf6109c12442b18b9a012c37191d71cde005c538808d09720ac20efcb97174a17bc2be9212839721242e3915a82b33b640ac810082fb009c82640eb866e0e3a055c7c900b218ac0e5883303be009c2f68f030156484c72d8f03098102ae02c862b039620cc01380ab1c022bb2055c7cb01d6016431581cb101220cc42381df0bda300c0be86ef015604be0978b5086430e4c1c68193083d05f61b986e30096173409a808d011e107c865931d071d04d60be90c081d71f2c075412f8fea2d82075c0590c56072c419838b00b218ac0e588330a1e01642f681df039618ac423883318063c0c07589f514f62cec5c88b77172e0cf466983ef026a31b46568581025e27044e289c71b4e33b44b7887d0b36115c6d590890cf241ec29688bf125a12b2097c3ef025d04d64df812f826a2e32075c0590bda072c31588471066))))) (q (q (q (ReplayFast.packedGroup 6 0x9a61db889f20a6454422a40d181a2067463c80d0848336a460b40d181a21f245c04129869216ac47582d881a32f1c0688af7025208ee02c8b9103a31fd43e38bc881a316640688b2d03a220cc8b841d181a22cb41b585cd0f8e09a40058f1282531f2c0e283030b9a074473e81b3110a04a4104c1df078a3034722880c83bf20443148e9c83a317344198bc90fea2e4432e81c709124b7a0e3c5c500fe18547e680d325a906760008a8082f744442c7859122ee12243be416b8dbe0dbc4ef885505ee1704002808f1c6d05961b485c501aa430c8f282ff0635036e12087eb01b5056e0f8825c81b72f0c06d8bc8821b0e745d140db96c205ec5dd40b182de0a7c18a83d680ff036c0008cbb1b36007c013805908be15f4058815b10922f9c0b2810d0b5e17143f085c100fe1fcc5e48ce1177647145b0863502f6178c61483bb0e0e47b46e98357240501fe5de8bc316fe2ecc5ac8f2d00fe19044c181d0821b036c0008cbb1b36117c0588165004e056c4248be700b2007c2c78fcd08ce45dc05a813f028e05147d081c702d606743e4810d0fe62ef45bf8bb3086a2d6473787cb02050676708819d17522b5c0f586b306923cfa0cece110fe62b7c5e48bb106921c240f5904082d7123c647912482cb2d0c3f98b4a82b7117c02c81b310221714891816b0339053633e8dd11b01036e3e380da825f447c7228749213504a600f84d681eb212415a40e7859208b2056c7f516a1006e5d28b75172e006c55f4081803e4132035c0e7157d010e3bc877b002500f609b83948067077c5ba401f8f96144416086dd007a04a40a68033007a0b0436f82090dba013c00f87c91bfe03d40948511108e01ac3e382ed0c960c9201ec033008600f428882c10dba1b7c5a68b6515962c1459b80810f922d8a040c4a51a8e46744c38b1f118a42741c54033808600f428882c10dba1b7c3e48c8d169a2d945658b0516c612946a38987118a274c0198b66808700f45b58c8d0f9204bc01e82c116d6007c28886dd0dbe013c1048dff09d603d200fc01f108e450400f8027007a1444717401f807a0b0436e86df015a007c0948b4d15962dac5828aab15d24484772834d0086247c3e48e6c803f14440408af3161e1f2400f84eb025f1f1c5dd40818a220ac416085110dbe0abc16086dd0a2205343e48511010206342328b20815b0b0436e86df04122b4c5aa8ba7161a2acc3e4818d16f500f6288803d015a00ce84e8032815b056c3e382c10f9600f42be85110dbe082442380ad0f920dc4781812f1d8a203c40683970bda139a056c20905821b7c36e815b0f8e15f405687cb0a2212520adc03d0a22009c0b284e48267188c63e412f8e861eb463e8c9508a900f63e382c10dba144409785110266009c256813302b6009c28882c10dba211c3e48f7b1e0600f411d8b9b16f212946c9828f0bda3b645ce423b8bde307c4a28ce90fee46520adc5110412134a099c7cb04120b0436f8511064a134416086df0412200411d8b3f145a29ac5638b0115ca11d410c833f02660cbc0ad423b84120b0436f8511064a12f41fb8e0105821b7c23a82091002135411d821907d238d482591de864b2e2c5678b09171a2e5c59d8aed04320d0c1f4904a80d72ce45bd8b4f160e2b345be8b211c6a0fa48a08aea803f03d464687c701ea144421f801f006727ac272401f81ea1f1c21f8511108e007c2f68f0f09c9007e423820905821b7428884d90f8e03d421f8033075e1b7c00f403380663c145b0803d970e146c5dd40338dca2dd200fc01f1ca22b2a00fc03318da1604782801e806724c44a992bb007a1424019833f182e4204192832714022d5c5dd806b1ff6166c10a821101da127221fc51105821b7436f82091d8a1cb43d68c6506e213ba1d7c4d901ea0b0436e86df11ee23f44ba88c5075e3b143838cf10a110ebe16088fd118a1f1c07a85110dba1b7c104884709ca3c3c21f85ed072e46543fb83ae8a132b245668d1315a9136607a820915e22c3426c87c71761136610482c1174e1b7c569833f0432136419283e107ea047c59344d984120b045d386df15a6086419f84d9173214445c586dd16aa23f446289d31eb1136684e89eb164e2ea41fa8325183a354a269cb8b097b1fd45d842398fea2b3a099c8fb180a234c47b8975158e2c0410c8d4703d60cfc099823881eb1f2407a43e991f6301446988f712ea08646a381eb0cbe04ce25e86b281eb144416086dd01ea04a40a680f502520b0436f820902662b4c5938b7b161a2cfc93a8ba6826703d409482c10dbe04cc5908aeb16722c1c56690db16f904ce07a81290a2204cc28e8b28826703d4094851102660ac657f87fd161104ce16086df0a2203d40948133094a351c157c4d9159d04ce4c388c51a2503d616086dd0dbe03d45b18b4d15962dac5829101055d03d642380f5213217b416086dd213a0dfc288850f020a1b7c1048787100204cc51889e916aa2b9c5648a6f166a2c0c5ab8b53067e08640ad8477056223bc4788c2511a6301463d8cf105b21b2c3788faf0e4d0ac623b81eb0b563d3418685090176233c158413385821b7436f820902664b944ab8c0507d104ce42380f5213217b416086dd06fe1b7c40084750b0225144a58ce9126a00cc77c92bb0266344c269815b159904ce16084750dbe2bcc9048ad481eb) (q (ReplayFast.packedGroup 6 0x11245d890d325b61c1c5e48c890dba0cdc32d8c6a82c32e1c58c833f0432001c128818d11ee2d846568449147a2ec2089c85701f1036637f87030a961402051c07f0f8e3c4c82682ab10920822032c5c70f8e1fa403280d904e2058400387f7014503662e387cb00ca03642b3856d0fd204743e3819b00b2182c76d8112855b3bb43c141138f9601fc1cf80a31f8e0ab42e7801280cb047408985c70fd20d7c92b87c701460b1c3f58064858f085c15ac3af00fd06ce0d98058842f1fdc00341e7827a01fa089c0d90ada171c08e87c702260dd43e586eb032a070e0e284b4832b1d2c3aa806d05420a5c151831d06620e341c0832107264784512808b015e349c00b416d871a048620584090025044e4e5804d01b2159c2b685c7023a0dd43e587c90226137c25c8463024210b409e843b0765048600c89cb0f8e112c1b08073063a0a5c85a861f0e9628941c083308227272c2b687c70242044c317813d0202125c10b92e88243272c00c848108fe112c1b090b50639044e08982c308ae33fa089c5670ada044c0e2813d00b2065431841138e964ba42068501144903662e381c3023a03442e387e906be495c06c87c70226019403f813d06da0cc2089c5c70fd2048434f86a902260ad2090c0d91396189474e807e81b3171c3f482c701b21a7c353816d00e6044c27081e70a8e153c512807e81b3171c3f4834d009a429c09086a906ba171c3f487c707be09c430780d887bf04743e385c700ca15dc3f4434d8b8e0ad2163c5c70fd21f1c16384e3009a048435486230c1a4132163c06f0b8e1fa429184030d3e403409082b59dfe079e2e387c92181047608e801f0699047615a85c70dba214c3f4857303ce164c08e8c8483cf214c36e87c9056a171c3f485730f8e11fc24482c7088a047409083bf229e1a9c0f3808f011619ba0f3d15903ce14047f187850f420a4438142c78e22023c2a79158856b15cc42986dd0b8e070e02687c9038502a630f8849056a466c16380a88587187c424919b058605842928c46879709f457e414d970e3c0c0a64251970e094458c43bb97221d6c5c743af909200421d6c80120990e7615683330bca17a42a48012855b051461642858f221e6414282ad10d10e2e2528ef481974a7406584f70e5e184c2f48d8d028d0dde72283d31c8a080c18e8e45040618a4647858d0d850dc609783711c8a18544028203082a1b0a1b8ccd10836323a1b6c7eb06fe41621acc3d120990d363e384b486633aec003432f8ec220aa193c8530b7a1fa2004c00923690c962a685470bc50c6e044903702e218ca18ac75f0f12230c7ec42ff909a111a17dc007165d09ee1ac827a85831afc253820303f6050a018c6b10062372c4be429b8eba0bea14cc5c51b5d09862f986371b0a274a0e3c1df04c23b62003c7c705362ccc5968eb716620b045918b290eba1f2c003895510922c940678b1b16522bfc14c81c70f922a9469d8b20856b212430f85bd0b1e20441ef880c8537007c15a41c78002016417f831506ee17140c5837300fe071c30a865d1f9a496c5f280b107ae002414d86d504ba012c6e943158002382217fc16500b1001e155800685f70d248684007800e1f1c7828b3285570ad41558506856b2cc415a920c85573ddc17d8f050c1e0aac59742fb965e2f94424810102de1f1c5998f05077e016216cc16f17c90b2629e82ad11290b162ae84c485831fd459942b99c3a0eb489c42b58002292210ed285043909fe885841c8053205c01441978b32065a04ac001012909160008a908477000492441178fd6045a0a5c33d05f5002e000800a819f3abc03f4085819e021209dc13b010905060a08084818b031404240c981920212063c0c70109051e0a38084815f02bc0424017802e052a00ac015029507461b68b3a836b1ff459741b18bde1b320c7c6d9031d068e0688ab8833b2e5458b879f157a2e1447e80e90c9621ea0cdc7c7209906662528219093d065e52884b30b3a344c0748aa882871884257413d8f8e1ccc82680478e660004023920c81bb10f415c40cd827a021205fc737087a02fc00a84af00b102fe7f280bf00b2035c1df40bf9fca016482883bf008e000439980dd0b7a0f4472582c515f9011e39b8fe5027e011c0a18059222202fc82883bf095e033484284b0828700048d48196817f02fc7f2813f0e6e050a0cbc7331795050e88885e9203a1be41ca8393231a066c64b85a5044902fe7f2813f017e12c40b985e4817f3f9409f8c830e6e1ccc2638143010a272c0b880be808f3f9409f8737008e1be42f587371fca04fc39a8fc70666000448280131926065c0d190bb07960d943e94047808e45f20cbc001036a1cd47f28fc7253a3ab40b88319066206a20a1c4c709fa17ac0b3814700e613b4042410398460fea068c23b0b8a040c0e88b910002062c5e480d1001201fc5f2896081a307445c88001179225842e281d11722062c000810301a201fc30a81428317034c30b859083131f241b881c1036206640cb41038b8a1f1c0ce827f179102e606a836b009e062405c87c91bfe123c7b88d1d063502e605c836b0b8a37340c582450b62040a13fc65d04fd06765e3819d1e350abe6e98a4520da1bf2068c0d103a22e4400080591aae0aba158c33f1e750abe5e487f71e3601fc5968be51d890a3e10c833f1fe1) (ReplayFast.packedGroup 6 0x180c401417787fa491427b92b680cb019400e4161918208942f141578c7a06c20a9c5910b26101424941298b4e2032092c60b0855047e00c80d8822f0a7c0b7807280cb07d40ff8073019a36f2016ceab16c50036006802d0dae01fc08b86bf023e0194013904904190196006802d0dae01fc08f81170d7e1af4240848b00ca071420c80590659047e00681c30059045e0f3802d801a00b457e81170b82047c5a58125003e1b745e787cb07522ec45dd8adf03d62c6416a92bf11de119c4698c05051e3b54020849b09bd049608f8b4b001a045c2e08bb117762b7c0168afd17920b7c0a98fe0823f045c03f811f226a2f3a08fc00d005a2bf408b85c1023e2f243f887cb20b1047e36e885522b5045e02c8065174a00cc5ba8bbb15be00b457e8125179e007c5e481171e2647d408f8b4b0f962b7c16f8bb115fa07ac54d8a1514a62c648ef8219187611dc11b8129119e23544ba896f062a33c208fc01f179200b457e8bb10f96047c23e83e1049d045e19f8fe0805b1f2401640b982fa001a016c00d005a02748268027041902761b58059062603546738f70805b2e1c05c8b4b15be1f2c58c8343177608645d8800d00ca2e9450a8a53009a2afc0d680e9022e01642e0802d179e05fc0ab8bc9013a15542b785691f8e05841f0832b11fa22cc4b782f5050619fa0b0d289071a0e3c0bd8267028a004a04ec6dd00b2170464290c109c2122404781a9064a153c7e3849106420274888415781d20d0c10c82df0e2e417c0ab9005132e243c0f48761057100b600685c10f9602e45dd8065003e009c016839724a9045e55f8b8716322d2c5d28f03022e0aec0138bce81731f2405c807f079a2f3c7648363096902e65c3836517622eec56f800d00ca2afc3e58b19068e03a410c80b90b8241c45e4807f079a2f3c84b871720be25cc64f86af03ba119c18b858f0c260f2205ccb8701d201647818e76801b2b7c0068abf16c21f240b0400d8f922b7c3e58b1902ee02e457e833f001a007c5e7818703d6092c5a582d511de30145dd821918e1061e03f8177001a2ec4368829916961f2c58c80b915fa2b7c3e4801f179e2e1c5b0872b084e2eec0ee8a1f043212940c382d4801b01943e58b1902ee02e457e8adf067e17143e48ba516c22e1c5e4807f0ac200345a582df177608642528153176204f40e086c3003a119c7818a6483832b7c5a582df03ba287c11b86ff11a21d5c4cd8248833f16442c780d303132f94241400d8f9605dc2be80b9179201fc89a8bcf00ca47d41bf81890faa003482c418980fe01943e58b1902ee02e457e8adf067e1f2489a91f506fe2f3c5d28b61179215842e28b8722b62eec82c813d043212940c484671d9612fc15f8b968313164c36180b503ba287c18681878dfe2614477416382c62dd20bccbbb00b20b6a0bbcb750f922d840328ba501ce2f240b1c1771775054e10c833f03d60ac47a5412580b20eb2073c01f04ae2f3a052cba519b62f22032cadf00ca2d840738bbb014a1f2c05c8abf0f920492052c06516c22b7c0528bc901ce2eec00f8bcf009e2bf419b86d1176207ac3e48b87094a058455f87cb1632054c76a8b4b130232b416a416197761f2c09240e7814a2f24071c01f0969029603f80a51762038c07385bd0969039e3c3807f014a2ec407180e710ae058c0b0813d02f2287c0c387cb073d061e85986ff0a961e0c16685cf046a3bba0bcc0a5176205e4073416382c2039c0528bb102c607ec0bcc7d50d7d058e03f80a5027a2ec20b0c07f014a2ec409e807f014a2ec4071816102c6413402c860b1b1a03220b1d04d1bc201620b0c0e710ae01943e5818681cf1f2c0328b61014a2ec407385bd17761f2403f80e315be049455f80b915fa0d648ad41538b7a0622092cb87031a2c62073c07f014a2ec425a80e39092340c08140a580fe1bbc0328b6115be013c3388a1514a6039c5e78849075e27ac08084c1000e2d2c1cb8afd05be07ac1a48a2f11de23a46568c2511a62fc4480891108d60d3c11b8abf0f96172c3e48b1906f62e1c60d8211042a10bc07180ed033e0494431886f02de22f446e83d702f20a040a982630149039e032871701cd044e23386ab16c209d4105875723d5039e40086ab00fe2d84764904d00b2182c20b91b50f92119c6e98b870d5e49ac4b98013189609d4105875719be2eea032c5c704a20194424885710a6058403f8afd241a413402c83bf094646d43e5848908fe01cc94e808504de039c0fb81da80cb094403286dd00fe044c57e84c104b248342e383651d86414c1db8269120e019c1c982eb0382058c84680130c160c8a12cc0650dba2f241288bb102262bf403f84c1179e2b7c5dd85c70f962c6410c8b4b073e0d0c0ab81dd0fba494c858831702de15b425a82590c3a4032106cf13000d044e12880650dba044c0b0807f075e171c0d982ec82c32b7c5a5834917922ec45e787170419044e03286dd00fe27ac3e58b19179209445d88adf179e4b6c0b040659776171c032827d1e4609ec0898afc84a3171c36b825108920f2c03242519092070a089cabf009a2c6456f811306fe0ad40b086dd10a60cdc222844916ea126c6278bb082c32f3c181807f208e04f436b8f470969044e2e3800702262f3c42481b31e25044e4008113023a0e7a089c00716322b7c181811302c2))) (q (ReplayFast.packedGroup 6 0x212410d807e811f003c0718b61001e2dd402c8b971762006c5e4807f011e2f3c1d782ec811f17e424c4063880e4132007c01b001e028a024c6bd0d7e123c0fa81ff028601ca020c01b0b7a003442986df02161fa2007c01b001e2ec402080bf00fd0106006801b0c1600740fa81ff095d003e00d91b50c1616f4355807f1ba6105c92d88c12106003c5c381130e0e42cc04a401b8092010403f8bc900362e940068bbb0f922e1c0318bb10db204f40c786bf0d7a2d840fa81ff08ce121c24780731c06132c49a859112da061c722814e80c71f245dd8049008201fc00d800d04621aac065802f226a2d84031808f0cba374c2f185e924b63b4c09f8c410312051a031cb87094a2f245d285611696294c54d8b971e0602944e98de9034a06b44ab87610ebe018a065d04d00822f245e7871717761f245c3804900362e94006808f0b1e164423386af12e625ec5f888b318ba380c5b0847f0912032c0c58e7d017a01cc178885c8197003402487cb1632006c2c784890b2202d45c38ba5157e0bd45a5808902461fc41f084c9166502f637183730316012c064815b00e501263e4800d174a01045e4816300762d82020c0e7003e32ec00f904d001a006c4ef8b4b174a023c2c880b500922ccc92d84f709fe02f455f81ad01962bf406b804100e5032e3e5814b163101061b487cb008206c205ec9df003e05940c580c907b23a7c03982f3255d012600d808f0b222e940248abf03163a7c6c682d30da603242308277028a382c1ca4049811e1f2c58c801b0b2202d400689df1696007c5e78ba5068a1f245c382f5115a32b486e8afd01ae06fc065929f105e4602019c20912a9006e01985c10b8a012400680bd06de006c17b845102d60b2c002401b817a108c019857d19c217045b08bbb094a17140248abf174a00341188a1515362f2403f8561226a2f3c3e58b1900362bf412f8bb10e2e42f404781150c6a0e2c4a8895312ae180430189751c0a0a1464f41158bc613dc04440bd8066171405e8afd0f96006a052cba5172e3c0c4e98dd1014902f601980bd00fe1f5c0e340bd974a00cc2e28abf169606b45dd85c116c215f4670800d179e09845cb808f017a01fc3e58b1904860b94599896b037e451c31a80a4817b2f3c3e5800d0dbe00cc2e085c500920da41c28ba50afa33845b08abf169606b45dd8261172e023c2d78b1900fe090c599914701963b446514033801a00cc01dc02f096900ce019800d096a033c425807f1e1e02ac176403380661f242e84033806625ac6768b61174a16e40bc8b8680672d845d2803b020a16e45c38059172e00cc6bb80e7034500ee5b08abf174a0164019808108f5006e5dd8abf16322e942be85af0b820a346708b610302259c48788e9115624bc01d801b169606b416a8d29179e2ccc00f807f014a18d422c8f028077129458c8abf06822e94181800d046228545298a9b03ba02f45a581ad05ea34e4145850b060e045421b83eb07da01f45ea88e711160b8c2ad8389007502f62528abf06822e94181800d017a2f2403f814d0ac244d425f8bcf08ce0c2c1cb83a31666053c04785951f420e720a7cba5172e0ed46bb401b9632006c2be85c119c2053c5b0401b96322afc1a080590035053e2cc8bbb157e0d04006836f097612942e8818111d224bc1868309072e053442a82f702d6053c226414d816a2e945e48561097e130c2338109029a023c2ca414f859a001209aca4b141a2f5a05ec9df0dbe0dbc17b85c50b821212047c001030e2ec42f6800d0f962c640a98bc900b21854888860b179e2e9438b80bd02ca17141b98afd1776023c4a389331b421abc64f846703ba164c05a828716960bc43e48b87006e31c45b0820f0ac212948b5408f8002061c5d881531792003402c80bd02ca2bf42e28615179e1c5c305911105021f2c2f685d707f225ac4cd89b314062d2c178814f16962eec5d28bc9001a08c42f68a530b3200dc5b08561038500de371804b006e023c09a40bd8002054c5e481871762016430a8bcf0e2e182c5d291110502184c006807f0f962c6411885ed142a294c2eb83f9157e2eec05e842306de0bc43e48b8701d206e45b086e306362bf41a081c112d6266c4d988031e5e05ec1cb826f256e070c1c983e10abe177c091888b147e23ec471875705520b843c941c38cf21e443cc86430ec20b248b441c1928e369c7358c9e837315846e784a50ec21d7c4a88643112a23841708d59133633b469b40bd97622f2455f8ba5179e2c645a5814f035a0d1438b8281001a294c0748243166606fc57e8a03050e37240dc89b3136a02f42ac855f07da251c6d38e051325054e02c861702a600043e591110c16042c020c001003e00342e089df16962e941798bcf0dbe2c643e48b8704fe2afc0748345048606b459981bf15fa06e41f090251f42164c23f814703e2493c12e820f0082350c19441538002061c5dd87cb001a44441798613003e2f3c36f8b1916c21f245c3810b03622bf40e085c505322d2c19e87ed1e5e2f0c07f826f0eae0e0466f8153130202d465682fc83832e1c55f8049068203a412d820f1c0e31c20d8c6df02ca01241c2410b821600320d4c1470725061e0008187008e06a20c3c001030e00740ff911100b22f320d4c07f1799061e0068bcc82ff0514613417d8ab218e433c417b8762) (q (ReplayFast.packedGroup 6 0x4940098275231a00cc2928073054600ec9448d27059a28fa019c7c90226105c0058125002609d401483bf00b21f1c6c6823b2386173c0bb86ff09ee10e408b82ad015d007600280290f92044c20b800b236a0efc02c87c7017e0f442478049003a0b0450f81170dfe1e0c2e7920c80531f2400585bd236a044c01480bf07a23e34247842700920b0450f808e80531f2400585bd0052025c36f832701c20da451940298f92002c2de91b50052062c08a810b22dd00a63e4800b236a044c20b87110b7a01342228a331ba6128c46082cf1dd100163e4800b0052170401987c7000a01fc0208037001a1f2c04e8046806f185494881d71f9900ce3e4800b00521704020807f0f8e003401b8033000a1f24014811d0f8e003401e8fa510ba06142108e7d1a7601aa01ec7cb0f921f1c0058029000a00cc371800d04fe011a019c0050f92002c3e3800d0f9600cc30a8edb0f92002c019911100fe1f1c30a80f9000e09bc2678005001a1f2c74f80ff007a1b4c5fb82cf0702177c116917b0322493c05980c9008f1fac0864033800a1f2400580290b82010403f87c7001a1f2c0198edb006f085c3e4800b027a048a019c7c9001600a42e08591000a01fc0e287c7003e03e40038137059e05147058438800b1f2400580290b82010403f81c50f8e033c019800501f2001c89380370b22050c1ce8fa10dba0a6201bc07f0f92002c01485c1008200cc06781c50f8e001407c8007224e05fc94483fd002613f41f0811d001a44448228d2d0e0e1fac5dc8baf03962b72002c033019e1f2400580290b82010403f811d0f8e00343e580051d0210847d28641008e4444178803700d61fdc003912702fe4a241f083fd1d62004c6d3930913824152023c7c7019e1f240058029038a01fc002814a80671f2400580290b82010404480328083184c65340338f8e033c014807f241a1f2400585c106ca41c406781c5076e3b0c0a18067120e44442c68393054207dc1228146805301fc01487c90016011c00e804122223634169816109ee01cc01980d703f6032c066822f1b7900ce3e4800b0052011c020911105a6058427b8d8d003a019403987c7040a00cc94f813f08b63bba020c029008e00743e381ff04060a4c0fc829f17ee06a4019c0f9000d00a63e4800b0f8e1f2c06d807f01b21dc425b80dd00e21cc42ba802902c24114381921b000e46cc0ec8295052200cc02780f91bfe0c746b18a27010900ce36f87c50fb20952014c0db00fe0364167875700661f1c00687c90f961bec08380410fd62ee45c28b5f1d2600a2083c7c7042e003206ec0db00fe036416780330f92002c3e39111118213dc37d80dd00e6463490640d980fe036c3e4800b026e0504888814d02c2178c37e82e901b2041a0a6c07f01b605048c087c90016444408e87c7001a04dc00383f500661f2c6e980dd1486034c07c80050fd608ca0a0c731144a1bfc53082910f821f543df41378f92002c1e080ff1476460409f85e9073a05bc06e40db80661f1c3e484211f4a04dc06d91d0826f00cc3e38fa50f921084006857b001604740a081370b8a01ac69d8185029748340a1c7c900161f1c0a1807109ee43e48a3823b02c23b4c2a68525188216545ed80ae82871f1c3e492b707fa0ffc009930709fa23e20a0c7c7001a19043e4800b023a1f2c2f6861302821fdc0038e39256e0f84741881a828327044e28ced12de36ac5da838b034504de01987c900161f1c2c782af1ba623e2019c7c90016007c03f861500661f5c32e8dd3047617a439d8212823b1f1c00682170f8e00343e5811d162e04dc159813d878e117c00741378f96047458b87c7001a04dc159801f00fe117c5f2823a826f1f2c08e8b170f8e00343e482b3001601fc27b8123873601ca08ec7c70fd6003201ec7030e0a3a7c0c9803d059d00160b589df06de0bdc3b985c1000903762ca85910b82374a06cc01920d9019603281ff03ea08bc2f08073099602ca047c7c901b21bfc08982cf011e0d5c06e410b82160b3a08ac09722160472085c5cb10a61f2400f87c7036e042c351904d0227182c005410b8cb24132080c3c3204e0802073cc2305dd00d65208a4b006a1f2451b405980b216f442481b281c3214c02c860b077e16f42b98537064605a4070900c81970334059409b88220e341c78137011a2f9461086fc811b09dc1378141026e13d4039408b811602340b6832081331cb4427880f003e0ef4597878719fa1ff402acb91003e2e4a029c0cb07f24a3c04c8a771526032c53d809b00fe00cc4248a7f00aa0fe400f8a8f00a647f2065c0cb1525026e549805901cd02663e48a9280f30ddc2ca848f188e0c7203bc3bd014213344074075827601ca02bc2970425015631b864107f1014e4b68e0500ea01dc02a807900a6015c79e809901361d743cb40e794f6032e3e380ca81c730d437e40cb8fea2a6a052c47f0b1d028e4248100812b119c0f7408fa4563f52020c3ff028a0e5201dc047258208f2017c00d1799006e03990fd194d003e09f839c801b003c006803b001a003c0178bcf00822f240c78bb10e2e006c2098b4b011e1f2c58c833d0606171c8268de1236a02d423381d505f9023e006800f005e006c2e38afd06d2023c25180952566483204ad0fd00e612248cd408f801a00ec007c08f001e12d400686d90036) (ReplayFast.packedGroup 6 0x2820a6c0072225007e003801e804f001c01340a3800e028a029c00700a5030600380c08297001c6fa4143800e3f420a0c00723f504f600391b08273001c7ca4137800e0df209ac00715b504ae0038ba0824b001c5064123800e2d1a08fc00710bd04760038bbe822f001c58a4115800e2f12089c00716b9044600385d4821f001c5c1410d800e2dc2085c00715f1041e0038aba8207001c5db4101800e2eb2071c0070dcd0346002876f106a1cb46b280d101c631f2068c83520ee0404068876f02e6489a080c72d106a1dbc40780e3188d0016003800503f901d637f80750df903fe07e87eb005d03f60038bca81f70f0c1b840f9800202a207bcfc7027103c602f833d086e03c41d280ce811b391404640f583ba3e6a03cc59500f2123c35d9290810720d404140e781aa4792070c38708f1037640a838d04de3912068c76f106a1cb46b29123078e30d477440ad8e6602b40fd9291091e3e6a023c7191a8901160228047110502961e1850680df01bc2df80d30b2e067c249408d814a034203bc0a500ed01d613a826f011a004c27884fb00e9021e1fe808681b7324403b404981da012206cc3ed007903462c785910912132c03940cd80f2162c36140cb8b22163c069848f06a10286050911721d1020e898800101060f0c6b282012292040457a8367120d02fe0db80f7025502e623b85f6803b158c00e8942808302ec0618040801f0be489a80b9077a419c30a800f25a902e605c9135243d02e689a82f9179902b63138e450c2a09b408f40ab847e344a054c0071725028e0518bbf000235f2051c83910223a740b380a108020e3a050c001036a2e4a04fc17107aa0c6204bc03b1192088a042c0b50621020663e91b680ff00a44c8872880fb0354722880906ce0c7a03bc0850b21018e4028dd517c9016640a82a51c89015605886c280a33184407862718f900b62e18596800b00040029210804f2e845c18ea90c6e00045c9401f95b60e8458a400d9072100403b40078f8e0014826801f0f8e1f24002802d1e06047400687cb00fe402478287f5004e2e345bb8aed1722001c89a8054800f007c00287c7001a1fd45c88f05004e2bb43e48b77171a00b4804807f1e0604743e580551096001c0508ec500a202ac3838505171501563ae89f516760de419e90e7013e270425484ab1b4e01f2028cf2b0db2040a003c84b023a1f1c00683e107ea01dc003402d805a032c4f5807e805b1f1c00680a9000a396c066802d000a04743e3800d0f921f2c0288b3b16ee0de402c884900aa018c576829b159e39f45578a59072e028c03f40638f8e003400280591092039a02cc7c7015212d2028c7c70fea0032020c041001100b600287c7001a014403187c9000a04743e3800d0f9600b4040821900b22d3c59a8b5115520fbc32580bf1b2a065a040c0050f8e08e400640598f92047400280630f8e00341c1818d037900b6031800501521f1c0068081005a03ec72d87c7001a00140de811d0f8e00341f787c9000a19c43e580970606339452c819d1bee0e5c00f864b01462e441dd805916a1025e00287c7001a1fd457687f7017100b60408063000a02a408e87c7001a04440168b3b154e2cdc572864b1afe1fe42d985ed03a22d0c1cb8f9e805b04440318005023a1f1c00687c90f960fbc01687eb033900b6088808100c61f2400280a9023a1f1c00687cb003e212407a843b04e60e5c04b802d048d025e00683ef09ba29640de40818f9200143e383830019018e3e480050f8e00341c187c7001a00140548e5b0f8e003400280ad0102033404b80d10f8e00343ae80050ce2018c82688010fea01664fa80591715018e3e380050db2018a066c0050f8e01440064081800a04743e3800d0f92020406640cf806e0022066c0d100a21d7406783ef0199033e59c8b3b158e2cd43258198819b0e0c11c875d04320d0c43c89650482439a040c7c7000a0202054c7c7000a020400287c7209a03342de8fed10920b0c30f880d10220b6405440cd8b7a032c7f688490c3e10ec087880c819700140cd40bf81d20d1c195405380a604d201ac03500a60cba05ec05305cd02ce01a805309e502be0298502813b00d40298288811f00d40298bf4807f014c01a803e811300d407e407d80a636e2035c0530439019e029886880cb014c45f405f806a014c41e405980a60f3a027c0530c11008e01a8053004501360298035201d012602987de808f00d44334041806a218a01ec03500a62f5201dc03500a6226201bc053006a2252019c03500a601f2014c05311210076029805e8017014c445400980a62222002c07f000a1f1c00680370012002c01982168017007400280290f92044c20b800b0b7a46d402c87c70a4a1d54151803b0f061bd4166928924b500ee002802900b200743e4800b236a14943aa829d05461f1c01b8009077e16f4089800d055e291405e8fa1073a392a004c7c9001616f48da84a306d200242928963215500261b487c9001616f425180290226105c1df80590f8e00246c6823b04fa021427b81f3226642c415683dc806f007400280290f92044c20b800b0b7a46d41df80590f8e00dc251803b1b1a08ec04284f700e607dc1568f5280771f1c3e5852500e60a8c150831706ca065201bc01d000a00a43e48113082e002c8da83bf00b21f1c00687f7000e)))) (q (q (ReplayFast.packedGroup 6 0x1bc03b85bf0c3e053c052c209032e018c892406f80ee00bc0a9814f0b7e187c03c85bf0c3e01bc0cf820925aa2f9489187f50133020404c90b3019101e62c780cb091e1adc892407780ee00640228123022e00bc0528079021d029608581070b76187c3bf88f7195a1fcc08e8fed016a01b40d4830a811b448c030902d102901b67d0806d02de0f1487f808c80db4b54258806d011901de03b807d85fe427428340778032052c017807700f31fd403e40778032042c08b81070226187c0878eb101d223dc47d88fd1b4e1fd46568935118a244c06c87f3023a01dc7cf80a1029d01de00c810b022a044c0918125008a040403c839708660c2c03b810908e60b1203cc0190216048c30f92d503be028c03c82fb016a0e640cc40a3837a04fc6e98683030900b60c2802d0d05028630f9123014630d449b8a21015101f630f80b702d63e840c24077886210cc0d080c480ab15e428a87790e0100b60548f430309005613580df0116005200dc1810385006600d8077003600b402a807d0c3e205496a8f9f0e761ce406b831d06320d4c1038019220501f60e387cf023d01568b3872d039600ba016c11d037e006c016805500ef0f0c0504055a1ca0672016c0a5032606e48b3819c803700b42298195005a187c02a85bb00ee01f41e983d5003501f696a80d7063a0c640f9813680ab06540e3802d106e00bc30f805500f2035c96a83c3188e1fd4040819a80f320dc017861f0fea3fb42ca86891ba6056a016c079022a06540e381170246047c056802d1c8a18a4404807d026a0b7c6a881dd0526040c0c187571d4100b606a812b022a3f3c08780b1188e00b408980f90b2a119c08189d31f86380a058d2c901aa3f3c0138117022603547e7810f01ce040c6ec8134815b01e40ca81c7023e03e409581170246041c05685ed08ba36ea056c079032a071c08f81cf0786334404d92d50e761ce407b81c901ae04dc0ba882703e604ec10985950f9a11fc0884079a2ce00bc0ca872d036633440a7405586ee015401781531f3e1ccc03c80ad0786311c05880cd01b501561bb844300f203ec06b8c8f252220542478054805b122401640a185f61f3c05040ed831a048a06cc64d01d903160d3805e814702647d080a9030a145c34140998b221654344851702b5019e1f580d880c31d3c0398e450b2205bc40a405182c6056a00fc13f003e3bac0a34045801e03e4022400f829a003c3f780fd01320692022c14d001e067404c8004803f023c37e400f800a01840a6806718fa20540a68061001e01440d9802e801f019c0a6801f018a0184007833b008a028c017404598fa011407c88390376061a051c7f5029a007c033817f00e60bc440b80a3018a0184007804b0676054c0a08173008306bc02040a3829a019c63e801f018a01840078161014601cc01781d11029019e099814d00ce031400f800f00c220e4022813d028105ce0ec92cc80cf019c099c17701fe05340308e7f020b1fd40174067829a0184787811d10260ef40d6404590a20754099841f0ada31f2020c26f208a021c0bd8334801f075c017800502260454030814d0206076c428812b0fee0bec007810d027a042c0928061018a041408b801f0462053421185ed0fe60474022896b1b5618ec0bf817700e609bc0b980410202077471240458eba15840f382791f7a38544998da1207e30646cc80c300ce3f6c23680450989079e3ae899b134238546d0896f183236ac323809c801f0534007815280cf000c03341db83ae00bc002814d03b60ef40a741db80c2203c00241d7800a01840a68e7f039f03fc07c409d9b321b2c3648221013905ce17883b904de073a0b2d245002605cc0ad412782c6049c0b241c5838a04520eac851255a204c1788e4283a31fd40bf41cb902a06ce3fa817880c3018406240ed89421682062c1170366042a029c0ef01da014a030c0c501f2069419d814d018a03e4002883917ca01840ddc1bb089e100407fc7fd05f50316017814d01fe1fcc3fb87f5023a0bec5f28061037605fc09f84b102ea031404780a8838b1d74081416582ca058c0e1c17102b50706040815a837f1fe40bc41bd827e02a20dcc11f102106de0b3815a82d3051c0c2415d82ba013a0b2c16502d201ca0dac16719a106ce1a081068363118c7db41ad8ff60bea0d5c8df11d106a61cc82fa834b1fe408e4007800e379a000c001005d068e1cb83a9102a03f20cac11d032606520cec153005d066e0ad902f01510666085814d0615065e2e18ca6832b1fcc01740cf835606940674193800204720c8c4a908de36420c7c6bd0d861b6c50f418d822e0d0c09a418b8f2614343cb41898b92012c26d8fff0ada159c048912302d901d66ae807480a320e4028412780da049a0c3c5d70c5900562eb8014802f175c00b40a98bd202a20c2c5e50151051e0a380a8830313e4054417f8c3602a20bdc5df015104fe09f80a8828b051405441798c2a02a20bbc619015105ce32c80a882e31954054416b8ca602a20b4c6110151059e30780a882cb1834054416389fa02a2047c4ff0151020627b80a8807f00fc7b3404981de012200dc5bb003501e61bb8078808301c4040402180420102045c2eb01150096012808e82c31b6c1f3400180021fe4054415b8bc602a20a9c7f30239053e3fb82fa81431fdc0174007800e) (q (ReplayFast.packedGroup 6 0x3bc029803703c22204018401d821e0064095800f01f2001c08685ef022e048c0138d87020e007c07f8367001e03e400383c3003a026c96891e5062e1c1c021809f030e07cc11580c6803f064c007401d86ce040400780f9000e043409585ef0786479418b80b503ba246200dc12b001e03e4003810d0bde043c0138d930205006600780f9034a20dc0ac4017801e001c04140138f9e003e082819d001e00bc00b8013029d005e017814f001e0674396801b033a003c3968017003a00648e18ca28033448c1c8826f0032205200ec72d002e448c960801c80271cb400b8013003705dc00d4013825a448c1c78393081609bc009807302c605fc0de401d803a061400cc17f00e5003e01787f502820674007811f003100760bb81c0803304a40bf817722463a7200ad087001217ec7d5400f805e003c84e804c801f00bc026802f001e00640ce400f805e0134007801f0339003e017804d033a00540928123022a040408781c50092042c01589c11386271c4a38da71b42381443e81030d9232dc1d590630936083c0328117001e042c0808123000e0cec1a58139020e04d402581890122119c1ed86af0e0e1c0a007c125021e368408183ab0246042c6d3906300ca045c08a8cb7041e1b2424d8947060a33b44768007021a12ec33880331e9a00f400e82d105be04d4007835b0096062404a8252801f003c087403387e20b5c0af87930e360072015c10b000e04340808115024604940ce8015020600ac19d834b028604e408381350b92012c05f80330a56193483184ab0242004c4c38339118a376a019c015033a1fd419d81430b92012c05f80470272059c25d8671000e00cc4c086c9196e126c107818907b606dc0de817117ca498a019c3f30fea25d46568032808f059c15380470dd100ce182833d067600cc01b803d1196250402d83a70186158c18781dd03ca088c65b8da113361e5c168842904a6206c11480478c6a0144009402b820600ac32684ab1bd100ae0928103097619c4400804711ee24444c08999196e0eac032804f07e20b5c015815f074a0072027c3f30fea12ec3388037009e206c1f0914500aa25f44798f4d017a35ec3c9805f012d015601b894102ce12ec3388305007a016c0a8856317ca01cc3cb856d010214a416f8467012e0734359404f806e2064027805500b201744a58c250079013e7a68c7302a9011e1f987f512ea31b465683051e9a00f416b801d133636841d58047009e3064035401d8316007201ec03d006e002c05e8d44809306743fa83c302ce06d496a873b027e0124199890502e2004a02fc42500d101564a08054802b00bc026819d005e0064031802f033a1fd43fb82fb00c2059c00a805f02d60614028808f078a09bc0a28013028e0e34166921c80c31cec0304063800e0434089810f0202030408a802f024a19c440081030eba1fd466f8c5313021c6c38c8c6d0b0205742c240618fea017e721816b002a0614040813f00e5016605e8088803b00743cb4055817a158c02f8798809b1fdc155404982ce06dc040808f224601cc0b4813f096100663fa8733024e059c00c81650102448a00fc7f502d6059c00a8185010204fc89192d48033059c40a401582d606da007c64f020d001e00f800f0032001c0c98733091a0122003c00f009a007c00c80150246001c39987cd0206044c08a80f90256042c08780271a2637f44a989570bda32b449a81a31c06119c36181dd0f9e01140428594809b064c00f40499a06063c40e86fe801f007c07c800f01fd00b61f28ff4801f007c3e6800e8007000c60e8148801f007c00c802d01f21f3c007402d802a009c00f810f02560404091802d0032042c07c81030326013402a89530b3612a4324859d12d223dc1048125097615f405781491eb601241f08067020e079449385c300c6038415e80dc809b005400f802d021e064c0808103004e013402ac7cf022d013600c810b223204544ba83050246005409580f9024a01344e68de912b633b43b0875f11fe25ac6988057007a17c42fa800a809b00640859119022a25d418282090256048c09280f9093612ac02681070b86018c79d80a51b7e04d472286290c4e20240ee804b04de015402c84e109b609342c69032809b361c6c080e90be217d44ad800911fe013202bc67b0cf205f42af80ce805b007c88c8019021603e400a81250246044c080812b021e045401381030ac2274c2528dfd0156254c6f485f112ea1d843af8305019d007e017814f005e00540a987f502f2082408f872d102a448c00dc0810152005e00f8145059d005603787cf00fa01bc3e8806f002e00640a0861f0b76163c23f84891fda110489188150036029406980c9011a018402b801505420a742b3817102b61a840d8811b0232138411380e28037163c244806d1f42023200bc019005e01bc0a7802f0c3e005c03887f50059005e0878115005e044c30f8101002e16fc1aa858f01a6119c18081030eba355438381950fea205424180992245005e01787f50c3e028400d88151c92005a038c5bf00f100b6097861f01423e7c40a802d027e323a02bc81500ae05b200dc2090c3e028405192d4802f005c03885250b2a3e8487f80ea802f01cc14b839302da022c7d09103002e006a037c06f0c3e282c87280f90326303407f40778ffa0aaa037c19d005e) (ReplayFast.packedGroup 4 0x42c00e86ab10021f342f78671024a043c0138d7500ae157c74282b700fe1e4a005c003001e005c0858123003e1ccc0d183a506fe1bbc07c8007021a045c02280110bde007408a8671024a1aac4008c6d183216042c18467060e040c00d811308e211a4005802900fe008446e821f03a6099403d80351ab625fc04e401b80061ccc35e8017001e03e400386db031e00e40d78519081e41bc0c34011801e03e40088c00801303440d24003801e000c06881928007003c00380f9002e042c0918101002204ac08a87cf020604342f78125022e0114001801d004625a40ab817d006e006c004803d18ee02e200dc30518d2006a011c10d003a000c092897518da1fe401f80b3060a30642c08399017a009401188d9043e09940e9401d81860e9c7b34011801e03e4008801e803707b41d28092802301dc41b80108033119c07a4017801e1f3400787cf001e03e400c801b01fe04ac00780f9000e04342f78117021e048c0138d87020e0f0c00b80e5022a03b409a82df003e1ccc04d80f30086077408180750432327411b83e11951006e00c812b001e03e4003810d022e048c0138101003600740768135003e034408a8103043217bc092800300561c6c02b896b1c2a23442c086ad208500ae0818003021e17bc0c8821905be361c802875f1cee))) (q (ReplayFast.packedGroup 3 0x4340918125002e042c08b8045002217bc00f800b05f60e641f18f670006286c47b891112d235347a8802d086205f401d803705ba229c00a8637014d002e00f800f002e042c07c8007021a045c0918045002217bc00e8115024a0dfc0058f670176000c47b891112a625a44cc815702fa006c02e82dd01e210c41f580671172247409887cd00ba03e42f7817d0dde19c408b8125021e009c6ba859b020621fc25481e309d2024c0d585d88007001c08681230006005c0858c6d195a160400c80928017007c0088017008a045c08a800b11ee25a44cc8123002e042c1d2801b8246003c07c8007021a17bc00186ef002e) (q (ReplayFast.packedGroup 1 0x3407f40078fea053c003800302fe05dc5f2807304de0102003c003077a205496a81bd02c61be404390568007003c07c80090026045400780f9000e) (ReplayFast.packedGroup 0 0x50006047400081530007000c003802f01f2)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h64 h115 h122 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,(R Z3927 u115 115),Z886,Z886⟩,Z1564,Z2343⟩,⟨⟨(R u71 Z302 71),Z3351,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4000,Z1057,Z1057⟩,Z1722,Z2463⟩,⟨⟨Z525,Z3589,Z525,Z525⟩,⟨Z1215,Z4064,Z1215,Z1215⟩,(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3786,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u61 Z1437 61),Z4128,(R u61 Z1437 61),(R u61 Z1437 61)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 Z3244 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3946,Z916,Z916⟩,Z1586,Z2368⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3403,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4016,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,Z2483⟩,⟨⟨Z570,Z3627,Z570,Z570⟩,⟨Z1322,Z4080,Z1322,Z1322⟩,(R u70 Z1947 70),Z2770⟩,⟨⟨Z745,Z3831,Z745,Z745⟩,⟨Z1487,(R Z4144 u60 60),Z1487,Z1487⟩,(R (R Z2195 u44 44) u59 59),Z2889⟩⟩,⟨⟨⟨Z141,Z3298,Z141,Z141⟩,⟨Z984,(R Z3967 u115 115),Z984,Z984⟩,Z1619,Z2388⟩,⟨⟨Z437,Z3472,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4032,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨Z1378,(R Z4096 u115 115),Z1378,Z1378⟩,(R u71 Z1991 71),Z2792⟩,⟨⟨Z784,Z3883,Z784,Z784⟩,⟨Z1513,Z4160,Z1513,Z1513⟩,Z2263,Z2909⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3316,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z3984,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2419⟩,⟨⟨Z473,Z3545,Z473,Z473⟩,⟨Z1184,Z4048,Z1184,Z1184⟩,Z1850,Z2692⟩,⟨⟨(R u70 Z661 70),Z3749,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1412,Z4112,Z1412,Z1412⟩,Z2028,Z2813⟩,⟨⟨Z849,Z3911,Z849,Z849⟩,Z1534,Z2317,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z3931,Z895,Z895⟩,Z1571,Z2353⟩,⟨⟨(R u71 Z310 71),Z3372,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),(R Z4004 u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,Z2467⟩,⟨⟨Z538,Z3603,Z538,Z538⟩,⟨(R (R Z1291 u25 25) u58 58),Z4068,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1918 6),Z2754⟩,⟨⟨(R u71 Z714 71),Z3792,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1462,Z4132,Z1462,Z1462⟩,Z2154,Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 Z3254 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z3951,Z929,Z929⟩,Z1592,Z2374⟩,⟨⟨(R u1 Z379 1),Z3427,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4020,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,Z2487⟩,⟨⟨Z577,Z3635,Z577,Z577⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4084 u115 115),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1952,Z2778⟩,⟨⟨Z752,Z3867,Z752,Z752⟩,⟨Z1494,Z4148,Z1494,Z1494⟩,(R Z2218 u105 105),Z2896⟩⟩,⟨⟨⟨Z164,Z3302,Z164,Z164⟩,⟨Z993,Z3972,Z993,Z993⟩,Z1625,Z2393⟩,⟨⟨Z451,Z3501,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4036,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1836,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3710,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1386,Z4100,Z1386,Z1386⟩,(R u71 Z1999 71),Z2797⟩,⟨⟨Z790,Z3897,Z790,Z790⟩,⟨Z1518,Z4164,Z1518,Z1518⟩,Z2267,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3320,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z3988,Z1034,Z1034⟩,Z1695,Z2424⟩,⟨⟨Z484,Z3563,Z484,Z484⟩,⟨Z1193,Z4052,Z1193,Z1193⟩,(R Z1875 u5 5),(R Z2696 u115 115)⟩,⟨⟨(R u70 Z670 70),Z3759,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1416,Z4116,Z1416,Z1416⟩,Z2043,Z2819⟩,⟨⟨Z858,Z3915,Z858,Z858⟩,Z1538,(R (R Z2327 u105 105) u125 125),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3207 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z3935,Z900,Z900⟩,Z1576,Z2359⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3378,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4008,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1741,Z2471⟩,⟨⟨(R Z553 u44 44),Z3615,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1295 u58 58),Z4072,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1924 6),Z2758⟩,⟨⟨(R u71 Z723 71),Z3816,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1478 u125 125),Z4136,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2166 u105 105) u122 122),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3261 u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3955,Z951,Z951⟩,(R Z1609 u64 64),Z2380⟩,⟨⟨(R u65 Z405 65),Z3436,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4024,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3653,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u123 Z1355 123),Z4088,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1968 7),Z2783⟩,⟨⟨Z761,Z3875,Z761,Z761⟩,⟨Z1500,Z4152,Z1500,Z1500⟩,Z2253,Z2901⟩⟩,⟨⟨⟨Z190,Z3306,Z190,Z190⟩,⟨Z997,Z3976,Z997,Z997⟩,Z1637,Z2406⟩,⟨⟨Z459,Z3510,Z459,Z459⟩,⟨Z1163,Z4040,Z1163,Z1163⟩,Z1840,Z2684⟩,⟨⟨Z633,Z3716,Z633,Z633⟩,⟨Z1402,Z4104,Z1402,Z1402⟩,(R u71 Z2004 71),Z2803⟩,⟨⟨(R u1 Z804 1),Z3903,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1523,Z2271,(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z3992,Z1041,Z1041⟩,Z1704,Z2435⟩,⟨⟨Z495,Z3569,Z495,Z495⟩,⟨Z1200,Z4056,Z1200,Z1200⟩,Z1881,(R u61 Z2702 61)⟩,⟨⟨(R u70 Z677 70),Z3763,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1420,(R Z4120 u60 60),Z1420,Z1420⟩,Z2051,Z2835⟩,⟨⟨Z872,Z3919,Z872,Z872⟩,Z1543,Z2331,(R u61 (R u57 Z3112 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u61 Z3227 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z3940,Z907,Z907⟩,Z1582,Z2363⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4012,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1745,Z2476⟩,⟨⟨Z564,Z3619,Z564,Z564⟩,⟨(R (R Z1318 u89 89) u122 122),Z4076,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2765⟩,⟨⟨(R u71 Z730 71),Z3827,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1482,Z4140,Z1482,Z1482⟩,Z2170,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3294,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u52 52),Z3960,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1614,Z2384⟩,⟨⟨Z425,Z3443,Z425,Z425⟩,⟨Z1132,Z4028,Z1132,Z1132⟩,(R Z1798 u115 115),Z2583⟩,⟨⟨Z610,Z3660,Z610,Z610⟩,⟨(R Z1369 u89 89),Z4092,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1976 7),Z2787⟩,⟨⟨Z775,Z3879,Z775,Z775⟩,⟨Z1509,(R Z4156 u115 115),Z1509,Z1509⟩,Z2259,Z2905⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3310,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,Z3980,Z1001,Z1001⟩,(R u1 Z1644 1),Z2412⟩,⟨⟨Z468,Z3517,Z468,Z468⟩,⟨Z1174,Z4044,Z1174,Z1174⟩,Z1846,Z2688⟩,⟨⟨(R u6 Z648 6),Z3722,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1408,Z4108,Z1408,Z1408⟩,Z2019,Z2807⟩,⟨⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,(R Z2298 u41 41),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3335,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z3996,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1715,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z510,Z3575,Z510,Z510⟩,⟨Z1210,(R Z4060 u60 60),Z1210,Z1210⟩,Z1889,Z2736⟩,⟨⟨(R u7 Z691 7),Z3780,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1424,Z4124,Z1424,Z1424⟩,Z2061,Z2846⟩,⟨⟨Z878,Z3923,Z878,Z878⟩,Z1558,Z2335,(R u61 (R u57 Z3122 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3184 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,(R Z3928 u115 115),Z889,Z889⟩,Z1565,Z2345⟩,⟨⟨(R u71 Z303 71),Z3352,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4001,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1724,Z2464⟩,⟨⟨Z526,Z3594,Z526,Z526⟩,⟨Z1269,Z4065,Z1269,Z1269⟩,(R Z1901 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3787,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1449 u25 25),(R Z4129 u60 60),(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3245,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3947,Z919,Z919⟩,Z1587,Z2369⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3405,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4017,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,Z2484⟩,⟨⟨Z574,Z3629,Z574,Z574⟩,⟨Z1330,Z4081,Z1330,Z1330⟩,(R u70 Z1949 70),Z2771⟩,⟨⟨Z746,Z3854,Z746,Z746⟩,⟨Z1488,Z4145,Z1488,Z1488⟩,(R (R Z2196 u41 41) u59 59),Z2890⟩⟩,⟨⟨⟨Z161,Z3299,Z161,Z161⟩,⟨Z986,(R Z3968 u115 115),Z986,Z986⟩,Z1620,Z2389⟩,⟨⟨Z440,Z3479,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4033,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,⟨Z1380,Z4097,Z1380,Z1380⟩,(R u71 Z1993 71),Z2793⟩,⟨⟨Z786,Z3884,Z786,Z786⟩,⟨Z1514,Z4161,Z1514,Z1514⟩,Z2264,Z2910⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3317,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z3985,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2420⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,⟨Z1186,Z4049,Z1186,Z1186⟩,Z1851,Z2693⟩,⟨⟨(R u70 Z664 70),Z3750,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1413,Z4113,Z1413,Z1413⟩,Z2033,Z2814⟩,⟨⟨Z850,Z3912,Z850,Z850⟩,Z1535,(R (R Z2323 u105 105) u125 125),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3204,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3932,Z896,Z896⟩,Z1572,Z2356⟩,⟨⟨(R u71 Z311 71),Z3373,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4005,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2468⟩,⟨⟨(R Z550 u44 44),Z3610,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4069,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1920 6),Z2755⟩,⟨⟨(R u71 Z717 71),Z3803,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1468,Z4133,Z1468,Z1468⟩,Z2158,Z2863⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 Z3255 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z948 u115 115),Z3952,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1595,Z2376⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3432,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1118 7),Z4021,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,Z2541⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,⟨(R Z1347 u59 59),Z4085,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1958,Z2780⟩,⟨⟨Z755,Z3868,Z755,Z755⟩,⟨Z1496,Z4149,Z1496,Z1496⟩,Z2250,Z2897⟩⟩,⟨⟨⟨Z187,Z3303,Z187,Z187⟩,⟨Z994,(R Z3973 u60 60),Z994,Z994⟩,Z1634,Z2394⟩,⟨⟨Z453,Z3505,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4037,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1837,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3712,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1387,Z4101,Z1387,Z1387⟩,(R u71 Z2000 71),Z2800⟩,⟨⟨Z792,Z3900,Z792,Z792⟩,⟨Z1519,(R Z4165 u60 60),Z1519,Z1519⟩,Z2268,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3321,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z3989,Z1035,Z1035⟩,Z1696,Z2430⟩,⟨⟨Z487,Z3564,Z487,Z487⟩,⟨Z1194,Z4053,Z1194,Z1194⟩,(R Z1876 u5 5),(R Z2697 u115 115)⟩,⟨⟨(R u70 Z673 70),Z3760,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1417,(R Z4117 u115 115),Z1417,Z1417⟩,Z2045,Z2823⟩,⟨⟨Z860,Z3916,Z860,Z860⟩,Z1539,(R (R Z2328 u105 105) u125 125),(R u61 (R u57 Z3106 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3208 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z3936,Z902,Z902⟩,Z1578,Z2360⟩,⟨⟨Z315,Z3380,Z315,Z315⟩,⟨(R u70 Z1089 70),(R Z4009 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1742,Z2472⟩,⟨⟨Z561,Z3616,Z561,Z561⟩,⟨Z1307,Z4073,Z1307,Z1307⟩,(R u6 Z1925 6),Z2759⟩,⟨⟨(R u71 Z726 71),Z3817,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4137 u60 60),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2167 u105 105) u122 122),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3291,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z3956,Z957,Z957⟩,(R Z1610 u64 64),Z2381⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3437,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),Z4025,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1795 u115 115),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3654,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1365,Z4089,Z1365,Z1365⟩,(R u7 Z1971 7),Z2784⟩,⟨⟨Z769,Z3876,Z769,Z769⟩,⟨Z1505,(R Z4153 u115 115),Z1505,Z1505⟩,Z2255,Z2902⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3307,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3977,Z998,Z998⟩,Z1638,Z2409⟩,⟨⟨Z460,Z3512,Z460,Z460⟩,⟨Z1168,Z4041,Z1168,Z1168⟩,Z1841,Z2685⟩,⟨⟨(R u6 Z635 6),Z3718,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1403,Z4105,Z1403,Z1403⟩,Z2005,Z2804⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3904,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1525,Z2272,(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3328,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z3993,Z1043,Z1043⟩,Z1705,Z2437⟩,⟨⟨Z496,Z3570,Z496,Z496⟩,⟨Z1202,(R Z4057 u115 115),Z1202,Z1202⟩,Z1883,(R Z2723 u49 49)⟩,⟨⟨(R u70 Z679 70),Z3775,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,Z4121,Z1421,Z1421⟩,Z2054,Z2836⟩,⟨⟨Z873,Z3920,Z873,Z873⟩,Z1544,Z2332,(R u61 (R u57 Z3116 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3236 u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z3941,Z909,Z909⟩,Z1583,Z2365⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3386,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4013,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,Z2479⟩,⟨⟨Z565,Z3620,Z565,Z565⟩,⟨(R (R Z1319 u89 89) u122 122),Z4077,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2766⟩,⟨⟨(R u71 Z732 71),Z3828,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1483,(R Z4141 u115 115),Z1483,Z1483⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3295,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u52 52),Z3962,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1616,Z2385⟩,⟨⟨Z431,Z3446,Z431,Z431⟩,⟨(R u71 Z1139 71),(R Z4029 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,Z2586⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,⟨Z1375,Z4093,Z1375,Z1375⟩,(R u7 Z1977 7),Z2788⟩,⟨⟨Z777,Z3880,Z777,Z777⟩,⟨Z1510,(R Z4157 u115 115),Z1510,Z1510⟩,Z2260,Z2906⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3313,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z3981,Z1002,Z1002⟩,(R u1 Z1647 1),Z2413⟩,⟨⟨Z469,Z3519,Z469,Z469⟩,⟨Z1176,(R Z4045 u60 60),Z1176,Z1176⟩,Z1847,Z2689⟩,⟨⟨(R u6 Z650 6),Z3724,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1409,Z4109,Z1409,Z1409⟩,Z2022,Z2808⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3908,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1530,Z2304,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3337,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z3997,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1716,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z513,Z3577,Z513,Z513⟩,⟨Z1212,Z4061,Z1212,Z1212⟩,Z1890,Z2742⟩,⟨⟨(R u7 Z694 7),Z3782,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1425,Z4125,Z1425,Z1425⟩,Z2063,Z2847⟩,⟨⟨Z880,Z3924,Z880,Z880⟩,Z1561,Z2340,(R u61 (R u57 Z3123 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3198,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z3929,Z892,Z892⟩,Z1569,Z2346⟩,⟨⟨(R u71 Z308 71),Z3353,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4002,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2465⟩,⟨⟨Z527,Z3598,Z527,Z527⟩,⟨Z1283,Z4066,Z1283,Z1283⟩,Z1905,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3789,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1456,Z4130,Z1456,Z1456⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3246,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z3948,Z925,Z925⟩,Z1589,Z2371⟩,⟨⟨Z368,Z3410,Z368,Z368⟩,⟨Z1105,Z4018,Z1105,Z1105⟩,Z1754,Z2485⟩,⟨⟨Z575,Z3632,Z575,Z575⟩,⟨(R (R Z1344 u25 25) u59 59),Z4082,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1950 70),Z2776⟩,⟨⟨Z749,Z3861,Z749,Z749⟩,⟨Z1492,Z4146,Z1492,Z1492⟩,(R u123 Z2202 123),Z2891⟩⟩,⟨⟨⟨Z162,Z3300,Z162,Z162⟩,⟨Z988,Z3970,Z988,Z988⟩,Z1621,Z2390⟩,⟨⟨Z448,Z3486,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4034,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1825 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨Z622,Z3707,Z622,Z622⟩,⟨Z1381,Z4098,Z1381,Z1381⟩,(R u71 Z1994 71),Z2794⟩,⟨⟨Z787,Z3885,Z787,Z787⟩,⟨Z1516,(R Z4162 u60 60),Z1516,Z1516⟩,Z2265,Z2911⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3318,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1028 u5 5),Z3986,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2421⟩,⟨⟨Z478,Z3547,Z478,Z478⟩,⟨Z1190,Z4050,Z1190,Z1190⟩,Z1852,(R Z2694 u115 115)⟩,⟨⟨(R u70 Z667 70),Z3756,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1414,Z4114,Z1414,Z1414⟩,Z2034,Z2815⟩,⟨⟨Z854,Z3913,Z854,Z854⟩,Z1536,(R (R Z2325 u105 105) u125 125),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3205 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z3933 u60 60),Z897,Z897⟩,Z1573,Z2357⟩,⟨⟨(R u71 Z312 71),Z3375,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4006,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,Z2469⟩,⟨⟨(R Z551 u44 44),Z3613,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4070,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1921 6),Z2756⟩,⟨⟨(R u71 Z720 71),Z3805,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4134 u115 115),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2161,Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 Z3256 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z949 u115 115),Z3953,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1601,Z2377⟩,⟨⟨(R u65 Z396 65),Z3433,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4022,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,Z2560⟩,⟨⟨Z579,Z3645,Z579,Z579⟩,⟨Z1353,Z4086,Z1353,Z1353⟩,(R u7 Z1965 7),Z2781⟩,⟨⟨Z758,Z3871,Z758,Z758⟩,⟨Z1497,(R Z4150 u60 60),Z1497,Z1497⟩,Z2251,Z2898⟩⟩,⟨⟨⟨Z188,Z3304,Z188,Z188⟩,⟨Z995,(R Z3974 u60 60),Z995,Z995⟩,Z1635,Z2399⟩,⟨⟨Z454,Z3508,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4038,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1838,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3713,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1389,Z4102,Z1389,Z1389⟩,(R u71 Z2002 71),Z2801⟩,⟨⟨(R u1 Z795 1),Z3901,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1520,(R Z4166 u60 60),Z1520,Z1520⟩,Z2269,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3323,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z3990,Z1037,Z1037⟩,Z1698,Z2433⟩,⟨⟨Z490,Z3566,Z490,Z490⟩,⟨Z1196,Z4054,Z1196,Z1196⟩,Z1879,(R Z2698 u115 115)⟩,⟨⟨(R u70 Z674 70),Z3761,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1418,Z4118,Z1418,Z1418⟩,Z2048,Z2824⟩,⟨⟨Z863,Z3917,Z863,Z863⟩,Z1540,Z2329,(R u61 (R u57 Z3110 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z3937,Z903,Z903⟩,Z1579,Z2361⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),(R Z4010 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1743,Z2473⟩,⟨⟨Z562,Z3617,Z562,Z562⟩,⟨Z1312,(R Z4074 u60 60),Z1312,Z1312⟩,(R u70 Z1935 70),Z2760⟩,⟨⟨(R u71 Z727 71),Z3823,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4138,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R Z2168 u105 105) u122 122),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3292,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z3958,Z972,Z972⟩,(R Z1612 u64 64),Z2382⟩,⟨⟨Z421,Z3439,Z421,Z421⟩,⟨(R u7 Z1129 7),(R Z4026 u115 115),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1796 u115 115),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z604 u5 5),Z3656,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u123 Z1366 123),Z4090,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1973 7),Z2785⟩,⟨⟨Z771,Z3877,Z771,Z771⟩,⟨Z1506,(R Z4154 u115 115),Z1506,Z1506⟩,Z2257,Z2903⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3308,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z3978,Z999,Z999⟩,Z1639,Z2410⟩,⟨⟨Z463,Z3514,Z463,Z463⟩,⟨Z1170,(R Z4042 u115 115),Z1170,Z1170⟩,Z1842,Z2686⟩,⟨⟨(R u6 Z644 6),Z3719,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1405,Z4106,Z1405,Z1405⟩,Z2011,Z2805⟩,⟨⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2274,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3331,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z3994,Z1045,Z1045⟩,Z1707,Z2444⟩,⟨⟨Z501,Z3572,Z501,Z501⟩,⟨Z1204,Z4058,Z1204,Z1204⟩,Z1884,Z2729⟩,⟨⟨Z682,Z3776,Z682,Z682⟩,⟨Z1422,Z4122,Z1422,Z1422⟩,Z2059,Z2840⟩,⟨⟨Z875,Z3921,Z875,Z875⟩,Z1547,Z2333,(R u61 (R u57 Z3117 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u123 Z3242 123),Z35,Z35⟩,⟨Z911,Z3942,Z911,Z911⟩,Z1584,Z2366⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4014,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,Z2481⟩,⟨⟨Z567,Z3623,Z567,Z567⟩,⟨(R (R Z1320 u89 89) u122 122),Z4078,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2767⟩,⟨⟨Z735,Z3829,Z735,Z735⟩,⟨Z1484,Z4142,Z1484,Z1484⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3296,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u52 52),Z3964,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1617,Z2386⟩,⟨⟨Z433,Z3469,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4030,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z613,Z3663,Z613,Z613⟩,⟨Z1376,Z4094,Z1376,Z1376⟩,(R u7 Z1978 7),Z2790⟩,⟨⟨Z778,Z3881,Z778,Z778⟩,⟨Z1511,Z4158,Z1511,Z1511⟩,Z2261,Z2907⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3314,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z3982,Z1003,Z1003⟩,(R (R Z1661 u41 41) u49 49),Z2414⟩,⟨⟨Z471,Z3524,Z471,Z471⟩,⟨Z1178,Z4046,Z1178,Z1178⟩,Z1848,Z2690⟩,⟨⟨(R u6 Z651 6),Z3733,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1410,(R Z4110 u60 60),Z1410,Z1410⟩,Z2023,Z2811⟩,⟨⟨Z845,Z3909,Z845,Z845⟩,Z1531,Z2306,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3339,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),Z3998,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1720,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z521,Z3578,Z521,Z521⟩,⟨Z1213,Z4062,Z1213,Z1213⟩,Z1892,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3783,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1426,(R Z4126 u115 115),Z1426,Z1426⟩,Z2117,(R Z2853 u115 115)⟩,⟨⟨Z882,Z3925,Z882,Z882⟩,Z1562,Z2341,(R u61 (R u57 Z3124 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3199,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3930,Z894,Z894⟩,Z1570,Z2348⟩,⟨⟨(R u71 Z309 71),Z3359,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),(R Z4003 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2466⟩,⟨⟨Z528,Z3602,Z528,Z528⟩,⟨Z1286,Z4067,Z1286,Z1286⟩,(R u6 Z1912 6),Z2753⟩,⟨⟨(R u7 Z706 7),Z3791,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1457,Z4131,Z1457,Z1457⟩,(R (R Z2143 u44 44) u58 58),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3247,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z926,Z3950,Z926,Z926⟩,Z1590,Z2372⟩,⟨⟨(R u1 Z370 1),Z3425,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4019,Z1110,Z1110⟩,Z1757,Z2486⟩,⟨⟨Z576,Z3633,Z576,Z576⟩,⟨(R (R Z1345 u25 25) u59 59),Z4083,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1951 70),Z2777⟩,⟨⟨Z751,Z3866,Z751,Z751⟩,⟨Z1493,(R Z4147 u115 115),Z1493,Z1493⟩,Z2214,Z2892⟩⟩,⟨⟨⟨Z163,Z3301,Z163,Z163⟩,⟨Z992,Z3971,Z992,Z992⟩,Z1622,Z2392⟩,⟨⟨Z450,Z3496,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4035,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,Z2613⟩,⟨⟨Z625,Z3708,Z625,Z625⟩,⟨Z1383,(R Z4099 u60 60),Z1383,Z1383⟩,(R u71 Z1997 71),Z2796⟩,⟨⟨Z789,Z3886,Z789,Z789⟩,⟨Z1517,Z4163,Z1517,Z1517⟩,Z2266,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3319,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z3987,Z1032,Z1032⟩,Z1693,Z2422⟩,⟨⟨Z481,Z3550,Z481,Z481⟩,⟨Z1191,Z4051,Z1191,Z1191⟩,(R Z1874 u5 5),(R Z2695 u115 115)⟩,⟨⟨(R u70 Z668 70),Z3758,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1415,Z4115,Z1415,Z1415⟩,Z2042,Z2817⟩,⟨⟨Z856,Z3914,Z856,Z856⟩,Z1537,(R Z2326 u125 125),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3206 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,(R Z3934 u60 60),Z898,Z898⟩,Z1575,Z2358⟩,⟨⟨(R u71 Z313 71),Z3376,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4007,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2470⟩,⟨⟨(R Z552 u44 44),Z3614,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4071 u115 115),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1923 6),Z2757⟩,⟨⟨(R u71 Z721 71),Z3808,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4135,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2164 u105 105) u122 122),Z2875⟩⟩,⟨⟨⟨Z88,Z3257,Z88,Z88⟩,⟨(R Z950 u115 115),Z3954,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1608,Z2378⟩,⟨⟨(R u65 Z399 65),Z3434,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z4023,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z580,Z3652,Z580,Z580⟩,⟨Z1354,(R Z4087 u60 60),Z1354,Z1354⟩,(R u7 Z1967 7),Z2782⟩,⟨⟨Z760,Z3874,Z760,Z760⟩,⟨Z1499,Z4151,Z1499,Z1499⟩,Z2252,Z2899⟩⟩,⟨⟨⟨Z189,Z3305,Z189,Z189⟩,⟨Z996,Z3975,Z996,Z996⟩,Z1636,Z2401⟩,⟨⟨Z457,Z3509,Z457,Z457⟩,⟨Z1158,Z4039,Z1158,Z1158⟩,Z1839,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z631 u69 69),Z3715,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1392,Z4103,Z1392,Z1392⟩,(R u71 Z2003 71),Z2802⟩,⟨⟨(R u1 Z798 1),Z3902,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1522,Z4167,Z1522,Z1522⟩,Z2270,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3325,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z3991,Z1039,Z1039⟩,Z1701,Z2434⟩,⟨⟨Z493,Z3568,Z493,Z493⟩,⟨Z1198,Z4055,Z1198,Z1198⟩,Z1880,Z2700⟩,⟨⟨(R u70 Z676 70),Z3762,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1419,Z4119,Z1419,Z1419⟩,Z2049,Z2834⟩,⟨⟨Z868,Z3918,Z868,Z868⟩,Z1541,Z2330,(R u61 (R u57 Z3111 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z3938,Z905,Z905⟩,Z1581,Z2362⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4011,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1744,Z2475⟩,⟨⟨Z563,Z3618,Z563,Z563⟩,⟨(R (R Z1317 u89 89) u122 122),Z4075,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2764⟩,⟨⟨(R u71 Z729 71),Z3826,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1481,Z4139,Z1481,Z1481⟩,(R Z2169 u122 122),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3293,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z973 u52 52),Z3959,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1613 u64 64),Z2383⟩,⟨⟨Z424,Z3441,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4027,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1797 u115 115),Z2579⟩,⟨⟨Z609,Z3658,Z609,Z609⟩,⟨(R u123 Z1367 123),Z4091,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u7 Z1974 7),Z2786⟩,⟨⟨Z772,Z3878,Z772,Z772⟩,⟨Z1508,(R (R Z4155 u60 60) u115 115),Z1508,Z1508⟩,Z2258,Z2904⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3309,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z3979,Z1000,Z1000⟩,Z1640,Z2411⟩,⟨⟨Z466,Z3515,Z466,Z466⟩,⟨Z1172,Z4043,Z1172,Z1172⟩,Z1843,Z2687⟩,⟨⟨(R u6 Z647 6),Z3721,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1407,(R Z4107 u115 115),Z1407,Z1407⟩,Z2016,Z2806⟩,⟨⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2276,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3333,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z3995,Z1048,Z1048⟩,Z1710,Z2450⟩,⟨⟨Z506,Z3574,Z506,Z506⟩,⟨Z1207,Z4059,Z1207,Z1207⟩,Z1886,Z2730⟩,⟨⟨Z686,Z3778,Z686,Z686⟩,⟨Z1423,Z4123,Z1423,Z1423⟩,Z2060,Z2841⟩,⟨⟨Z876,Z3922,Z876,Z876⟩,Z1552,Z2334,(R u61 (R u57 Z3118 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 Z3243 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3944,Z913,Z913⟩,Z1585,Z2367⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4015,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,Z2482⟩,⟨⟨Z569,Z3625,Z569,Z569⟩,⟨(R Z1321 u122 122),Z4079,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1946 70),Z2768⟩,⟨⟨Z739,Z3830,Z739,Z739⟩,⟨Z1485,Z4143,Z1485,Z1485⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3297,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z3966,Z981,Z981⟩,Z1618,Z2387⟩,⟨⟨Z434,Z3470,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4031,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,⟨Z1377,Z4095,Z1377,Z1377⟩,(R u71 Z1988 71),Z2791⟩,⟨⟨Z781,Z3882,Z781,Z781⟩,⟨Z1512,(R Z4159 u60 60),Z1512,Z1512⟩,Z2262,Z2908⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3315,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z3983,Z1004,Z1004⟩,(R u65 Z1670 65),Z2415⟩,⟨⟨Z472,Z3540,Z472,Z472⟩,⟨Z1181,Z4047,Z1181,Z1181⟩,Z1849,Z2691⟩,⟨⟨(R u6 Z653 6),Z3735,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1411,Z4111,Z1411,Z1411⟩,Z2025,Z2812⟩,⟨⟨Z847,Z3910,Z847,Z847⟩,Z1533,Z2311,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3341,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z3999,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1721,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z524,Z3579,Z524,Z524⟩,⟨Z1214,Z4063,Z1214,Z1214⟩,Z1895,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3784,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1428,Z4127,Z1428,Z1428⟩,Z2135,(R Z2854 u115 115)⟩,⟨⟨Z884,Z3926,Z884,Z884⟩,Z1563,Z2342,(R u61 Z3129 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
