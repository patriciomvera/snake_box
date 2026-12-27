import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144045712696787118) (lf 155653) (lf 155653)) (node (lf 3691323431) (lf 3440993) (lf 3691323431) (lf 3691323431)) (node (lf 106115557171377) (lf 136352864600136) (lf 106115557171377) (lf 106115557171377)) (lf 1794139)) (node (node (lf 647175) (lf 1720444884026638398) (lf 647175) (lf 647175)) (node (lf 15906349229) (lf 11274616837) (lf 15906349229) (lf 15906349229)) (lf 963883583378350214) (lf 69825498701855)) (node (node (lf 84023517546408279781031942) (lf 3260687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103366442524820) (lf 16643981319) (lf 103366442524820) (lf 103366442524820)) (lf 5436465223) (lf 9445746397715736690848)) (node (node (lf 2080595991) (lf 3359035) (lf 2080595991) (lf 2080595991)) (node (lf 33539064504349) (lf 123156577386536) (lf 33539064504349) (lf 33539064504349)) (lf 121510330671253) (lf 59930564976683))) (node (node (node (lf 1597587) (lf 1085498367919390896) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 3441003) (lf 97318121824421) (lf 97318121824421)) (node (lf 5570601027) (lf 131955757547606) (lf 5570601027) (lf 5570601027)) (lf 1810525)) (node (node (lf 139273) (lf 141304358969537) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 14630469637) (lf 12819226791) (lf 12819226791)) (lf 7969930299079227113608) (lf 140202833862863)) (node (node (lf 48932092846101) (lf 3375385) (lf 48932092846101) (lf 48932092846101)) (node (lf 105015642742935) (lf 1572881) (lf 105015642742935) (lf 105015642742935)) (lf 16040714443) (lf 55531981545509)) (node (node (lf 8191210140627843104918) (lf 3227973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138589) (lf 128654940913716) (lf 106115557138589) (lf 106115557138589)) (lf 12617996333166656798742) (lf 68726792478797))) (node (node (node (lf 581639) (lf 140754200232120) (lf 581639) (lf 581639)) (node (lf 58827026554915) (lf 3408249) (lf 58827026554915) (lf 58827026554915)) (node (lf 46734412161093) (lf 139653010145376) (lf 46734412161093) (lf 46734412161093)) (lf 68725718556701)) (node (node (lf 82814444134824463330082835) (lf 9482770506746634698944) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8855301943827497320592) (lf 139271) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410282221763) (lf 53332690051161)) (node (node (lf 102814874558611) (lf 3178789) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279021593) (lf 16107044881) (lf 66524279021593) (lf 66524279021593)) (lf 132505178579145) (lf 581671)) (node (node (lf 87650737709102135901454371) (lf 3211601) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705567) (lf 138550679928886) (lf 69823216705567) (lf 69823216705567)) (lf 66526963769431) (lf 130307900350637))) (node (node (node (lf 630829) (lf 208915598770236) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 3383707) (lf 3020251173) (lf 3020251173)) (lf 8412634141899923931268) (lf 139103053717661)) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538661834773) (lf 13422362631) (lf 33538661834773) (lf 33538661834773)) (lf 5436448837) (lf 123710025212065)) (node (node (lf 10805813403) (lf 3457327) (lf 10805813403) (lf 10805813403)) (node (lf 34638710399027) (lf 14630469656) (lf 34638710399027) (lf 34638710399027)) (lf 102157552558725185994768402) (lf 7584129097)) (node (node (lf 99517413499043) (lf 3490135) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551833775) (lf 14362869846) (lf 140200551833775) (lf 140200551833775)) (lf 103972048106303450790821912) (lf 69826572574767)))) (node (node (node (node (lf 548871) (lf 7584211025) (lf 548871) (lf 548871)) (node (lf 96218610196643) (lf 3391845) (lf 96218610196643) (lf 96218610196643)) (node (lf 141300197728433) (lf 119860995244116) (lf 141300197728433) (lf 141300197728433)) (lf 51133398278171)) (node (node (lf 9961593105864873607174) (lf 17249067231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243499) (lf 12214255621) (lf 4228243499) (lf 4228243499)) (lf 4899528773) (lf 69825364451407)) (node (node (lf 118209782210711) (lf 3490067) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 17046683655) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 6778806339)) (node (node (lf 6375596055) (lf 3522875) (lf 6375596055) (lf 6375596055)) (node (lf 68723570810925) (lf 136350717116456) (lf 68723570810925) (lf 68723570810925)) (lf 120960574849172) (lf 13355938164705535475754))) (node (node (node (lf 73733) (lf 811091) (lf 73733) (lf 73733)) (node (lf 97318121808009) (lf 3342701) (lf 97318121808009) (lf 97318121808009)) (node (lf 6644359235) (lf 123159932829786) (lf 6644359235) (lf 6644359235)) (lf 53332555816989)) (node (node (lf 1319057) (lf 141304224751857) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 15301640197) (lf 1450033) (lf 1450033)) (lf 972891882211803272) (lf 122610245099679)) (node (node (lf 84628054252196339615170568) (lf 3522841) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 855785096552431766) (lf 14227767313) (lf 855785096552431766) (lf 855785096552431766)) (lf 8781650092566125297862) (lf 59930162274341)) (node (node (lf 10625473221738958618640) (lf 3227975) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100905971885) (lf 139650057355316) (lf 139100905971885) (lf 139100905971885)) (lf 122609976533143) (lf 68727060930637))) (node (node (node (lf 1630343) (lf 2072795) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616866) (lf 3506553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 97926681079912863791333380) (lf 138553766936676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709890977997)) (node (node (lf 84672462880915) (lf 3195139) (lf 84672462880915) (lf 84672462880915)) (node (lf 3557187619) (lf 196615) (lf 3557187619) (lf 3557187619)) (lf 129206509461699) (lf 53332689952801)) (node (node (lf 981886983818403986) (lf 3211559) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107974313) (lf 16912449553) (lf 101717107974313) (lf 101717107974313)) (lf 8855378520966094717072) (lf 1612349146315407398)) (node (node (lf 93469629776035) (lf 3277139) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115691405495) (lf 116560715481146) (lf 106115691405495) (lf 106115691405495)) (lf 66526426882073) (lf 139104396091597))) (node (node (node (lf 1679505) (lf 17249050845) (lf 1679505) (lf 1679505)) (node (lf 4094009381) (lf 3506559) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 9298167940976811278492)) (node (node (lf 810733704834072708) (lf 3211529) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339638464533) (lf 14362001415) (lf 31339638464533) (lf 31339638464533)) (lf 7315628109) (lf 123710025113761)) (node (node (lf 10805813397) (lf 3473717) (lf 10805813397) (lf 10805813397)) (node (lf 33539064422427) (lf 16107044888) (lf 33539064422427) (lf 33539064422427)) (lf 51132995625029) (lf 6778593321)) (node (node (lf 125905692598437) (lf 3359067) (lf 125905692598437) (lf 125905692598437)) (node (lf 9371810785588751548574) (lf 15705047146) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709622509769) (lf 69826438324303)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192107185) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 783718705347707014) (lf 3408231) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 9445602264933595545776) (lf 131955623329876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 50033349713947)) (node (node (lf 1302663) (lf 17114587327) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 1572869) (lf 7449600047) (lf 7449600047)) (lf 99135164195684672269221896) (lf 105784551419033653416149022)) (node (node (lf 18143619768341) (lf 3227925) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680279) (lf 11274616849) (lf 34638307680279) (lf 34638307680279)) (lf 7449862223) (lf 811043)) (node (node (lf 12819112095) (lf 3211583) (lf 12819112095) (lf 12819112095)) (node (lf 106115557187765) (lf 102266661453876) (lf 106115557187765) (lf 106115557187765)) (lf 52232641470535) (lf 15906726091))) (node (node (node (lf 1122437) (lf 2039929) (lf 1122437) (lf 1122437)) (node (lf 828755251310133384) (lf 3359091) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13356277955) (lf 136354072559706) (lf 13356277955) (lf 13356277955)) (lf 68725718605901)) (node (node (lf 1812111379) (lf 141304224686273) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849705) (lf 16107044869) (lf 132503030849705) (lf 132503030849705)) (lf 58829174300739) (lf 140202699579551)) (node (node (lf 50031738724379) (lf 3277083) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813337) (lf 14630469649) (lf 31339772813337) (lf 31339772813337)) (lf 53331750395977) (lf 15839568036)) (node (node (lf 864779649745649808) (lf 3457353) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9298023808194401697948) (lf 116560447045686) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 999917878962077846) (lf 110016382146554406048989228))) (node (node (node (lf 900799099506311300) (lf 2089147) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431523) (lf 3375485) (lf 102815948431523) (lf 102815948431523)) (node (lf 117111747289283) (lf 138554169589866) (lf 117111747289283) (lf 117111747289283)) (lf 139103053766869)) (node (node (lf 46731190509587) (lf 3260675) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691405331) (lf 12080021511) (lf 3691405331) (lf 3691405331)) (lf 1053955576194228418) (lf 106389051217826615441096736)) (node (node (lf 4093878299) (lf 3162411) (lf 4093878299) (lf 4093878299)) (node (lf 136901614297257) (lf 11274616856) (lf 136901614297257) (lf 136901614297257)) (lf 6107603027) (lf 827433)) (node (node (lf 29140078370853) (lf 3424597) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691372719) (lf 125356808634426) (lf 106115691372719) (lf 106115691372719)) (lf 66526426865737) (lf 9298240007368015970476))) (node (node (node (lf 1417373) (lf 141304224653501) (lf 1417373) (lf 1417373)) (node (lf 97318390292645) (lf 1089543) (lf 97318390292645) (lf 97318390292645)) (lf 5839118407) (lf 53332690034775)) (node (node (lf 47830433718291) (lf 3195149) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464596172608782356) (lf 15033171975) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832771277) (lf 123709890961569)) (node (node (lf 14832345237) (lf 3408183) (lf 14832345237) (lf 14832345237)) (node (lf 32439015923739) (lf 98967321215016) (lf 32439015923739) (lf 32439015923739)) (lf 12544200349672429731908) (lf 8120770601)) (node (node (lf 8412490009117514285188) (lf 3178845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421881) (lf 17047224446) (lf 106115691421881) (lf 106115691421881)) (lf 136904298930389) (lf 140203907735787)))) (node (node (node (node (lf 1204359) (lf 141303419347121) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 3211625) (lf 2751782949) (lf 2751782949)) (node (lf 9445602263833815416992) (lf 119861129461846) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 12765561280206010400794)) (node (node (lf 1695903) (lf 141304359002353) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 14227767301) (lf 12819243183) (lf 12819243183)) (lf 119310502125705) (lf 123710025195679)) (node (node (lf 48930482233367) (lf 3211543) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437260579666835947542) (lf 12214255633) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966989007) (lf 6778806341)) (node (node (lf 14966579355) (lf 3424579) (lf 14966579355) (lf 14966579355)) (node (lf 103916399665325) (lf 117659824472116) (lf 103916399665325) (lf 103916399665325)) (lf 12617996333166656897094) (lf 68727060930667))) (node (node (node (lf 1105927) (lf 17181909208) (lf 1105927) (lf 1105927)) (node (lf 32438613270563) (lf 3506547) (lf 32438613270563) (lf 32438613270563)) (node (lf 1613893) (lf 128657893703776) (lf 1613893) (lf 1613893)) (lf 53332555767837)) (node (node (lf 3422740499) (lf 141303956119745) (lf 3422740499) (lf 3422740499)) (node (lf 132504104607917) (lf 16912449541) (lf 132504104607917) (lf 132504104607917)) (lf 12175328513094859710530) (lf 9371954918371161129118)) (node (node (lf 10404368998033204142098) (lf 3391779) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136281) (lf 15301640209) (lf 66524279136281) (lf 66524279136281)) (lf 123709085573321) (lf 909411)) (node (node (lf 6644080675) (lf 3244363) (lf 6644080675) (lf 6644080675)) (node (lf 34638576148527) (lf 125356540198966) (lf 34638576148527) (lf 34638576148527)) (lf 48934106603593) (lf 132507057873101))) (node (node (node (lf 237573) (lf 1144052859522465978) (lf 237573) (lf 237573)) (node (lf 1053937981860438178) (lf 3473789) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 125907840344261) (lf 139654083887216) (lf 125907840344261) (lf 125907840344261)) (lf 123709890928797)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538930286643) (lf 12482723847) (lf 33538930286643) (lf 33538930286643)) (lf 5436448843) (lf 12986944727638820388896)) (node (node (lf 6241394717) (lf 3309867) (lf 6241394717) (lf 6241394717)) (node (lf 136902151184553) (lf 1572888) (lf 136902151184553) (lf 136902151184553)) (lf 5839151171) (lf 991305)) (node (node (lf 88253503491431971867082756) (lf 3359063) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200686117023) (lf 138550948364346) (lf 140200686117023) (lf 140200686117023)) (lf 53332287234073) (lf 69826572574827))) (node (node (node (lf 253969) (lf 69826438225983) (lf 253969) (lf 253969)) (node (lf 12685025453) (lf 1089553) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 53332690001999)) (node (node (lf 47832446984211) (lf 3326221) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916265447573) (lf 15704342535) (lf 103916265447573) (lf 103916265447573)) (lf 15906611405) (lf 9445746397716005191888)) (node (node (lf 2214846491) (lf 3522871) (lf 2214846491) (lf 2214846491)) (node (lf 11584834533905444192282) (lf 109962437656616) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12544200349672429617172) (lf 61030211084363)) (node (node (lf 30239321546787) (lf 3318163) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115691389089) (lf 123158724870216) (lf 106115691389089) (lf 106115691389089)) (lf 1117015867454570708) (lf 140203907735727))))) (node (node (node (node (node (lf 286725) (lf 1974385) (lf 286725) (lf 286725)) (node (lf 3691307043) (lf 3490145) (lf 3691307043) (lf 3691307043)) (node (lf 106115557171361) (lf 138551887888456) (lf 106115557171361) (lf 106115557171361)) (lf 52233044189259)) (node (node (lf 385055) (lf 1720444884026638398) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 11275378728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 963883583311200390) (lf 52232909938767)) (node (node (lf 100615985488019) (lf 3293455) (lf 100615985488019) (lf 100615985488019)) (node (lf 101167217803412) (lf 16644104312) (lf 101167217803412) (lf 101167217803412)) (lf 6376005711) (lf 9445746396616225063072)) (node (node (lf 4228112411) (lf 3391803) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860085) (lf 125355600674856) (lf 68723570860085) (lf 68723570860085)) (lf 120960776315076) (lf 61030076801099))) (node (node (node (lf 1597603) (lf 9445818464107209818288) (lf 1597603) (lf 1597603)) (node (lf 101716168335525) (lf 3457387) (lf 101716168335525) (lf 101716168335525)) (node (lf 6644342851) (lf 136353804124246) (lf 6644342851) (lf 6644342851)) (lf 53332555817045)) (node (node (lf 270353) (lf 141304358904033) (lf 270353) (lf 270353)) (node (lf 16040452263) (lf 14630821978) (lf 16040452263) (lf 16040452263)) (lf 936859236700815496) (lf 140202833862815)) (node (node (lf 84626873552489231146975240) (lf 3408153) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 104465954168998) (lf 1573009) (lf 104465954168998) (lf 104465954168998)) (lf 14966972615) (lf 7315693637)) (node (node (lf 1318945) (lf 3342661) (lf 1318945) (lf 1318945)) (node (lf 139101174472885) (lf 131953475846196) (lf 139101174472885) (lf 139101174472885)) (lf 12617996332616565440534) (lf 68726792478765))) (node (node (node (lf 1122439) (lf 140754200232120) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 3424633) (lf 58827831894059) (lf 58827831894059)) (node (lf 55531042054213) (lf 128658162139236) (lf 55531042054213) (lf 55531042054213)) (lf 105180088500219139439820828)) (node (node (lf 10134659219) (lf 9482770504547611443392) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827363070096) (lf 1187847) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206375243971) (lf 53332690051153)) (node (node (lf 120407060603027) (lf 3195173) (lf 120407060603027) (lf 120407060603027)) (node (lf 11511308765289750265880) (lf 16107315312) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 132506252353741) (lf 7449894983)) (node (node (lf 11208532131) (lf 3342673) (lf 11208532131) (lf 11208532131)) (node (lf 69823216672815) (lf 139650191573046) (lf 69823216672815) (lf 69823216672815)) (lf 53332287348761) (lf 139104396091621))) (node (node (node (lf 9887797121271134814212) (lf 208915598639164) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009387) (lf 3408255) (lf 4094009387) (lf 4094009387)) (lf 8412670172895966150788) (lf 9298167940976811344076)) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140480991253) (lf 13422878792) (lf 29140480991253) (lf 29140480991253)) (lf 7315529805) (lf 123710025179345)) (node (node (lf 10537361557) (lf 3375413) (lf 10537361557) (lf 10537361557)) (node (lf 34638710399003) (lf 15033171992) (lf 34638710399003) (lf 34638710399003)) (lf 1744981) (lf 7584129065)) (node (node (lf 125905692565667) (lf 3539287) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551833759) (lf 14631305306) (lf 140200551833759) (lf 140200551833759)) (lf 123709622509781) (lf 8523735147)))) (node (node (node (node (lf 286739) (lf 13577312605488510795824) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 3424613) (lf 100616656707747) (lf 100616656707747)) (node (lf 141300197728417) (lf 123159530176596) (lf 141300197728417) (lf 141300197728417)) (lf 52232909905995)) (node (node (lf 1302673) (lf 17249067199) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 12214902838) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 69825364451359)) (node (node (lf 819742003734659206) (lf 3522835) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638441930775) (lf 17046757502) (lf 34638441930775) (lf 34638441930775)) (lf 7449731147) (lf 6778806307)) (node (node (lf 6375858207) (lf 3178813) (lf 6375858207) (lf 6375858207)) (node (lf 68723570810909) (lf 138549740404776) (lf 68723570810909) (lf 68723570810909)) (lf 990910679573102740) (lf 13355938164705535279146))) (node (node (node (lf 172037) (lf 811059) (lf 172037) (lf 172037)) (node (lf 101716705222793) (lf 3285391) (lf 101716705222793) (lf 101716705222793)) (node (lf 5570650179) (lf 125358956118106) (lf 5570650179) (lf 5570650179)) (lf 51133398294605)) (node (node (lf 1450129) (lf 141304224751841) (lf 1450129) (lf 1450129)) (node (lf 26941189365801) (lf 15301910628) (lf 26941189365801) (lf 26941189365801)) (lf 1663051) (lf 140202699612367)) (node (node (lf 84628054252200188107210760) (lf 3162395) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 104465886920854) (lf 14228267092) (lf 104465886920854) (lf 104465886920854)) (lf 1712209) (lf 13134568224772871192612)) (node (node (lf 10625756950164884652048) (lf 3342663) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 139100905971869) (lf 102266795671606) (lf 139100905971869) (lf 139100905971869)) (lf 122060287959238) (lf 68727060930605))) (node (node (node (lf 40134926082057) (lf 2072763) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380318609451) (lf 3539321) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 97926681115943859833552900) (lf 139653278580836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139103322218715)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 1105944) (lf 3557187603) (lf 3557187603)) (lf 129207314800843) (lf 53332555800609)) (node (node (lf 1286173) (lf 3260711) (lf 1286173) (lf 1286173)) (node (lf 136901614297269) (lf 16912621692) (lf 136901614297269) (lf 136901614297269)) (lf 8855446076609906966672) (lf 925797)) (node (node (lf 1351717) (lf 3342675) (lf 1351717) (lf 1351717)) (node (lf 106115691405487) (lf 117660227125306) (lf 106115691405487) (lf 106115691405487)) (lf 53332287332425) (lf 139104396091565))) (node (node (node (lf 1286277) (lf 16980484285) (lf 1286277) (lf 1286277)) (node (lf 7315234853) (lf 3539327) (lf 7315234853) (lf 7315234853)) (lf 47834058006599) (lf 9298154428528259072156)) (node (node (lf 954848892909928580) (lf 3227913) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33538661720085) (lf 14362402902) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 141302345490593)) (node (node (lf 12684894365) (lf 3506485) (lf 12684894365) (lf 12684894365)) (node (lf 34638576115755) (lf 16643981336) (lf 34638576115755) (lf 34638576115755)) (lf 51132995624981) (lf 8121098313)) (node (node (lf 125906229469349) (lf 3391835) (lf 125906229469349) (lf 125906229469349)) (node (lf 9371810785588751483038) (lf 16107700336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136904298930391) (lf 69826438324271)))) (node (node (node (node (lf 1204357) (lf 141303419363537) (lf 1204357) (lf 1204357)) (node (lf 819747502366670982) (lf 3424615) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 9445602264933595545760) (lf 136353669906516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 12765570287955625001034)) (node (node (lf 1433735) (lf 140203773386943) (lf 1433735) (lf 1433735)) (node (lf 91277957943850287122169894) (lf 1572997) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 114912455614661) (lf 123710025195735)) (node (node (lf 31337759301653) (lf 3277077) (lf 31337759301653) (lf 31337759301653)) (node (lf 30239992635415) (lf 11275477032) (lf 30239992635415) (lf 30239992635415)) (lf 100949364644900102929465414) (lf 7181459523)) (node (node (lf 14966595743) (lf 3277119) (lf 14966595743) (lf 14966595743)) (node (lf 106115557187757) (lf 12886376500) (lf 106115557187757) (lf 106115557187757)) (lf 52232641470487) (lf 1071986469458493610))) (node (node (node (lf 1220741) (lf 8120901689) (lf 1220741) (lf 1220741)) (node (lf 828759099802173576) (lf 3391859) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13624713411) (lf 138553095848026) (lf 13624713411) (lf 13624713411)) (lf 68725718605853)) (node (node (lf 3422724115) (lf 141304224555201) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607919) (lf 16107217008) (lf 132504104607919) (lf 132504104607919)) (lf 58829979639883) (lf 9371954918371161194702)) (node (node (lf 50031738740763) (lf 3178785) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136309) (lf 14630920282) (lf 66524279136309) (lf 66524279136309)) (lf 62128917192781) (lf 15369535652)) (node (node (lf 1008894837821505680) (lf 3539273) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9298023808194401632412) (lf 117659958689846) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122060220711062) (lf 110016824881924623227781164))) (node (node (node (lf 237585) (lf 1925339) (lf 237585) (lf 237585)) (node (lf 102816082649251) (lf 3391869) (lf 102816082649251) (lf 102816082649251)) (node (lf 125907840311491) (lf 139653681234026) (lf 125907840311491) (lf 125907840311491)) (lf 121510733455517)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840803) (lf 12080701492) (lf 3959840803) (lf 3959840803)) (lf 1053962173398221003) (lf 12986944728738600517664)) (node (node (lf 6241361947) (lf 3195179) (lf 6241361947) (lf 6241361947)) (node (lf 106115288703145) (lf 12080021528) (lf 106115288703145) (lf 106115288703145)) (lf 5704933443) (lf 991345)) (node (node (lf 55528357437477) (lf 3473749) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691372703) (lf 128655343566906) (lf 106115691372703) (lf 106115691372703)) (lf 48933972287513) (lf 9298226494919463764140))) (node (node (node (lf 1679517) (lf 139104127525053) (lf 1679517) (lf 1679517)) (node (lf 11611234469) (lf 1106053) (lf 11611234469) (lf 11611234469)) (lf 98530627489893313900199942) (lf 53332690034767)) (node (node (lf 30238650343447) (lf 3244301) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363446580124630417428) (lf 15033491552) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906513101) (lf 141302345474257)) (node (node (lf 14832607389) (lf 3424567) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455804051498) (lf 100066832859176) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12544200349672429731860) (lf 13282196226605524254760)) (node (node (lf 8412526040113556504708) (lf 3195229) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 116561655005256) (lf 106115691421873) (lf 106115691421873)) (lf 136903762026697) (lf 132507192090831)))) (node (node (node (node (lf 1335431) (lf 132507057660081) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 3228009) (lf 3825541157) (lf 3825541157)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (lf 12765570287405265141786)) (node (node (lf 1695919) (lf 141304359002305) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 14228168788) (lf 16040468655) (lf 16040468655)) (lf 119311039013061) (lf 123710025162959)) (node (node (lf 48932092846103) (lf 3227927) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437233557518980268054) (lf 12215001142) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040730831) (lf 6778806309)) (node (node (lf 12819095703) (lf 3490115) (lf 12819095703) (lf 12819095703)) (node (lf 103916399665309) (lf 119858847760436) (lf 103916399665309) (lf 103916399665309)) (lf 103366625961301253300994070) (lf 68726792478821))) (node (node (node (lf 73735) (lf 17181909176) (lf 73735) (lf 73735)) (node (lf 58826892337187) (lf 3539315) (lf 58826892337187) (lf 58826892337187)) (node (lf 46734143692867) (lf 131956428636256) (lf 46734143692867) (lf 46734143692867)) (lf 68725987057741)) (node (node (lf 5570224147) (lf 141303419248833) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607913) (lf 16912523388) (lf 132504104607913) (lf 132504104607913)) (lf 113813212455107) (lf 9371954918370892693662)) (node (node (lf 87421711769747) (lf 3424547) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339638497305) (lf 15302008932) (lf 31339638497305) (lf 31339638497305)) (lf 132505178595529) (lf 811047)) (node (node (lf 2886000675) (lf 3342667) (lf 2886000675) (lf 2886000675)) (node (lf 34638576148511) (lf 128655075131446) (lf 34638576148511) (lf 34638576148511)) (lf 66526426882133) (lf 132507057873069))) (node (node (node (lf 368645) (lf 2072701) (lf 368645) (lf 368645)) (node (lf 1053944578930204834) (lf 3506557) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125908377215173) (lf 138555109113976) (lf 125908377215173) (lf 125908377215173)) (lf 139103322218701)) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579237) (lf 12483354682) (lf 31339638579237) (lf 31339638579237)) (lf 5167996997) (lf 123710025212121)) (node (node (lf 4093878293) (lf 3457325) (lf 4093878293) (lf 4093878293)) (node (lf 864792845495992488) (lf 13422362648) (lf 864792845495992488) (lf 864792845495992488)) (lf 5839151123) (lf 991273)) (node (node (lf 88255274378863047984037892) (lf 3408215) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309487) (lf 139650460008506) (lf 105015911309487) (lf 105015911309487)) (lf 66526963769369) (lf 62129856929839))) (node (node (node (lf 385041) (lf 210015244632158) (lf 385041) (lf 385041)) (node (lf 15906250925) (lf 1187973) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 69825498701911)) (node (node (lf 47832447049751) (lf 3162383) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 15704580202) (lf 101716973625493) (lf 101716973625493)) (lf 8707854109071898132676) (lf 8302034753247350751392)) (node (node (lf 2214846487) (lf 3178809) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 116559507521576) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237829) (lf 61030211084331)) (node (node (lf 2751782947) (lf 3342687) (lf 2751782947) (lf 2751782947)) (node (lf 141300197744825) (lf 125357748158536) (lf 141300197744825) (lf 141300197744825)) (lf 1117012018962530504) (lf 1144046262788374734))))) (node (node (node (node (node (lf 155655) (lf 7584211053) (lf 155655) (lf 155655)) (node (lf 3691372583) (lf 3514795) (lf 3691372583) (lf 3691372583)) (node (lf 141300197728441) (lf 139651399532616) (lf 141300197728441) (lf 141300197728441)) (lf 52233044189211)) (node (node (lf 647199) (lf 1720444884026638398) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 12080021509) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 69825364451415)) (node (node (lf 118208171532435) (lf 3326223) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366241058964) (lf 16912449543) (lf 103366241058964) (lf 103366241058964)) (lf 7449747535) (lf 827491)) (node (node (lf 6375596059) (lf 3440955) (lf 6375596059) (lf 6375596059)) (node (lf 68723570860077) (lf 128654135607336) (lf 68723570860077) (lf 68723570860077)) (lf 120960776315028) (lf 61030076801067))) (node (node (node (lf 873787397950718084) (lf 1153054011731607728) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 92919941079177) (lf 3178861) (lf 92919941079177) (lf 92919941079177)) (node (lf 5033746499) (lf 138552827412566) (lf 5033746499) (lf 5033746499)) (lf 53332555817037)) (node (node (lf 663569) (lf 141304358904001) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 15033171973) (lf 16040583343) (lf 16040583343)) (lf 972888033719779464) (lf 122610245099727)) (node (node (lf 84628054144109948558278664) (lf 3424537) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 104465954168982) (lf 13422362641) (lf 104465954168982) (lf 104465954168982)) (lf 16040714439) (lf 7315693605)) (node (node (lf 53328528793625) (lf 3162439) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472877) (lf 136351522422836) (lf 139101174472877) (lf 139101174472877)) (lf 122610110881943) (lf 68727060930661))) (node (node (node (lf 1237127) (lf 2089213) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 3449251) (lf 58827831861283) (lf 58827831861283)) (node (lf 55531042086981) (lf 131956697071716) (lf 55531042086981) (lf 55531042086981)) (lf 105181121531399715726917660)) (node (node (lf 10403094675) (lf 3162371) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 1105937) (lf 3691421747) (lf 3691421747)) (lf 129207314784459) (lf 53332690051105)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11511308765289616048152) (lf 16643981329) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 132506252353737) (lf 6644359207)) (node (node (lf 11476967587) (lf 3162451) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672799) (lf 12886425658) (lf 69823216672799) (lf 69823216672799)) (lf 66526426882121) (lf 132507057823949))) (node (node (node (lf 1286289) (lf 1711436585126035516) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 3441023) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 8265136760400524181660)) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286629) (lf 14227767303) (lf 33538930286629) (lf 33538930286629)) (lf 6241755205) (lf 123710025179297)) (node (node (lf 12684861595) (lf 3391797) (lf 12684861595) (lf 12684861595)) (node (lf 33539064487979) (lf 15301640216) (lf 33539064487979) (lf 33539064487979)) (lf 51133264076883) (lf 8121000009)) (node (node (lf 125906229436579) (lf 3227993) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084410014100092207262) (lf 15033958496) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 119311441764553) (lf 7449960527)))) (node (node (node (node (lf 548883) (lf 141303419363565) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 3457381) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115288670369) (lf 125358553464916) (lf 106115288670369) (lf 106115288670369)) (lf 52232909905947)) (node (node (lf 1433745) (lf 141304358756543) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 12482723845) (lf 4228243495) (lf 4228243495)) (lf 5436416069) (lf 69825364418639)) (node (node (lf 963857191810515078) (lf 3178773) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772698647) (lf 196625) (lf 31339772698647) (lf 31339772698647)) (lf 6375989319) (lf 876643)) (node (node (lf 10805829787) (lf 3277117) (lf 10805829787) (lf 10805829787)) (node (lf 11658617006051033448476) (lf 139649252048936) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1761367) (lf 13355929156955920744490))) (node (node (node (lf 303109) (lf 679987) (lf 303109) (lf 303109)) (node (lf 828759099802173604) (lf 3457393) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6644392003) (lf 128657491050586) (lf 6644392003) (lf 6644392003)) (lf 68725718605909)) (node (node (lf 1712273) (lf 141304224751809) (lf 1712273) (lf 1712273)) (node (lf 62125695672361) (lf 15704342533) (lf 62125695672361) (lf 62125695672361)) (lf 58829040083011) (lf 140202699612319)) (node (node (lf 84628054252200188107194376) (lf 3195163) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515577) (lf 14362001425) (lf 1515577) (lf 1515577)) (lf 53331750412361) (lf 130307497435301)) (node (node (lf 123708011454623) (lf 3408201) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 12886392886) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122060287959190) (lf 68726792429645))) (node (node (node (lf 79791760605864921497911300) (lf 2089195) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218878664867) (lf 3187075) (lf 96218878664867) (lf 96218878664867)) (node (lf 117111478853827) (lf 131957099724906) (lf 117111478853827) (lf 117111478853827)) (lf 123709890977949)) (node (node (lf 29138736029715) (lf 3227907) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959873587) (lf 11274616839) (lf 3959873587) (lf 3959873587)) (lf 129207314768067) (lf 53332555735073)) (node (node (lf 2214830107) (lf 3309863) (lf 2214830107) (lf 2214830107)) (node (lf 106115288719529) (lf 17046683665) (lf 106115288719529) (lf 106115288719529)) (lf 8855446076609772716176) (lf 991333)) (node (node (lf 29139809902627) (lf 3375445) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115691405471) (lf 119859250413626) (lf 106115691405471) (lf 106115691405471)) (lf 66526963769429) (lf 139104127590605))) (node (node (node (lf 1417349) (lf 16980353213) (lf 1417349) (lf 1417349)) (node (lf 7315365933) (lf 57349) (lf 7315365933) (lf 7315365933)) (lf 5839069255) (lf 9298167940976408625308)) (node (node (lf 1237015) (lf 3326217) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 14630469639) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15906480331) (lf 123709890961617)) (node (node (lf 14832378013) (lf 3522869) (lf 14832378013) (lf 14832378013)) (node (lf 34638576115739) (lf 16912449560) (lf 34638576115739) (lf 34638576115739)) (lf 51133264076821) (lf 8121098281)) (node (node (lf 125906229502117) (lf 3440987) (lf 125906229502117) (lf 125906229502117)) (node (lf 9371810785588483047582) (lf 16644571256) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 136903762043081) (lf 8523735119)))) (node (node (node (node (lf 1335429) (lf 132507191877809) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 3457383) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9445602264933595480224) (lf 138552693194836) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 12765570287955625000986)) (node (node (lf 1695879) (lf 1153061708313116862) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 13422362629) (lf 11879702699) (lf 11879702699)) (lf 110514274869385) (lf 123710025195727)) (node (node (lf 48929945346069) (lf 3326229) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 12080021521) (lf 34638307581975) (lf 34638307581975)) (lf 14027448523) (lf 7181459491)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187741) (lf 109963242962996) (lf 106115557187741) (lf 106115557187741)) (lf 47834326425623) (lf 1941613))) (node (node (node (lf 1351813) (lf 206716306915384) (lf 1351813) (lf 1351813)) (node (lf 828759099802157192) (lf 3424627) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13624729795) (lf 139652607492186) (lf 13624729795) (lf 13624729795)) (lf 53332555767885)) (node (node (lf 5570207763) (lf 141303956250849) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766697) (lf 16643981317) (lf 106114751766697) (lf 106114751766697)) (lf 58829979607107) (lf 8265145767599913156766)) (node (node (lf 50031738707987) (lf 3211553) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772715033) (lf 15033171985) (lf 31339772715033) (lf 31339772715033)) (lf 62128917192777) (lf 129757741613220)) (node (node (lf 2617548835) (lf 3162443) (lf 2617548835) (lf 2617548835)) (node (lf 9298010295745849426076) (lf 119858981978166) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1777753) (lf 132507057873125))) (node (node (node (lf 368657) (lf 1925307) (lf 368657) (lf 368657)) (node (lf 129204361715875) (lf 3416479) (lf 129204361715875) (lf 129204361715875)) (node (lf 125908377182403) (lf 136355548954736) (lf 125908377182403) (lf 125908377182403)) (lf 123709890928845)) (node (node (lf 29139004497941) (lf 3293443) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840787) (lf 12214255623) (lf 3959840787) (lf 3959840787)) (lf 1053962173263995074) (lf 12986944728738600452128)) (node (node (lf 2214830101) (lf 3244331) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184565) (lf 12214255640) (lf 136902151184565) (lf 136902151184565)) (lf 5704933395) (lf 925769)) (node (node (lf 55528894308389) (lf 3490133) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200686117047) (lf 131953878499386) (lf 140200686117047) (lf 140200686117047)) (lf 66526426865689) (lf 1957999))) (node (node (node (lf 1679533) (lf 1153060608667254972) (lf 1679533) (lf 1679533)) (node (lf 15906218155) (lf 139269) (lf 15906218155) (lf 15906218155)) (lf 113812943986883) (lf 69825498701915)) (node (node (lf 47830836387863) (lf 3260685) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464594523139899412) (lf 15301640199) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738501) (lf 123709890896033)) (node (node (lf 8117414157133615939732) (lf 3473719) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834534455804051482) (lf 102265856147496) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12544182333624451366932) (lf 1925227)) (node (node (lf 1368103) (lf 3277149) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 117661166649416) (lf 106115691421857) (lf 106115691421857)) (lf 136904298930377) (lf 132507192090799)))) (node (node (node (node (lf 1597575) (lf 1153054011731837136) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 3359083) (lf 2751766537) (lf 2751766537)) (node (lf 4765294659) (lf 125358687682646) (lf 4765294659) (lf 4765294659)) (lf 14967087323)) (node (node (lf 927837191354318982) (lf 141304358969585) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 14362001413) (lf 11745452199) (lf 11745452199)) (lf 114912455598217) (lf 140202833862871)) (node (node (lf 31338296188949) (lf 3277079) (lf 31338296188949) (lf 31338296188949)) (node (lf 11437260579666835849238) (lf 12482723857) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198023) (lf 59930162520133)) (node (node (lf 14966579351) (lf 3178821) (lf 14966579351) (lf 14966579351)) (node (lf 139100906021045) (lf 123157382692916) (lf 139100906021045) (lf 139100906021045)) (lf 12617996333166656897046) (lf 59930565189709))) (node (node (node (lf 188423) (lf 140754200232120) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 3252619) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734412128323) (lf 136354475212896) (lf 46734412128323) (lf 46734412128323)) (lf 68725987057693)) (node (node (lf 3422773267) (lf 9482770506747171700960) (lf 3422773267) (lf 3422773267)) (node (lf 7084346957107568115856) (lf 17046683653) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416455883) (lf 9371950412022486253726)) (node (node (lf 102815008792731) (lf 3457315) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279119913) (lf 15704342545) (lf 66524279119913) (lf 66524279119913)) (lf 132506252353743) (lf 909383)) (node (node (lf 3422904355) (lf 3457359) (lf 3422904355) (lf 3422904355)) (node (lf 69823216705591) (lf 131953610063926) (lf 69823216705591) (lf 69823216705591)) (lf 48934106603545) (lf 139104127639781))) (node (node (node (lf 368669) (lf 68726792364093) (lf 368669) (lf 368669)) (node (lf 1053944579064422562) (lf 3539325) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 125908377247941) (lf 139654620758136) (lf 125908377247941) (lf 125908377247941)) (lf 139103322218653)) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638579221) (lf 1572871) (lf 31339638579221) (lf 31339638579221)) (lf 6241755211) (lf 123710025212113)) (node (node (lf 6241361941) (lf 3522861) (lf 6241361941) (lf 6241361941)) (node (lf 1116998273120780456) (lf 14227767320) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 6107586627) (lf 598057)) (node (node (lf 99517145063587) (lf 3424599) (lf 99517145063587) (lf 99517145063587)) (node (lf 105015911309471) (lf 13423345736) (lf 105015911309471) (lf 105015911309471)) (lf 66526426767385) (lf 8523751535))) (node (node (node (lf 647185) (lf 210015244632126) (lf 647185) (lf 647185)) (node (lf 12684992677) (lf 196613) (lf 12684992677) (lf 12684992677)) (lf 927851487757353094) (lf 53332690001951)) (node (node (lf 84022336846697872777953286) (lf 3211535) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 16107044871) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 9445746397716005191840)) (node (node (lf 4228128799) (lf 3211577) (lf 4228128799) (lf 4228128799)) (node (lf 1548349) (lf 117659019165736) (lf 1548349) (lf 1548349)) (lf 121510599237781) (lf 59930565173323)) (node (node (lf 30239724216359) (lf 3375457) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691323553) (lf 128656283091016) (lf 106115691323553) (lf 106115691323553)) (lf 1117015867454570696) (lf 1144046262788374702))))) (node (node (node (node (node (lf 286727) (lf 62129856946257) (lf 286727) (lf 286727)) (node (lf 88858040197222780681601030) (lf 3375461) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557105825) (lf 117661971955796) (lf 106115557105825) (lf 106115557105825)) (lf 51133398278219)) (node (node (lf 647215) (lf 17249067247) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 12080685108) (lf 3154468903) (lf 3154468903)) (lf 44535120453701) (lf 52232909938719)) (node (node (lf 118209782145171) (lf 3391763) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163456660) (lf 16912539772) (lf 846777897163456660) (lf 846777897163456660)) (lf 5302214727) (lf 7181475939)) (node (node (lf 4228112407) (lf 3506491) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860061) (lf 131952670539816) (lf 68723570860061) (lf 68723570860061)) (lf 118761551593620) (lf 13355938164705535475786))) (node (node (node (lf 1089541) (lf 1153054011597390000) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 3309933) (lf 101716705222821) (lf 101716705222821)) (node (lf 5570617411) (lf 139652339056726) (lf 5570617411) (lf 5570617411)) (lf 68725987057755)) (node (node (lf 1187977) (lf 141304358772929) (lf 1187977) (lf 1187977)) (node (lf 8781505959783715651750) (lf 15033475168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 972891882211819656) (lf 140202699612375)) (node (node (lf 84628054252200188107210772) (lf 3490073) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101167352037526) (lf 13422960712) (lf 101167352037526) (lf 101167352037526)) (lf 16040845519) (lf 6778560549)) (node (node (lf 53328528777241) (lf 3211591) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472861) (lf 138550545711156) (lf 139101174472861) (lf 139101174472861)) (lf 119311441649815) (lf 62129722662957))) (node (node (node (lf 1368199) (lf 2072811) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 3473785) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 97926090784102505085681668) (lf 136354743648356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 123709890978005)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1187975) (lf 3959857203) (lf 3959857203)) (lf 120410416439491) (lf 53332690018385)) (node (node (lf 981871590655615122) (lf 3309861) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288719541) (lf 16644186232) (lf 106115288719541) (lf 106115288719541)) (lf 8265082710607389065360) (lf 7449665575)) (node (node (lf 11476983971) (lf 3227987) (lf 11476983971) (lf 11476983971)) (node (lf 11732412989545260630046) (lf 109963645616186) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 48934106505241) (lf 132507057823917))) (node (node (node (lf 1417361) (lf 17249050861) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 3473791) (lf 3288703013) (lf 3288703013)) (lf 43435608825923) (lf 9298167940976811344028)) (node (node (lf 117110136348821) (lf 3178761) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538930286613) (lf 14228185172) (lf 33538930286613) (lf 33538930286613)) (lf 7315497029) (lf 141302345490641)) (node (node (lf 14832345243) (lf 3424565) (lf 14832345243) (lf 14832345243)) (node (lf 33539064487963) (lf 15704342552) (lf 33539064487963) (lf 33539064487963)) (lf 48933972369429) (lf 8120999977)) (node (node (lf 99517413531813) (lf 3277145) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588751548590) (lf 15302393956) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136903762043093) (lf 7449960495)))) (node (node (node (node (lf 548899) (lf 132507192107217) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 3359079) (lf 100617059360931) (lf 100617059360931)) (node (lf 7121298999747529801888) (lf 128657088397396) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 52232909840411)) (node (node (lf 1695889) (lf 17114718431) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 12483338298) (lf 7449468967) (lf 7449468967)) (lf 44535120437257) (lf 69825364418591)) (node (node (lf 963870385950048390) (lf 3195157) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307680295) (lf 1187864) (lf 34638307680295) (lf 34638307680295)) (lf 7449731143) (lf 811075)) (node (node (lf 10805829783) (lf 3309885) (lf 10805829783) (lf 10805829783)) (node (lf 11658900734477227884572) (lf 100067638165556) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 52232775720983) (lf 13355938164155175485482))) (node (node (node (lf 565253) (lf 203416228479026) (lf 565253) (lf 565253)) (node (lf 792726454291169416) (lf 3482023) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 97322144410151951708749891) (lf 131956025983066) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 51133398294557)) (node (node (lf 1543675923) (lf 141304224686305) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783081) (lf 15704563818) (lf 106114751783081) (lf 106114751783081)) (lf 58829979623499) (lf 140202699579599)) (node (node (lf 1269787) (lf 3244315) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 14362484822) (lf 31339772813353) (lf 31339772813353)) (lf 62128917192783) (lf 15839568068)) (node (node (lf 123708011454621) (lf 3424585) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401697964) (lf 109963377180726) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 118761685827734) (lf 68726792429613))) (node (node (node (lf 756683911430455428) (lf 2089179) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082665643) (lf 3219847) (lf 102816082665643) (lf 102816082665643)) (node (lf 125907571876035) (lf 136355146301546) (lf 125907571876035) (lf 125907571876035)) (lf 121510733455565)) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691405347) (lf 11275395112) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 12986944728738600517712)) (node (node (lf 1946378261) (lf 3457321) (lf 1946378261) (lf 1946378261)) (node (lf 136902151184567) (lf 17046839422) (lf 136902151184567) (lf 136902151184567)) (lf 5839167571) (lf 827465)) (node (node (lf 55528894275619) (lf 3391829) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200686117051) (lf 123157785346106) (lf 140200686117051) (lf 140200686117051)) (lf 53332287332377) (lf 139104127590573))) (node (node (node (lf 1679493) (lf 141304224653533) (lf 1679493) (lf 1679493)) (node (lf 90673421238059478307651620) (lf 1105925) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5839052867) (lf 1826911)) (node (node (lf 30238247673875) (lf 3178765) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464596172608782372) (lf 14630838362) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432133) (lf 141302345474265)) (node (node (lf 12684861589) (lf 3359031) (lf 12684861589) (lf 12684861589)) (node (lf 34638576050203) (lf 17046683672) (lf 34638576050203) (lf 34638576050203)) (lf 51132995510293) (lf 7583899689)) (node (node (lf 6641602578041397330052) (lf 3490139) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9371806279240076607646) (lf 16913006716) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123709622493385) (lf 8523735087)))) (node (node (node (node (lf 1597573) (lf 141303419347153) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 3539303) (lf 1384489) (lf 1384489)) (node (lf 9445602264933327044768) (lf 139652204838996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 12765570287955624935450)) (node (node (lf 1433759) (lf 141304359002361) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 13422862408) (lf 11879702695) (lf 11879702695)) (lf 119311039013063) (lf 140202833862875)) (node (node (lf 31338296188951) (lf 3162391) (lf 31338296188951) (lf 31338296188951)) (node (lf 11437260579666835947558) (lf 12080783412) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448519) (lf 1876069)) (node (node (lf 12819095707) (lf 3547567) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472891) (lf 116560312827956) (lf 139101174472891) (lf 139101174472891)) (lf 52232641372183) (lf 62129722712165))) (node (node (node (lf 1613957) (lf 141303956054201) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 3473779) (lf 1400875) (lf 1400875)) (node (lf 111063963566275) (lf 125359358771296) (lf 111063963566275) (lf 111063963566275)) (lf 68725987057749)) (node (node (lf 1812127763) (lf 141303956250817) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833321) (lf 16644087928) (lf 132503030833321) (lf 132503030833321)) (lf 12175256455500821782594) (lf 9371954918371161194654)) (node (node (lf 10404224882845128286226) (lf 3277089) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279136297) (lf 15033573472) (lf 66524279136297) (lf 66524279136297)) (lf 101553901283135817486237712) (lf 129757741613220)) (node (node (lf 2885984291) (lf 3195211) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 123157516910646) (lf 1564735) (lf 1564735)) (lf 53332287348821) (lf 139104396091627))) (node (node (node (lf 630801) (lf 1794235) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 3441021) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 117111747322053) (lf 138554572243056) (lf 117111747322053) (lf 117111747322053)) (lf 139103322218709)) (node (node (lf 46731190542357) (lf 3326211) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 12214919222) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 12986944728738332016672)) (node (node (lf 4093911069) (lf 3260715) (lf 4093911069) (lf 4093911069)) (node (lf 136901614280873) (lf 12482723864) (lf 136901614280873) (lf 136901614280873)) (lf 6107619411) (lf 925737)) (node (node (lf 55528894341157) (lf 3539285) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200686117039) (lf 136351925076026) (lf 140200686117039) (lf 140200686117039)) (lf 66526963769417) (lf 7584211051))) (node (node (node (lf 918828892453732484) (lf 2089087) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686309) (lf 1187845) (lf 11879686309) (lf 11879686309)) (lf 118210990497987) (lf 53332690034719)) (node (node (lf 47832447000599) (lf 3293453) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464596172608667668) (lf 15301927012) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480325) (lf 123709622460577)) (node (node (lf 1302559) (lf 3506487) (lf 1302559) (lf 1302559)) (node (lf 11584825526706189451290) (lf 12886278184) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12544200348022960848916) (lf 61030211084387)) (node (node (lf 25841275035683) (lf 3342685) (lf 25841275035683) (lf 25841275035683)) (node (lf 141300197744829) (lf 119860189937736) (lf 141300197744829) (lf 141300197744829)) (lf 1008925627905638600) (lf 140203907735759)))) (node (node (node (node (lf 1335443) (lf 1153054011731837104) (lf 1335443) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 3391851) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5033730115) (lf 128657222615126) (lf 5033730115) (lf 5033730115)) (lf 999920078253801626)) (node (node (lf 1187857) (lf 141304358969569) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 14362386518) (lf 16040452267) (lf 16040452267)) (lf 972891882211819716) (lf 123710025162911)) (node (node (lf 48930482233365) (lf 3326231) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437260579116744491030) (lf 12483436602) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972619) (lf 59930162520101)) (node (node (lf 14966841503) (lf 3195205) (lf 14966841503) (lf 14966841503)) (node (lf 106115557138605) (lf 125356405981236) (lf 106115557138605) (lf 106115557138605)) (lf 12617969311018801217558) (lf 59930565189677))) (node (node (node (lf 319495) (lf 16711876792) (lf 319495) (lf 319495)) (node (lf 32438747488291) (lf 3375481) (lf 32438747488291) (lf 32438747488291)) (node (lf 55531042021443) (lf 138553498501216) (lf 55531042021443) (lf 55531042021443)) (lf 68725718556749)) (node (node (lf 5570256915) (lf 9482770506747171569856) (lf 5570256915) (lf 5570256915)) (node (lf 8855234388183685070992) (lf 17046741118) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509478091) (lf 1843297)) (node (node (lf 120407194837147) (lf 3522851) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279119897) (lf 15704662122) (lf 66524279119897) (lf 66524279119897)) (lf 123709085556937) (lf 909351)) (node (node (lf 6644129827) (lf 3178833) (lf 6644129827) (lf 6644129827)) (node (lf 69823216705583) (lf 136351656640566) (lf 69823216705583) (lf 69823216705583)) (lf 53332287348809) (lf 130307900350669))) (node (node (node (lf 630813) (lf 208915598770268) (lf 630813) (lf 630813)) (node (lf 1417261) (lf 3359103) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 139654889193596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139103053717709)) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661834789) (lf 1572999) (lf 33538661834789) (lf 33538661834789)) (lf 7315497035) (lf 141302345490653)) (node (node (lf 6241624093) (lf 3440943) (lf 6241624093) (lf 6241624093)) (node (lf 1531963) (lf 14362001432) (lf 1531963) (lf 1531963)) (lf 6107586579) (lf 8121098341)) (node (node (lf 125905424130211) (lf 3473751) (lf 125905424130211) (lf 125905424130211)) (node (lf 140200551866551) (lf 14228652116) (lf 140200551866551) (lf 140200551866551)) (lf 103971162662587912732344344) (lf 69826572574799))) (node (node (node (lf 385031) (lf 210015244501054) (lf 385031) (lf 385031)) (node (lf 15906218149) (lf 1089560) (lf 15906218149) (lf 15906218149)) (lf 963880284776317062) (lf 69825498701903)) (node (node (lf 84023517438318590189256710) (lf 3244303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366442524836) (lf 16107233392) (lf 103366442524836) (lf 103366442524836)) (lf 5436465227) (lf 9445746397716005126304)) (node (node (lf 6375612447) (lf 3309881) (lf 6375612447) (lf 6375612447)) (node (lf 33539064504365) (lf 119858042454056) (lf 33539064504365) (lf 33539064504365)) (lf 119311307415701) (lf 59930565173291)) (node (node (lf 3154452519) (lf 3408225) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744817) (lf 131954818023496) (lf 141300197744817) (lf 141300197744817)) (lf 1117015867454554312) (lf 1080995317913600174))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29b46aa8abd077a0f0c5468137125624b446388cb126623f40d580890fda19fc1388d85950a0bcc6c1c9631b03239452f887a84e30d541c8840f06f60bfc42a8271052a35fe0e282589aab22846be8d55150135f61ac883a9adb1d2c5544d6b925a293c48c4d2d85da2a7455a83b701da2a443ad8a811a5a2a241a683249a5b045c08c8ab50eb62a04076818106222ad4016802b1a5a2a4455a83b703460d4c6b686bf1ad62af41de8a8d0722104c207884b057622f26b5c3b7109e2a846bd83631ad535ee1a981a31ae2105c6bcc2bb1aef1d4c5584d75948235ce52a8a529ae3226c41a8ab91482189c6b7c8db14a6218a6b6ca91076e068c0978a7714de016453a800114da2a940d58933118e23ec4958137077a0ee455e80890d3a229c27e81a1082e0abc04e4d6b90a22a326b4c5eb1acf22e441c4d379a12258a176ca9d05da34dc55a4d658bce20fa6b1c5e7107935861a5883e9abf2a446aec34f07aa0c924a5c7ed1295336e017802b19b5356e5488d57914220ea69bcd371aae2a026acc3551075355e3ab875d15622a542f68839116e2a426aac7570eba2ac454a8d53913a35462f688389a9f322c4b14d458bd633c644f883885db0bb408c8117030200045368cf11512040448d88cf11fe35126a6c67510fd352e33785ac9a930d1c1924d478bc61a742d64d459a86068c548834d1a822af41ea875315620aec452841699e333c46a1c75b1501350653a8a6d106a28fc4728a5f10fe21f4288894a99e333c416282cd150a34fe5468a911a670d4c1c88d2f8e9a341c5544cf1862e2526699896e91a70aec20c42ed8232045c0c080ed05da234c07b8cf115122a040fa80590006000453683b7051a081c4a488cb125a04dc1b6836306520d4455a802d1a3a2a1469482ee99e303b417688d301ee2a2454081f519e22ad41a8832699e303b40c0811702320bb446980f715122a0469781f500b229d40008a6d1a3a0cac54282c7151a04dc67883df125a13f455e88cb11fa20d40448a3f051e34f64728a5f10f934be08b811905da234c07b8d2e9a67239451f88349a5f2a2454081f501da00b40158d1d1a59340e456883a92971fbc04448e391c625b2469c2ed150207d408c8117030203b402c8003000229b46998a890202246448e8d1d1196234c542892d129604dc10382c7050e34bc55a8d0319d534ce54e82ed1502046408b83131a6634dc55a4d3b86b234e615d82329a6f2a441ac883b107e22dc2f68ab10eaa2a5269acd27139d34ce6978a809a631f0c4134d2f83ea00b401587530e9a2ac45548a9105763434696ca851a570bcc694c9651a4f236c692ca411069348e1d280769a4329dc53780270bd2151445d88250e021c0c413869b0d3e1f143e3809d00ee0a940b984149a3f342c41a4d1d86920c9a68dc8e113a92836456883c93a715d45068a2f13a534662ba8d1785e634564ea8d13940a25aa688ca55139d343e1ab883e9a1b0d4c0f5822c9a1728fc684ca6114bd341e0f582fe9a0b189c43142ed81da0bb407b8a890eb62ad40fa8327069e2a42681c96311ca26045488cd3150a0b1c1a78329076e20ec1b988ad07062ae2679c5f110710bb617681f5022e0604076805914ea0004536875b156a0804544810119a6246448d8a851196233c49688ff026e0b1c675896311ca26046798089051a0dcc1c18ab9152234064568cff869e20ea679ca8903ea1d6c55a84fd19e62a4267ec83b06aa0bcc5424cfb99d62a1267cc2c705e533de1b98cf591ca2602678ccf1065533ce53b8a6f069e0ca41e983d1013933c653b8a6f07ba0f6c04e4ced868e0c9a675c2c7199f00b401582f286d3116c25442ed83ea046408b818101da00b40158287199e0dbc1b8836904022a2439d87570eba1cfc3ad874115622a5455a8cd3150a0bb44b188e513b228c452f8ced153a33ac2c9882e99d71664442854f157a2a646758cef8be620e2676c5ed10fa20e444e8abc99d722845484ce993ba339e5228a6499cb0d54671c8b7107526a651e89a899c31c344174cdf8aae1a0c238859899bb0d1c66a4cdb8aa215d266cc5e50b5d335e45385e90d3a1c0265bccb712c933561d1841899a70d2c1934cd1916a20e2667c05b00b2000c0008137048e333649889579456255a665c2c707060bba507ca61141d33260728584998f179c2d64cc5883e136c25b8449198726d4526899c99831ccc39884f70f8e01da65fc7330e6213dc22f4cbd8e0e1e6c3c34cbb94a232e65308a1c996f29545204cb581f603e46414cb396c603645ce4a15945e2852658c0cb0ae532be2b88cad88721cba655c2f1195303645b14c9f993e30ea653c8df1419329607b83189947080418b4ca19936276264fc74b186d327646d896505e1326e47289cc992300440eb8c90993323f464bc063119623c264ac8c50021324e0088c9180c6231452688ee991f29344624c8d947e322e530896e99130ef443e4c87898e10da642c74d186d320e10182051903004404488c9149e23f263fc8fd011131f642f8c7b91ba295a63cc753187531de3a98bea98eb116c639c1eb0e6531c63a98ba298df1d4c6084c6d98d6306c2eb8bf498d717042e28bf898d33194633cc470e963152632c74d0ea63112631cc1d0b8230da630cc6118c6301c2e08c0a98c717342dd8c1a98c3304c61185b71879) (ReplayFast.packedGroup 6 0x246c46788ff153a03b453b8a6f14ea16d408d85d50bb617746d98a99154a2a5455e8cd90b5a148c34f809d050a02243f68881076e0c945488cf9869a350a440ca7714de16d42ea8a990b5a177454a8cd90a46176c552869f013a19bc6d98abd005a00ac4428a5f11ca258c54883d11a9233e4542431380b206040008a6d061a0c240808919119624b409c813704e203b455a8881076e0d8c6c78a850626371c1968a91107622e445688a1116e2a9455c8abd156219d431387dd0da6372e43d8dc99a1227f26e3c02d005600a409682f71a7b226c4914881956a01640c0800114da0c3418481011232232c4968139026e246c46788ff153a09c407683131a7a0cb4440883a9b870a8404e48dd8af214d44e886d911ba2802440ca7514da2a4445c88ad114222dc5528ab9157a2ac433a86270da627f44728a5f11021f7c3f080889aab275443188e114b5326e64d8a5e9a7b00bc0158029025a248c49288db11ba25944e78a0119d62a146c78d3d062217ac2f38aa51532188c2bc4d3d95220f5445c88ad157a2a9455c86750c4e1b4a189cab500b206040008a6d061a0c240808919119624b409c8601153a03b42da8a91069e20f41a788b9114237246e38a951532336466385230d720f4c1924311869620f2186ca9d04e20604076802b00522a24548830d06160c441898d3d156a35546ea4db9924e238452488349b6b1b5c6c2c50510f535561db812f00b229d40008a6d0baa176c2ee8db315322a9454a8abd07860ef45468137125a232c47e808909fa16d453b8a6f005a00ac66c85ad08ee19bc34f809d0fda3614537802707220dec129802501ca032269eca91005600a46db812d1246236c4b28cfc92970d5441e4313805600a41898ab51b1a375244dca5512c90c4e02c8a75000229b445c88ad114222dc5528ab9157a2ac41e183bd151a04dc49688cb11fa022433f852f1aaa297c47289fd0daa189c6e1430d84e203b401580291b96252c18683131a7a04b4491892711b623844b28a4919fa226a6d4c5e90b5933f6016802b19f935e666d8aa10d2616b269ecdb903ea36a455a85db0bba2a9454a8201150236d469e8d789b6b1f543ee8ab10a8a0aec4124d7992c635e4016802b05e61d345428d0d155136a62da884106b236d24a5cdcb04e203b44a58da9065a0ce441d8ab4941329545044da9805600a4096892111ca25bc18b82cd151a36a44288abc9297372c0c080ed0b6a046c41c8ab5129636cc55e4dcd8f9601da6e5c271030200ac0148dcd061a372c0968921124e23944708a5f149237645528ddb157a228444d4ddb80b229d40008a6d10fe21f433f8675051e36826ecc8b91135372e2da8dcb0402375e5408dd186b220fa6e6c27101da00ac0148dcd1ba22af44508ab50672375641a812d1492374e50289269ba300bc0158da9066a0cc419c8a81150a2ad445c88ad116e2a9455c8ab11b9e2a6431b8579139a273c4e888e511b6237452f89ff14ae21f436c880710bd373e2f38d0e9b5300bc0158029025a2484491892711ca236c470896f14be273c5248da89b9b0604076811b12962af44508db31569252e2da894a9b8f17542e78dc69b972ad46c6c5db154a22ec6bb494b80b200042d685af0cde119443f8a6511ba25cc509831710560b344a58d8d026d37262ec85dd1b8f2a9445c8ab4929729d4536894b0e9136e66dc8abc9b8b116c3994dc390ae2a826e0c7e30e9136fe22b85829b7b1d345544dbb91ba290a495ca4d125536e66d98ab51b6f16d441c4db584022a026d9c5d50bb62a646a38aa49b6321fc288887c9b5f21245504da990fe0c5c41a866f105a2ad42ba8cc71531368604481391b1b23f44c8ca4f1259226e41a8ab484e306040768117023209c407b8a911512068c6c68aa511360edc1ea8abd0cf6264455a834f1a022ae443f8a5f11ca258c4e6883b1adb0d3c1e48a8d116e0fdc558802d199636645428a9905fe35b4540876f152a364e2f9883e9adb07ac6b649918cf636ba44dca911512226c6c48ab491372a245488aa5113620d451f88e514be01640008d93151a04dc49688cb1322214455e867b10fe21ec14883c69b2736a455c489b913636845428d93005a00ac695489b913622c441a8abd156228fc33d8dab91ca297c6d1c7dd10f536365488a890346016453a80010d7e06ac49988c7125604dc09c8da307aa2af43428db1156a22e46d58ab9005a36346cb8ccb150936ae45c802d005636ac54282c71b1a0bca6d8c3d5157a0edc6d7c8351a1621fa6d5c8b314de0f441d1834708320bfc19381c3044208426d1ca91151200b40158da3156a0d3c45c8d8f08262a141be8d8d05ed368e6d18dab157136b62cc850f10f536ae5488a891b5300b46a48a851a52332a6d3c7df10f5369651f868511ca297c43f4da395222a24016802b1166368454282c71a5536861d183470825367e15d84169b3b087c5404d9b86a20c926c6c96b11c227546c68d99805e00ac6c84d93858e364a6cbc34b107536560f587309b27212c5464d918a9e15d26c7c34b064936366798a989b1720bc4b18a61146134b61a48d4288a311442c142ed8f9e01da138c2ed076e2a740768d2d152209c45448d89869e0c92138c11703020c441384d878c6e15e26aac8b710f61f7c558427195220edc0d1812f00b229d4016802b0002)) (q (ReplayFast.packedGroup 6 0x28fc4728a5f1522016453a8d49076e233c0d58933118e23ec02d4d2b8a8a0da2693c8a515610006076888106262ad40008d2b15122a4419f8d2712ca33e66758a8d19f236ca695c313156a0cfc4408003805a00ac1628d2a80030c4c55a800315122a440768a851a9229dc53783d307a202741a3800106822a046ad8d2e930307ac364c7b50e6100061898ab500062a2454880ed150a2a746a483d5157a0edc440805914ea00ac014800114da20d451f8a41148e292447288db11be238452f89cf1362249c43f812d03121b2408081ab111b245c526893284e3140c6c2405b9a820edc696400381da22041898ab5150a000c1388d3f157a0ce454e802b005236e409681a300b62a94446883491bb0d4c6cf488d9a8e2a6434e802f005600a45208a4711b6237c4e789b1111a237202dc02900560ce45488db9025a068c41a8a3f11ca26043ad805b15020edc1a9841306fa35ec4278aa080b7068c3ad805b0ea62a0455888d306fa0e441ba8a8c9a7f2a140018d3e91a70d4c4694d3f805200ac1898ab50672220454e80ed01e62a446dc812d0346016453a8835147e290452388e511b6237c52f89cf129e26c469f887f0d9206ac49988c711f6350269fc02d00520edc18a83bd151a0e4420a841305520d4c6ce488d8bd215e454a86210b661bfc232852b0921000e1898ab5153a2a440018ab9116235da001ca9106262ad419c8a85110203b453b8a6f005600a441a8a411492236c47089cf124e04b40d18003157a229c4528aa5156234cc54c876b152a179466c84790b5a223435386b1154202743ad8d7115020df41a982af081d34ce017802b1b0d232e1c882fe80b71d6c54082cd1a7d000e014802b06262ad419c8881106a29244708927025a2a440798a8504e2000c1de875b151a34cc5404003906a290446d8a53147e239452f89811522016c02c800310fa21fc6a087dd0fde1f8c47d88fd1562231c46588bb1316254c55282490d8a218c1c682cd06f127ee1a982bb081d1b26017802b005219bc36486c50af22a642d685b30bca11946ea490593f6236604488d9120923766a38d7915310c4e07688dd01ee2a24189832d1102045c6af883a9adb0e0c1ba4d5f865a00b40158cfb1abe2a1454888b9115a228445b8db3154a2ae455e8ab1151a19ec16383831bc20bd454c89650be6236c54a89ff0a6a1b5a6afccfb1b1e0edc54888b9115a228445b8aa515722af4558867b119e297c47289fd0dae1b4c29a8637152a17cc54c49ad8a9e3462189c8dd01ee2a240768271110237644d68313154926b654489ad106e2a4445688a11b662ae455e8a8d1abe2a146a483b7119e297c4728963139a35b26afc02d058e0e0c665896311ca26041ba8cfd876e0c924d6ca891bde2a4246eca9d110226b408b8ddd19f617ac2f385ed154a2a6454a8a91005e00ac45688b715722ac431b88dc99f70cb441f49ad953a22040768dd71bf217ac2f38aa5153226b41db8a911abe2754470896b19fa2a241a78db31b1e33ec5464d5f805e00ac6fa49ad8bce2a642f58aa5135a2af4548802f005636bc2bc89d511c225ac67e8d5f151133f641d8cfd06aa0b1454249ad8bd62a942f38a990bda2a54017802b005237dc6d78579139a273c47288db14be26b443f866f0d9237c42484df7805e00ac0148df69bf3375c41c4df7825a248c46d89cf1beb15e46d7c6370c4636bc55c4dd7953a2204076802f005600a46eb85eb0bce17b45528a99152a2a4445688b7157237d45584dd79bae2a426fac6370a6a15e44e788db135a27fc24886cf0cde37c623285b29a4310c423e488191022a746f88ab51a422a426f9c7c500ed363643d87d5104934866c680ed0bb62a942ee8a950baa2a642da8a7714de16b466c85230d3e0274013875315621514159874d104e2aa43e287c71a4206bc03b4df1952236dc2da8dd7916e2ac43ab8dd69bdf0d3c41f4d438fda21ea496c351107d0c362da883e84e309c4076830d01ee2a24440892d1a862ad26f6c7c31bcb116c3974d43952237946a1832d06820cfc5408a8514ee29bc6a483d107a634bc04e4deb8f92209a697ca77004e1d643a9874d1a5e2a545588aa9073e0e841f9853b00ee37a63e288269bcf06bc6e6c7c91b9937966a1832d06820cfc5408ddb1509378e1ea8d489bb735246adc3f71a5d24b618680f7151203b449683b71b122a4263dcc7b12cd24b618680f7151209c4440892d065a376c6ad8abc9bc318dc6aa8d989bbf31ec4e84ddb84e20c3407b8a89110224b46ed8ddd865a20ea6edc92d065a2a4445c88ad116e2a9455c8ab10cf621fc52f88e513fa1b5c36985350c6e2a546c98a98925b00ac014812d1242239452f892d1bb333fc5484db387920c92496ca91117222845528abd119f19ec43f48818b6a17242e18ab5154a20e4189c8b915210c36138818101da01640008a6d153a0c3418481011232246c46588cf125a23fc09c8313110236cc53b8a6f14ea29b46a18341067e2a045428a911a3a08346a483d507a62af404e84fd01121fbc43e8a5f11ca273466d8a990eb22a5423c8cd89bab124454a4db3876e36cc19683249b67000402c818114da0c240808919119624b409b8363076e09c40768dc7150a34b669683249a8700ac0148dd491030c4c0008059030229b4186830902022464465892d026e) (ReplayFast.packedGroup 6 0x19e3538067114a2c8a033cc8f0d4e1874597862100ce2c8a449c21f13f9019e5a580ad015602a40338b1b1d92236c449841691b702ac054832d06aa2d1c58788db0b9203dc431883506fa28fc20a88e5076e0f3c4b78e4f163d3b2605680ab1d92224e44988249d93019c58d8b17058a2d2c05580a9082e1054196837d10c6294446d88e5168e25bc1ac8b13161e03dc71b48db865a294452988e511b63b245208b33106a1a5c2e08b3680cf02ac054806700ca0f5420b8415068e21441da4ec98aae3b24518882f059a214458f4ec99d921fc43868b3e9d9302b405588249d8f236c66eca5310bd323e30e886d011e022c32886570d6922660088c8f12651a9e30e886d011e022c35d86470d79187630e86a711322d2c5a7886d0cde18847438b471d862d0c66e85e50ed62c9a66ecec316861d7c66e8b3a9d8702b40558ec299bb02b40558ec711ca297c43d87d5104a3372763c0ad0156029c528885f0f2a209c5a1876b06d22c9a30ec6a7011e022c30e4ec591c2218a761c827104a1e543ea8ec190be3afe470887a9d7b2cdc2ed8b0e8c3b1b7c30e86b89d731b4c4318c659ae627fa44cc86d011e022c32886570d711a9e436869d11322d0c03280690d4e19a475c8b470ed62c9c34e889910da019403486a70cd23ae45a380ad014e1794254845b18c93aee29a85d70d9d3ae644b8e869d6f04bc30a489980ca01a434e86a70cd202b40558899104e0194034869d0d4e19a43e18b3b1c4a0194034869d0d4e19a444c886d1d0f179c41c486d80d20194743886d0d3a1a9c332486d80d20194436861d0cc93ad65898b1703d608d2759c0ad0156209443788209d631d4c5a34eaf8ebe2cea756c7d510f53aae3a58b3a9d5317b441f4ea7961e072c752c0d905e53a8e2e58ea18a6a1b3a436c6db0dbe21b441c8b469d3f0c5c74eca651d3729144b94a13948a284a74bca691a3615c2436cb2b1d0e1a4c599855110da3a5c58b4e998eb62c4a698cd3116753a5e3108e91161e3a562ea80d91a6b34d42b94e91867e2c3a66ec7dd168521b636f8e9110da212c59180ab015202340458cdd07de1052749c8350baa2c3a66ec0ab01523372748ce8700d2019433686930cd53a3e3b78b429d1b278450289769d17276c52a8a329d13153c23684430b3232842b84e87811e022c03480650c3a19ac42286bc9d0b209c3e18e1a9c1b02ac054832d06723832439c87308293a0e1be886286270c4c72d4e81912e20e273fc9d911ca39f64fe86d29cf703645874e798ee22c4a73bc21f147d39d63978b3a9ce703dc2ce4e71939a03dc47289d90b39398e73182f09cdf110c2b84e6d8faa2082735c54f0ae139a633886ce9ccf19c44278b329ccb353c18c4e63843e258a730c7d910f5397e1a78b1a9cbb0d5c41d4e5b8a9e15ca72cc59908ca128a72bc8a9104d39566698b1a9ca719ec43d49d393a61caa728cddf10c9393e16683189c9b0d2c17f4e4b8156029c1a882349c931d3c5934e47876e0ef420a8397163d39161a384189c8715644634e418aa615546494e3f825638f64b78a61124138ee3cd88609c732b0c53b809f019e035c6494e3784020c6a71ac845100138ce166882e8917167c24581289193293c4644c9999320222718c0f7063538be3a58b429c5b0b1418c4e2b8f1e1e2426f84b69c530d5c11a4e2781aa0bc26c8c0d91b2123be47780629c4b1d345a34e2390c635d441a4c7d98fa290a710c759168d387e2a78e1d81b215ca70dc74d1675386619f88349c2f10e42514c958eb22c9a463c8c7192938561db837d0829384e47289d91c2311b42cc4e0f8f36217a706ce091635382e196837d08322c8a704c3d5082d381e06c82f0936b08f412286150c2604c409a84b5095e324a1d8ca4d13690ebe1d88071075d38164318a5111ca297c6444de98a8637a2691c3a71a45380e27984ef0e5d38061a683229bff06bc32e86fc9bfb13e403b865d0fa537ee27a845e9bf337dc5fc85eb17e937de2f685f5183537d627a84629b3b36746fa8b790ec62fea6fac76f0ec22e0a6f8c0a9015a2cbc59b85eb0e0137863a58c1c9bb7376c5c3875516f1376e3ae875717fd37660338069015a1f4c4134d9d9b3a31126ebc75d152d375619d804b025936e661385e7182d36be16282c7175621445e14d9d97fe1da45c34d878e9e1d445bc4d85908a212462e8d7b8cea30c224bc5ad092e16ca50ec18f0336105228ac5210a2a2092305c86514a2239450e8a310f0e182c4174d798fee14ec4124d7787460c026b8c69b0df1357e15d84109ab716ec6cc4d41904e0a6c40e49b1945e26c269fc45b1a5f1e543974d2d8ce21b4a693c3bd119d33e6556879b155129d66888a409327000453e496583ea0c9a4a7c8e513b21662493c85f11c3342452848df8cf6233c440cce90b310f1e52289dc862732842cc421f94c2276202ccc9b10f500060768313156a000407b8a8900b20d0419f8a81150a2a441968a7714de34746a4820d07a602746ed8d2e80b702241e389011456264a02cc00101ee2a241898ab501ea22040768a9100b22af441a83d51a922a14016802b005229045238a4911b6237c4708965129e249c17b812d06fa068c192832b069a07d4540821f05521db4693841480b32a440158029106a290452488db11c22594493812d00b233e45424059906a))) (q (q (ReplayFast.packedGroup 6 0x36cc5738b2b18de229415d84171af2063c04e4f418aae3022799cf331e7f1f8c42a8c0e9e7b22ec2a288249e670d34637874d0eb20aec6068bf31e6e2e5c79988731c322d72799cb2b153619ec7998c0b035e22ec2a28f3b9be6209a79cc44f09493cde1a68f358722341a799cb2b153619bc33d86851816302445d8413072a0e4c03b85430c921bfa798c4590e5d3cbe2cb831a9be71f1c6f949a5949a2692796c8b7117222846088c0b182e1f747294f2b859a0ef41ba43e999122eb21f3c3e9012e0f9a794ca57140218f443181570da53c9e1e2868f10fd3c9607b85c70b3d3c8e1bd8855053e0962790c6610cbe01da78fc65b0cba01da78ec6790dae14042cc43eb833e0faa78dc5b71cd53c6618182ff02de03aa78bc84f10ae2f6a78acc3510a22f3265fccbf1e2700dc3994f1189e6151a787ca33105d3c360ef87309e1720ec1ab8f099b0e2fec3ae8b829b87011c6e14f0785621fe44124f05806600dc2c34f0397922f1c5e78bcd1cdf172c2a88e6e9e0309e41d64eff9a7a0bc277ec2c7058a2eaa77dc5e70b093be63a78bf49d171d3c5f94e339c663a2c73948fb949a23ea77bc43309a13bd661885f317ed3bce4178e8b0b313bc601980370b113bbe04480fd120228ac48e4ec3858e0bba71cc3df065501a6353884900d106f60888e5a80d306f45a186a700d2191c59b8df10c422d2c4278b4f1c7219ec7614e79913a20e271cc8b71645273e3ca885e837b01a46f8858d037a1d5472f8b26837b39e4034cb4b1be2019c05680a900ca01a43108b2b0cda3bbc38085b50bea2c3c5938edb0a9e11b43a78b3b015a02ac41388250f2a1ed43ea8b3f0e1a20ec0de8a5513b6167c07b875d16360d4458941bd939e294c50f8a330ae215cc4328789105e110421d81bd04c638e2777cdf10b1a02b40538ac7011e1bbc45a8b431db62c9c75584a9094e113c24143698be60da2776c7a508863bae42f8ee79bbe15c24e8ca4513a1282e5228a0a9dbb1d3c59d4edb8eaa2d0a492ca45124937c635388491be23b6c5a38b2f00ca01a42f385eb0cd937c66f88b1b16961a9c3108edd1dce2c5a774c8a110793b9e4298857167e2c7c77383830fc6381276ecedb1dba2d1a773c84f169d3b7e45b894a9dbb20fc1aa8b229be33b6c5a380671dba1afc7598df09dbb2cbc76d8b4700ce0194034866d0bce331c2d58107107e019453d8ac7011e0d2c1a880e91626161c69083690ea22cea4d7ca45135d3b6e597806500d23b7c76d8067015a02a476e8ee58ea62d0c45d8b229dc7290452a8a5310be1e544134ee190ae2c7a76fc8490d4d25e64cb89789dbb1c0464ac5e919293b6e3368ed98e9a1d6459d8b270bca395a76bc0d90af13b561a684188d4f1a9c76a4e5f815a029c563808f094e12a4226848290e7342c43d46a790e61a9c41c4e47815602a41db8e471cbe105a723c0ab0152391a673cce714693a862df8ea08d4f3b5c4548b430d4e3aaa76bc067015a21cc054806500d219a438086a71dae3b5676a8b469daf2cec45a8e2e9dab1a9c70d4e598faa21f2353c067015a21cc054806500d21a9c33487011cb23b3e5a38eb391722c8a72cc06500d21a9c439866b1caf0da464a4d1390aa2cfa353c6a71d66344c7584369815a029c1b44a2d945e28b2689ce13168621cc0328069107221bc45586650e5e116c72c46a79a26211c3534a7594ea15c2689c87300ce02b4054806500d21f0c7098b471cae344c3324e57915e1c02709c7c3015a02ac72b4d138eb21cbc22d8b2690e7019c43986bf0dde384c5978df10bd23b3a4eac9d51a260bc2759ceb316853aee3ee846d1d5b220443d4e859d1a0c62709ce85168e01a403288730be219ac2fa8b27161e2cac59985570dde16d43108ead169e1a147098b1719aa2c8a709c0d91cb6384c4e64ead90e63a145a3806900ca17c4422866a99ab02ac054835519a93a1643986ef00ca01a4742866b13b3276446d4cb5863232d418b48ff91fe0222742c8731c1b17bc64a4d319c1a2c8a439cb3300ca01a43328669166e16d43108873168e17cc2f38b27165e155c3388d311d0a16d4236859913c228145348eb31d5a2d3a742c6710aae2d0c29a86cf140229144ee8e109a6317cc59388971a622d0c73cc5f31cb31d545934d31815a02ac3a78d3090e721cc501c845169d276605680ab1d0921ce587857b166e16d4310867513b217945938873148a290c70c8b171cf2280c5028a691cb139e60548ebb16862c8c45883a311a639e272cc67510f61f547598ed290e702b405580a90c4228045328ebb10f621fc5a187d5076e2c8c458887293b32cdc33a8831161e16d459785fd0aae121472c8a45140229944ec4e59815a029c4ee8e5893b3233c33a887b0522155c561809f0da61b3c0d28271011223f447d8a4f149a26dc4df8ed5148228fc52a8a6113d62764309859909b2109429b8e6109713b5659186cf119e0edc43d80ab0152386458b83a3082a22c44048b429da71dac5a1487390e6208a768cdc90da53b3e7108b269d9b28145014ecb8f32217a764c1cb0e6532ee65d878890db115439746a7811e02343ff461d8f2a2082033c6a7111218743538067168e21b4047808b107217c442786b49c9f155c7394c8f8f2a1cc24b7c8a1015602a41ea834f082d23961c1886280cf019c46dc7531685) (ReplayFast.packedGroup 6 0x111a225c02f089514de0528536809b00a402640dd8056037278bc35511953c561a98f3499ab22b466a4f11815a3c42690c0491a4137ee01b8dfa9beb00dc6fa44838092120a23fc04908fd1206024848088fb012423e454d815a15322a3c0ad0a8d152e056854a8a9302b42a440e9806603a2075c03301d50afe05582be857b02ac15e42c381560b0a0d8c0a90361013e021804e80a3010c02841b3815206ca085c04502150436022810c821f0114087445f806e117a160c0ab0581084e0238212842b011c10a4211808e0842231c03708c5118601b846083e700d40f941f1806a07c20f7c03503dd33760548cdc9def13ac77b4ce79e2e3c52462c7050e1e1c4400881db118a29344a04ce18b9239ca521c7bf0e6128ce3428ce119ce22124b9c5fb0df125b652a8a3319c123f679f8f2d12da0f245d883cf182e2b9c59583cb079a02741db8f3b181614f46be8c131f3e3ddc1fc835316ba2e5c16288fd12e62914532887c92e725cc5218319106a03dc2da8c070d361c0247ec2bb11f93dde5738b2b12da0f2c1e6809d05763ddc5958a9b0e9a3dbc6f98c0c9f3f25b41e48f8d97620ce45ae4f77872a06bc20c4f3b9e7e3cb479d832d06b2304c5ae85db106a290c5228a6512da0f3c60b83b71f1a21f279dcf3f1e5a25b41e48bb1079e305c1db8f9f18263e3443e8a65148a290c79d8c0d1eee3e9a7c6cc13057625b41e78f8c9f3f3cb441d4f9d8a4e14644124f6f903e146c4134f3f9f3a35f4796c96d07922ec41e78c1715ce2cac1e583cd013a0edc7968c131ede30347bb8c6f1e6622ec6058c130a763cfc5328a4514863e9a7b7cf2d1e753cfe43e88cf10fe1f543f18c070cde19d460784791812132c2944f3b8e9a304a796c96d07f60f245d883cf182e0edc45b8c110fba21f45328a4512e61d2c6068f35172e3de41628ea9180e2d74791c331194925b64b68bf30eaa1d646088c131cfb0d646714a23945e288a529ca531069297e52285b5148620d24eecdbb106925b65958a9b12da27741ca839300ee35f46098c6f0e9a0aec2a08f3b181927764b689dd17622cac54d8d7d182631bc3a682bb181a10547bb8b5d1e5a302c2ed883510a2290c73e8c1692db27745d88a5f1e7e2cac54d8f6f182631bc3a688a5116222ec4068c0d182e30546058f771e460df41c8839507262e5c03b82c508b21cdc0e582ef12da265c52e8a4b14d6218c41a86c110f53c8e7b78c130e9a303452f8c6f101a2b9c5958a9b0e5e1cc4227845903d2077c012807702823c8a7abc1e90469297e52f8f5717e62cac54d87550eb21d3c6088c13181a0aec40f83591be60e542084f5794be2cac54d8d7d18263d5c1ca839300ee31bc15d8fa89eaf297c6be8c131eae0aec6374f5794be1044196835918262d744288c1718de3cf47ab8c0a9ed7347c7294a5f94be0aec6088f9f182e31bc7b58c1294bf3dbc6098a5f1e653dde19683331eed297e7b78c1316562a6c52f839507263ea403b4967948a259a7d4cb2b153631bc3a68541181a37cc4104fa18d0a302252fcfa1182e3dbc6098c6f116222ec60a8c0b14be0cb45ae8f578bb620d45218e7d948a29947ab4a5f9816103c0d188571eae302452f8b5d0cea189c53085db1cf9287e52a8a1e9f433dbc60988a518dd3dbe4508c17116e30447b5c8ad182a22e47b78c0a9e7f3cfc15d8f6a9ef31d545f94f3f9e7e1f547d0839516562a6c1c980771ef23dae60888511ed53e8679f841106b2304c4288f8d982e23f63ea8c6f0fc61d3440f8c0f0f6a3032478cf910fd2022447e8a4f11e23e343d187a100c53cfe7d08c11114a3cfc60b4fa7906a176c5ae4fa5889e10da7d1c4590e6d294e5298a409f433dac7cfc80311423e766378c129f37155c6034f998a861bfa7cbc0cd024d3e563dc87bb00ed23ee47d80889f2709d412c4f918c7a3e3e1c588629f1b218442f838b071218ec031428f85220a3c18b4f8b878a3e26340887e9f0f03541c582f09f0b057417848f780c627e447b4f838d0a3e062ab85989eff1e644304f7d8c4e30227bdc6f7104d3de640f84f310493dde79a8b969eeb064c20b4f73858a03dc198831b1d1a16827b8cd7313b53dbe42b88551812303c33a86271edb39844708eca9ed71f7460b4f698fba30427b3c1af08293d963828c0c9193232400849a1947a26827b1c0cb05e13d864e0899f949e267a7afc62710bd3d7607b8b5c9eb733a47394a5394aa294c4304f5989da1f427abc85710aa30246078f558cea3d4e3f1887a9ea311dc2d74f4f8bb604aa7a6c44f0e5d3d2e0fa82329e8b11dc2d54f2d8a8a06bc79d4cdd831a05840d949dd869a3374609883b1e96301c1a68db319ba304c4288c171e8a03b445c8f2d1816299433d8a4513ba167442b8f409e970d3466e8c131e933aa45f9875519c630427a3c74b1821210645c88409e8b16d41a6883e9e6f30443a58c0c99bb0d34191820b041a36cc66e8f371e87301c2e48b5c9e6f16d45738b2b153604240838b5d013a00942ed847b181635e634d85aa99bb3ccc6bc8c0715ce2cac1a68323041a36cc084809d1536082c083802508f62d74637874d057614ec6068f37089e2e5c21b849f1c32148428a84c70bd2290441088b11812302c52a8795182a189c66e44c9899210da6bccd791e671d645f94d799e66305c1a68323041a)) (q (ReplayFast.packedGroup 6 0x271476685731fbf1c2438586150da602c40a780d9118e04cc7eec93303513f6e16385510c46075443f887b07820efc7e4833b1fb228044ff89d1078e25844e285730b321c2438586150162143c6404fd98aa2188c36786d304e223d449b81a9029a055430a857313a227b27e4c87f1fb228044ff8967138a3f247614fd990fe0efc1e082c70d9e1b4c13881a318fe104c4db837d1a463b0c26b8963132e257c30987090e0e12e238cc7191faf2dd47eac76717a13f2e4c88c7e8e333f2c7e88fd517022e2c5c18b7b16e22df45bf82c70aae188c7eb871914c93f5e3118a83162621ec3ea875f170e3f5c500871993a2258438c85709faf1b3c369852b0346207420983a71b993f5619e8fd38ece2e7a7e8c835148228fc5248d111136271410f8d091d9a21fc43d83c1077e3f4c1638ceb1fa22e045c18b7b16222b345be8b7f0aae166431186130b3a271c28785710ae6107c057870b19013f4e5cb8b9d15a22c545cd8b990c4615442cc85730da618542ce850f02aa02c40888c7f121e03727e8c835147e342443f83bf078221ec5248ecd043e29044e282c70ece303457a8b39186e307461585570b32188c4e386130a1e1b3c216878309b231fc4db84b89f9f155c2ce4fcb9f963f365bb833d17253f2e41a8a41147e226c4e28d0910fe2f7c5bb8b9317ca2f9c5f08be30a9e0b1c0ea82ef0c463f261b186149f8f3f1c7e48c290d0a306a7e4c6750cf630627e3cc41184e19c461a4d859b0a30f27e2c2cd062d3f0e61e862718613f0635786b100393efe28c8523094d318e41a8c630ece2e042e08b7c9f7b14cc2978c989f77039c1d083009f7303dc2d04fb79f6e2dcc1a08b549f6f0ce419b8b509f6b2eec3cd8bb89f672e042eb8b789f6331043138c349f5f312c3b38b8c9f5b37cc03b845d0e693eae14f82a303913ea6037806b0cd23bc27d3c049008a16ba7cfcb691eef1d545ad4f3f96ae2bfc5aa4f3b9872189c6164f359e1e2f12789c3bd17593c3e57f8bac9d13314c3cd8c4a96172bfc5de8e6117752c1e3eb878695c72b8c626879b18892c0e01a8f1295ff0ef443f4afb812e1aea35bc03500660c0a359c6b701321aca57bc19d02192bce746831a95d72bac577caef0bae17745b14aef97f2176c5ad4aeb987a2dac2ec8c00955f2b1c5574ae78fae30e2571c7990f4a310a56fcc370bb62d9256dcc370c4e30aa56bcb6101ee2ed2565cc190c4e306a563cac7183617245b14a5594aa2b2c42f4ad38b0e05c42c14acf820e0c92565c86107062e743138b9a958f17042ed8b5e958b27ac3138a369577239442f87a5173d2abe61e8c230b862daa53dcb9d173217045d24a7387061e945378c7b10c116562ca831a94df07546654a6186060c0413e81f094ab217c5e786271799293e2dc8e88804b2acc0124a4d953e2932522ca9b148928f65498a3c94772a2c51d4a39957628e251bcaa7146d28d655b8a3494632afc5184a2f955e28ba515ca971455286e5438a1a940b29fc50249f9955627e24f9ca8313e527be54789ee93d72a8c4f5409d94f602724f4ca7b13d1279653c89e4808700c4021403994e200e24cac0271329013e018804e80a300c4028404d814200ec026409d94e6027200ec01d0139006e00d809c8033006404e402595fe0092526caeb004929165738024947b2b7c0124a3b95ae009251ccb07004928de5798024946b2c0c0124a3196160092517cafb004928ae571802494372b4c0124a05959600924fccaf7004927ce567802493df2b6c01249eb95de00924f4cac70049279656280248127024c012409181220092024c0490049011e02380248087010c0124039807200924caca6f0049025604a8024808b01140124063932a018a008c9950021247e4ca891e91db26544764915932a2452044c9f9011123564fc88d491eb28ac47a48d79456235a468ca2b11a124f651e893c919b28f446649e1947a286a4e5ca3d13c9251651e8944923728f448d4911947a2442475ca3d11d5272652789f2936f293c4db4953949e254a4a1ca4f1285243e527890e92b729344ad4951949a254248bca4d122d25865228960885f29142174907948a241a4e3ca551e1d242652a89088183295406049c594aa27aa4c1ca551305257e530895e932f29844f4426f932e09ba481c997120524064cb89009313265c4c44929932e24a249dca05127523e650288f8937b28144f7499b940a2782289ca2f0a250a4e5178292921728bc48541c1945e0702417ca3b105d266651c882e92c328d4417495f946220ba4aeca37105d15864e4856092b727142b0493f9396158249ec9c70ac1144e4de8512885f2664217493b933610ba149c961052524e64af829284df2574137490b92b609ba0e0c93d0381242649c81c0920f24ec0e04903927e0702060c9070181240648580c091f3242406040899206022247ac9010111018e47c806291e723cc03148d791ea018a008c8d70021235646a801091a3234400848cd919a0042796c7530eb62e1c0f587591b8a2ffa641c03f1905231601688c49cbf17cc72f4dd9815637626e0c70d1b8137fe4598dfe80070ccc00140ff807a03fa0d4c0a3035106ae05181aa81bf00ac06f41d9805a07620edc02d03b5040601e810081fb00f407e4207807e081a239c04108e511260178448998b00bc6624447805e) (ReplayFast.packedGroup 6 0xb1c2a78623106a290451f8a491a22271c10f8fdf9d9a166480686ce9fa731847e98b7b1812301c5cb8fdf18253f4e7e98c2316fa2a745968ae918322e6460d833d03aa15447f54fd38a9e245c7e9901996e21d9c5d24fd38a9e3f4c807caa115da2cc45bf8c311fe7075419e8feb906a3fac5204fd3858e153c3118ff317121c144af899913fa28fc4cd89bd0da6318c70c859d0c2a0ccc4464917970230f45ce833d1fa507066db900f181a2aa45c18af5186e2e7c60e8c2b0c460b1c2a781c11a2227144e385730ae2184c21680d309b6245c2cc821f13fa1b3c27f9018a03b112480dc0111345245e311857109b615cc069842d15ea2aa428390188383153c163862316722bd455489db13fe16642ce86cf0da614040bd901b12be26644ae89cd137a15cc2b8861301b2034c20e848709c211244ce8917076223ec46380fd097207f40e682410381406e31186cf0a022bd45548429201a27344cb86150c2604d426c90198e221c347f6500d885215cc2b880d3090e1384806500f876e403c5bd8c09180e2e5c2ab82c70e0a271c4b88bdf07aa2ec480bc32f1945403e8078c191732306c2a882c72027188c80989cd202b1c144af50138ae603645af500fa01e40464228c32a01f3ebc8078845174d403e311854f058e3fcc38289991a36153c2b98ff181b22d427d7c845187d3c0e7d78f029f930b1c4e34f039f8e2f3c5e48bdb151a2b645e88b91179a2f2c31185b710fe3c0c2a88a651a2227141e38f1b1cb6185421f80db01a63f227d7cfc71fe2305c6068c09180e2e5c43f85571f5d3fee7fd8a649fe33f1c7f88c1d184e30645cc887f0aa23eba7f8c54f1fe230d46148c2b15422bb45988b7f173621fc2db81d514c63fac19d8b609fe3153c7f88aa915ea30dc5cf8c4b0c4616dc163887f14ca298c53489d1078e25844e28ecd0ae2396c2cc84290c261b3c26d848701a640327f8d0011fe2402e3a88b709fe33fc443f8c411fe62e327f8c54f1f5f3fc453147198e323ebc4228c1517b230cc61f8ba7184a2e2c62486710b6e3fca7e5c997197226d43c44faf9f8e3ebc5e78bc917b62a3456c8b1d17a22e445e68bcb0c4615442db8f031a2227142b88e5b0c2a184c21f80db01a63f244cd821f14d227f443f887b0da605f428582911f9604da7e4c59d0e0a06044e38137059223344974f0397922f3c2db8bcd0aa2188c58e8ad913b627fc53185990b3a1b3c369887f10f614040bd829111b223d44e189311f9218544f689d11e0615c424284450fba14da7e4c17b016e053409b459b826204cc4ed89ff0d9e1b4c0d184d909fe06a44468933126a166c2098417076223ec64b842506fa0aa425c82430f3e242a7d7cfaf16e21d445cf4d8981da2e3c6c48b929f5f0b1c7e38faf182e30346058c07182a2f7c7e485c316b93f2660485571f92271c3839007908e303a7e4cc090aae276c531859d15fe03b46c48bb09f5f0b1c7e38faf15522bd459c8c371896307461586230aae16dc7e48d11138a271c2b88e5b0c2a184c21180d901a604cc26d900b200e4036224899d0e22231a805c99b043e29a44fe887f20130efc7ec50078b32167428384870d9e27f4684887f15fe0efc7774fef923623fa7e4ca6315fe2ee467f8be69f5f0b1c7e38fef0aa23f245c68faf17022df42db855113b64016531859d15fe03b45b98d8916ed3f267e490011836400e2e78b5ea00316f42db8b629fff1c147fecaff1ff3271c5314fc98aa23f1c7e48ff318822f947f889db14c6167457f80ed1b122eda7f9c551058e188c7f989db13fe167436786d3132605ec7fc832f0676223430a89ed1ff71c144b0488d82f604c409a81a9111a03f27fcc705014a07542a882c712c2266441789ed1a36238c30a86131cb63b0c09884d901b20dfc7fbc1a91feb235c49b4ff38aa23fc27e4c1d50aa22a7c6138c25165e2cb45748c1b0c462f847f889ff14c62bfc43f8bb307820efc1a78fd906763f227f8c2c71f5d3fbe7e38c3518522dfc60c8ddd17c6153c0ea85b716622bb45508feb14c62bfc67f8bb49fd70b1c688889b138e0bcc76187090e16036c069837f118e23bc7f3c6351faf11142b847198e323f465c48cdf8ea2311a38cc71918c23f447eb8cdf181a2dec6048c07172e3f7e19e85571fa70b1c7ef4cdf99be3f4c5b84cdf858e3f9c2a88feb19be2e0461b833d1fbf20d47d78a4099bf154416386231fbe2aa45c18af5067a20d45208a3f149234444e289c7043e3b34388870d0e1e396c2b8861319be1b3c06984e11fdb12e446689b89fbf1d9c7ef4feb983a3fa63b38b7c9fa31c647ed8fd1179e2f343388bca9fa33f447f24fe798561d9c5bf4fe5973a3f8e5cd867117313f461638fd11482318c19e8fdf908a2e2a7edcc0b181219c46034fd19fa215444e38705186e19c460e4fd1985630642a78faf8e0a271a38ccc611f8e3ebc38c8c13156a30f45c48b01188e30c45eb8c5b18462e943118551058e3f445328a6314d227444b089c51d9a3f7c72d4fd197ae2fb4163862303aa2d145808b47156e2ad47ed832d16d603641798d151cb51c667eb8faf1f8e318438c832d1fa13f865648b0d16c63f645b04faf9f5e317238ccc610e32304c55a8ab7168e30f45c48b01168a311c6188bd718b6308c5d286230aa20b1c5f68fdb14ca298c53489d112c2)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc5be8ffb14ca2f8474d82c719fe2ecc1de901688ff11fc5f18847185a3d4c5328a13166540be1de831896672dfc4188b331b8208043ae8bb51dea40b61a7884296672ccc418846508da2fdc77a902e88ff0b1c2ab847f108e2e14149c70d05253fce531887a88ff3fcc23f50219ce62ef27f9c70d1fe511fe81990210f861cbc22d845508fe1d7481650338aae368c53283c70b321194236902ca063116c3de872ea05b40b42f98369205f116c02784a4a05b211c5fe4ff38aae0b1c2b18ef3138e257c4cc89db13fe298c4b189bd0b3a21fc43d89931fe6072c3f190190fba40864238c4ca0331f0c3984c6383823f1c6318c33187e2e9c62d8c251716317c2ab82c7067a170441a8a41147e271c684901898c7318c5b88ba520421db45d150218f861cbc22d87711729318e6318c5d184e408461a502b88b63012810c557058e2e3419e8c410b8220d452089c70e1a4082631cc631846408e3ad8b7c9ff721ec4238c6b8fc6307a631cfc71ff6318c423870d1709318e7e38ffb18c629946dd9023187a0cf441a876d18d637b461d502394ca36ec811833d0b8220d2811c70d1ffd3f9622a843698c73f944e2889b18c6408c423870d1859408e19e8ceb10fe0efc1e0887b105240645788b35108e30e438987150f061fa430d88ff026a233280cc33d10f620a42e08835147e087c807c7430b313fee1638ffb17022e245bf85c10aae3bcc4e38a630e7a21ea7fdc2c71fca271c2ab8c291862170419e8835147e34247f4c87b108e1f8c6164fe594c61d6c631cffb10f507067e381c118922e7c6258c1d18560b1c2ab8c6314ca25844238d898e1a310a631c87b108e07de3f18c4283830d7c0e085631f8e07dc6c48c33187e2e9c62d8ab9184a2e2c62f85570b82318c0ea900e9b1336247f48c229b1340647e38d8920463f92814c3c1077e3262811c2c70aae257c51f902318ba318c5c65023a046409e3a68b88a0470b1c2ab89c714c621ec4af8a3f18c63fee3f18ffe98c70cf46314d899b123f1c38390211ff6407e4238c2c9ff71c1c7fd9013908e2e12807ca41147e292444d89c5043e342476685990b3a3fcc43f4ffb8e0e3ffc19e85c118c6342c7fd4fff908e313a7fdc1d50e0e20a42b1884710fe313c556833d18c6290451f8a491136271410f8ecd0b323fcc2ce4d89858e2e046148c3d0aae0cf46318847148230e438389c683ef158c7e381f7184e30945be8a9d165a2ba460c8b99183607541638847183e1c1c7a98a6514d2259c74d89611d9a157c2ae8d8917660ef4197831706323b0c17981f907020dfc46688c711e6243431280df022204543694d8999fe2f820fbc56303ee30d45508aed16fe2e6c61981d5058e211c61687071ea629944b38e9b12c215642ad82a9176a0ef4197831706323b0c17981f901ee0e0406f88d112250aa667f8be283ef155c0fb85b5055230fc5d38c5f0b860b1c38c8fff17810aa61548b9d0b862d4a154c5b50aae0aa42e18b6f058e1c647fd8a651b1225827fdc87f10f61f8c8094719907a0d3c5ac42a9858e31044238c390e0e0a4e4e38a631ea507de2ab871903ee0edc1498ba718be0b1c1544293876e155c8078ba916e2233c7fd8a6514c6299c53483c712c2271476685990b3a0b4c16682d5171e407c30986cf0c2a13640988292a03f18a43128293972603b458a8ad1150a211c1a78ba1107a0c9c5a985f303ea03d45ca846908d6233447f88f305561fac1218292a01f0edc2ab82c70e0a271c531887f200b1d445c64d898e0e40920fbc55703ee2ea45d38ffb200a233c53283c712c216741668d88a00b0ef45c78b93069e211c5d08f5314ca0f1c2ce80ed06493fee3838939908e2e822cdc135192507de2ab82c703ee2e343828999138e266c80241f7858e155c2cd901f03ee317c154cffb119d07de1638557201e257c4cc89c712c23bcc4fe899b137a25c4531898500823c0c36786d30b3a1854309887f0a0213640d1817b17e2264c0988135084a40844da837306fa0dfc209841511de0cb41a782a911f6231c5e1828f03ee24e280fc2c70aae158c382895f1332271c4fe89631336298c781859d10fe408a807c70720421c1c2ab88cf14ca0f1c80f870719fe4094739900ea04b211c5b3459b83aa0b1c2ab85630e0a257c4cc89c712ba3bcc4fe8963133626f453180411e0616744c98ff317e2408c78181d5058e155c30a86130da60d8c17a8ec302220cb4197859aa0472fc44c981d5058e155c314862519fe2f0c1978e7301f23b0c17980df06fe24444794ff3830e3c0c02083bf10f6143c47a88fb122624dc81186150da604c47f95023858e18a431288ef06fe0bd476180af0676037a810c84718a5407e4238be8a0270ef4807c84717753fce1b181a906763b0a781c0a501461b5a38ccc41187e2e741638be5108e30e438389c71de6298c38c8aff176d1c661a7883d0be611b45fc41c18e320edc78181c1108a2f627d7c32d1079245e06c8b56838307047ed90131f5e318448b4fe5a03e2dfa48bcfe5122e30a460c854f201d245e2a889170ce2308c5be8a9d165a2ba47f95013986e30743388c2a9f5f3f941638db71f5e306460d855120253ebe7d786712021407e3b38c309fa72ccc00e8019003627aa0e0c1c118c23f4c6068c4715522e0c57a8c37173e30746158feb867a) (ReplayFast.packedGroup 6 0x111409a84ff1fd909be1378db720c9426e3878711190142563ad8b809ff71c544648c7f077e1fac43e4db799be09bc6058c290aa22e0461f8c41058e40947fd8b6301b236dc84a896312be211c3868c38a12b15441638847187242542b989cd21331c344af50978fb2322284ac2c705e20e0434586890c56181459a8aa515e20b1c17981d1192e211c63f8c39077e090c3f5837910fa424e4c48a6aa04b0cec5b150138fba30ea7fdcc3f058e3fea137c2c719be07041378abd16122d345c68c5f182e30d42a886232026317419e85cd106a29045248d11113627144e38ecd1c3a15cc2b8908f01b6034c21190250cee211c629871511a2231c49b909311dd3b2621c8ec8a04b108c30986cf09b613fc47783b1118e1c5425c5013982e188c2a88b8d169a2c2455e82c72026312c5b785cf0676036468b8e1d204a072c4eb866f125220e42f68c05009604a40768733197e10c42d950258c46154416385cf1a2e38740e681d1139a34444cb895f13fe185430986cf026204d421684d91925404e16381d5203e2dba137ccdf0382404c812826ea12713840ff50918c7218d464b508f867a40e61639038a04b1d6c80948998ece3032137c26f182a30cc33a889910fe40945b648998c46154453289d11c3a2db2137c26f113219d461888390bda42363ae8bf6a117108c2244fe9839a0744720489991323fa27f0cd150af1226643f8899182640945b5489990f621fc1df83c1058e22642a88623204a41fc2da8fe1108e28044ff8b6712c22714844c7830c2540963118551058e0cec06c8e1d139a275c4cb88e30c2a0d8c178501f8676345e06c8d171c39226657f82ab97be33fc5d8426f94c6271453282c71132304c55a8b01168a30c42a886230cea258430a8613026204d40998fff085a298c4e28a6b136a1c5425784b30efa232446388ef18fe0dfc0e882ab04dd226653288990cea30245988aed1542259c49289d1058e20e441d85b50bda0cb45b08bf701b20bcc1788dd5039a07441c086c51c3a15e4843844111dd226644c8c09203e2cc45768aa114d23b345328967058e20e42da85ed16c22fdc19d80d905e60bc40e681d1070240944778293210f154c2aa88c6a04b18d429850078ed22fda44cca6513a2226480385510c463874812507f8e3240dc5aa4899a0fe17b46ee8898a10b3a8c5b4489994ca274483f85b514c60b1c8368a691d9a27144b38ccf210a154431189610c2a38743698715026204d40998ac9113206a2842c75d17e541fe163883d20fe420e2a88292a0ff41fc5ef50818a6a1764367507f869e40dc5d85013a0262e2a83ecdbb1c322d42809cb7f0cea2dec2a8907d202538762e78e1ca0fb0b1c149507b8cde03b46635079a0da271c83bc55f119941d61a78b8f204f0ef4804c2011f89337e80481c119be2e0c743902699bf40240e0875b1d0e337a839c76720e31dc45fd506f8eb630c2836c71320d715744e341ff83521b620fdc1ff03f63202834cc5d20cf1d6c5c650659702415e3ad8c3ca01340240e0905720c72e2c830c75b18b5417e5b890598eb62e9282bd05717122d1c55b905920bb1d74600505988b6179482c505b8c4a14c282cc5831e421f3c39750578eb61d4c3ac8b871bda2de2298c5310d9d41560e58730a0a71ccc397827f03dd410e7018546a0730dfc0e882eea0133a1c0e04fd98abe15740998c80890f2f741a78bae88ff2584309861505261c3c26c84ff026212e41d888ee83833f1c0e0871708fe121c60a8c33187e2e9c5828b49157230945c58c5f0a9e188c2db82c71fbe21fc57f83c1077e2f045f78cff18b60cf441a8a4114923444766857301b23f627efc5b70a9e299453489d1078e3f7c4b04feb95fe223681c8bc0890f1c5c7e3848718c2223462e8c41157a2c245c68c27182e30d47f58ba8911b121c6308fc7111a301c6118b7d165a2ba460c8b9918361544311833d106a290451f8a491a2227146848ecd0ae6185443f80d902664022446c48718c23f1c4239043172e2dc45ce8ba517362e842a786231ea629945318a69078e36ec4e28ecd0b3a20d430a86d306820cdc44650439f8e121c4239043058e155c1498b850eb6313a828c33d1069253e4a78a3ea09f3b3436744879f8e121c6208c27182e30d45d485b70c46153c163884718a61c344e3895f13b627fc4e6859d0da615cc0888b6ea08326144f689b506e5121e7e38487180e30645cc8551058e211c1498c1e922b1f746e58ea2890f1c5c7e3884720822e845cb8b9d1736153c2db8623209a29945318a6913a20f1c4e28ecd0ae615c42cc859d0c26185436786d3015e10742578131090e044422480dd122a268a826caff20972e3c824ccff1725411e2ab8292a083211c7e39041208541165db8cff17c9410e1638c09185a153c1495041858e211c7e3855705262e1481b8bbb19fe2fa281fc8931d4140f6674887a98c7188c2b9447f83823f1c631847f174e2e2c62f903ba07240dc5e0503999fe2fba81bcaff077a0cbc100903488ff3f1c23f8c27186a2ea46db82c70aae211c629870d1de611b46778c04a06738cc5b7447f9f8e11fc5cd9033173140d674e8fc4a067155c5c98847174233fc5c79019859a0a4a23fcfc7058e11fc6148c1b0aae3fea80bc1cb20313fee4238293187111fe6db847e96670ef4651447f9f8e)) (q (ReplayFast.packedGroup 6 0x296c7668a5712ce27443008d3320fa43d45888acd11ea31fc498813901b60bd42b981b721cd43d64e8907d10fe19fc340887d0516259c30082c721ea0cec5868ac921fd441606d82f4a1ff23d463f893121fd43d64e8907d10fe1a0443e828b12ce0b1c761909f20720bc40e680d921e9440633f86810c6e239452b8dbb22022e2486e90c2a203180488085cd0b9e2daa881c2c7213e0bc40698138a20318dc4728a5712ce274416383831a66411419e8b01168a31fc4c8907d21ff04e406d82f50ae60734873507d8aaa034c2b950458c6e239452b89d11a66296c7668a511a1236ec4b382c70706430c761909f20720bc45808b45039a034c862471983820ef483e871920893fc667f8bb69b5b1a346d648818d1a22046a14719877e0ef41e08601070618dc4728a5714a2296c4e8892512ce33d46848ecd21fe2dcc7f8848f0b6a173c38c448f96ee2dcc1a78acd15022c4441882c70f4e23ec63f88ff12f6264448d834301b2387417a85791cb615548738b7d020206dc1bb81391d52069c5bc86d9091e04927f8c2c71fe20bc287fd0ff06762d6487f833b077a33fc5aa50ff8c6e239452d8ecd14a2342452b896713a20efc1de83c1058e0e0c6678ec3213e40e417881cd01a6036487a90fd8b6a43ee38c8b54a1eb2c3456490c4a0fb43d45c08b890c6e1734472907d14ad43e63ac8b78a1eb43d482b50f7867a0b1c1c18a41147e35cc44d898311ca21848478ec3213e0bc427481cd01a615ac47788f3119a257c49589510e2604e41248376a1eb43bc879c33d21e30cec5b545058da621ec36781a30a0a104c20b88fb04f224cc1da814b035143be31b88e514ae36ec4b382c707060bc406c90c316d5431621e87a78cfe431221ec8fb087a31fa0e0c1c10f4e21245d350ed8e0e2e82875c7dd174543961de904a887b23bc21e88c8a19b09941bb50cb8e161c2446450918cf642a23d3c1c10f4e212461f501f8fc630e27f5cc3b0fb230e23d3c1c10f4e43945c58c5f16da2fbc8658c5b01b20cec55c8b49160a0b1c30090cd05e2258c4b58cf51a12346c80f81cd03a23fac340867f212231fc1df8373051621f2848d0911c3a439e2a985551191407e06c82c7067618048658c5b219a0bc44b58dd312c6342467a85cf16922c14873837506e6233c43f887d030a0a2c612866f0cfe31fc4c8901f1baa049c60180ed0bda16b280fc185034e1b1409c8555203d434605b8100a19b036419d85cf070243348738cff17824344612867b0a9e3d6c46750d183aa31240e58ab916922c1441c85ed18064344875887d14ca27442ba84390e6543ae3ee87e318ae1b2462850d1858e154c2aa8fe921a218d422089cd0af143563ee9035840240d443e50cd8676036416382f312d6346c4b18d0919160dfc1c085cf15722d2458290e710fe21f4340867f19fe2f0418c8317051e03bc0fc88fb18fe23fc46688ef212210f2865c0d90676173c55c8b49160a0b1c3008e19148228fc44d8d09213e40e417981cd21aa43341e083bf10f2350c86550e9838e095a6a5c97114c60c6443f80ed1a9543466458cf51a120c5c43f887d1f1607e433f90d0a1cf0ef467f8bc0a1cb21240e050e38a9e309a870c2f30e0e362a86fc7711809437619f8b50a1b7110c2ba50d98fba315286bc28b1931432e2e688351482344486550d58b9a20d451f8d0910fe19fc340887d1482226c84f89831a22073401682c721aa074401690910fde31fa86ad0c721a2154c2b890d38846271a868c8d1119a24c447f813905160de2867c8fb18fe23bc84884450af143362e688351482226c84f8a3f1a12344443d887d0d0219fc1df90cb91f623fc63f88ef212210f486388cca19342cc17950c78aaa034c69a443d8aa610f42b84fef86320a3c7f780fea18b09c436750c38b9a20d2860d0ad049142fe67f8a8aa17b1f745f550bb8e0e307a85cc34f16a942de2218578a16b036453f50b381b22d6283fc5b520fd42c67818ff70da542be3b18be6a15b154c855c71312c142a62a7859ca14f2e0c852c74b170d428e07b8b50a143153c4b0509f858e0e0406d82f08f4f07043d3884920c542760c98414a0b3007400c8046a0770bc40a783749fdb1e2426f878e9b6f26444a9824906ee337e058813892731d6c5bd490b92ce36ec1788835019616d42c247a78382212460a8c5f0f4e19ec7438c248f4f40ec5c5437185163682137c33b16b9074e3b18c108383070466f826f17522dc45d39059173a2e5c1b88b97173a2e6c31185510cea074c5cf87a7173a2e6c33a8f5312711e9e5328a6913a23b342b8843910721cbc2f687c3172a3a8c5d141d38c46154433a8b1515a2074c2b989cd1a22265c68489ff0c2a184c7a9887f10f61b3c099850b077e0db426c88d912be26ec38484b886e3173c5a941d38c46154433a8b1515a22a146db82cd171e074c43f836d172618541a789ed107a27442f6857108862e520e9c2d505a6188c2a88a6514c6299c53489d1138a3b342b886150c261b3c21f844508860dc4098836709fe231c4df88ef0a6e074c3d382ad121536de31185510cea2c545688a851b6e21fc57f887b07820efc5c78b93069e20f42f68b53172a033c2218571139a265c4af86130e121c2c2858c809b6f188c2a88a6514c629a44e88961138a3b342b887090e161c1c30a86130d9e) (ReplayFast.packedGroup 6 0x299e0e882f48d9b032c365c21b05e9144e1de8aef0d9a16d42898b21205a2c62289caef0d9a16d41df83bd0782180416383830d96259c6678ec320720bc40e680cb14ce3e1c2e185d9023e033489785850c42239452c8a5114b6288c67a8d091d9a36d425686d510f609c42894db595ba2b54570834f1b25299e2da83bd21f51b2e300898514ae299488988e512c625ac31086c10d96374c53385c31b6a434401e803b15ca2ba409180cb1df536d601580290002048a533ca7d15924342366c3bd0d9a2c8467f8b188d9b0ef430091091b6a087456e8cff15a908761c182c712ce0bc40668f871d86073481c8ccf077e0f0410e8a5914a2296c5118cf51a123b34256887b0d9a443c477837712a2449447d46cd90f60efc1e082c7070618ec3d3851398fe1f8c6db44ad877e0f0416383830cfe21e447f8c7f119a325c6db84ad0f421c4c3c3421d87060b1c4b382f1019a3e1c53790391d86333c1df83bd07822394430863b221e23bc47b911911f6289c33f821d06ee2624535887b11e21f7c3d8421d92ce333c7c3863b11de23ec33f895111ae24740e68925225a09244b088f10f021564213887b0202299c28986cd043a04aa897cbb117be301c5f9834f1d5136d64b38383058e0bc41de86011b6a296c7668ac9225e18f40aa86d30cf62d7487d91338bce2d7a897cdb514b63b345288d0919ea259c81c82c7199e0efc1e0912f226319fc3d382710c763fdc36b512f8706259c76181cd058e0bc481c88f518fe244c6db80df016a1c344b04db58706259c76181cd058e0bc481c8ccf077e0f044728f9110c218ec88788ef192e235c4a88935122606a406f8005016a23ec4b0867f225a0ddc4c389891d9a29ac6da512d8efe0922884c601130a295c53288e50c42444c4b1896b043e374c884912d008200f401d8ae5025204ac06586c51df61684574512da21a239431d838310c23e443008f9721a144360158029000204a2868c87b0c021ce66a183bf078223d463f89310e713e5e1df83bd07820b1c33f867b0d8a23d463f8dc71262247464b826506ee04e48688f96a2132b24300911312c6295c472863b070621847c88a65130a0efc1e0910d225a442443d8a7d0e73239431d838310c23e441e082c7192e09941bb8139017e1ce44af512d877e0f0433f8c7f14fa325c3d1885316cd444e52b88e50c7618841c188611f2229944c283bf07820b1c6678ec320720bc4889910f039a23bc0658ae506ee254477d824915d21dec7294aef95de448e3ad8b4495df0e0c1638aef14ae259c17880cb14de296c7668a511a1233d452c8a231b7626bc891875b225144ae22d8736a25316d46098c47224f161c22d8aeaa24b1fa41245123858e20d48918f8716d5448e41a83831d86073416382f12072333c30091250c4218ec891512596020efc1e082c707061e9c47f8c7f192e36dc3d08f53160221e45b580cd119a1c4c256878695df0b1c1c188e51f22188431d911d15de259c4d78dbb05e2032c89185b50eb616146095123a23a0b1c667903907060bc40658c9714de0efc1e0883518262c046238c7f0b1210e422d8c010a5a2dac066804b2232119c248511d858e0e0c5a28b290ece2ce488e85b50bae446c592511d906a290444d82f10196162422d877116492bbe1638aef223a00ac0148ab50002333c2ed912192d6374c094511d95de29944c288e50c760e0c4308f91077e0f0430082c7223a00f4003803b1602176c41a8a411492226c6e99039221e04ac47b83770d8a256443d877b049144765778a65070623947c883bf0782448431d862110c216d42ed86c115d6447460951218c02444c4718a4b14ca0e0c43088e50c763e441df83c1106a448443d88f1223d44861df83c10cfe31fc64b87a3223f214c627511394ca2614472863b1f220efc1e082c707063b0c81c910f039a325c47b837718fe256433f824911e221ea577c8e50c7618847c88b6b16ba2b2453e876716ca444c2da911b15dd444e1df83c12225447688d8c470f5e325c6a18c7ea237116c2c151199d8640e488bc1cd192544562ad80b70b39444e41a8a41113640e464b8c7f0cfe4422888c4550b05443e163903905e2235c058893102711586005800f0ac144265328a01126a442463f508f9a52423a886ca65140224c449588f5126619fc884c27103521b5a38cc1c10e3231045c690f5a1ea440e19d8b6ea1eb18dc4728a5712ce0b1c1c182f11fe303645b7471983821c6487a8b811fe240941638383220621fc6558a64a2070b1c1c1818506ea2614655c96719553fc65c086011fe2409459a8aa5058e0e0c3f7910310f93fc68328b810c022bc45528b3522122f941978ff0a2170b1c52b8a5112ce258467a837506e606fc3c2824900ba074409c80d305e944261638383220e36c4881ca6514c6259c6b98983213e40e447283750c7e440c49588eea20f0b1c1c188f511f624c488388e510c218fc32088ef19ef40e41328cf712c5441e1638a5714a2259c67a910306e943d630082c7070618dc4728a5714a2259c67a8d0906ea0dcc43e887f05161a0433f910121ea16d48838b11159a23d44988faf2205441e2da8a570c020e0c7d7828b12ce0b1c761903905e2440c0e68567126225844ab90ff8f0a092287ac63711ca2944684887f0cfe1a0443e8383058e33d41b9828b06ea))) (q (q (ReplayFast.packedGroup 6 0x144c5c68c41058e07041c190df18ba24ec52b896713630bc453789b1189536e67438c269363032c60b89b10be645324d8d1510b0d24ee60b8b8d21be3174300838311ca3e44430863b0f2a24ec4b4896312d626c410f8dd31b721ebc625872f22a3116c8a64db9982e2d345848abd192e23cc4d08b6f229616d46dc85f3180a012c8a9914f07722fc467f8bc2a29f453c63f846b22a2166439184210895454e0c3817d02554546296846b0921453e0c5867918fd452e310914b229b1d74602514ba23645263a88c4a927718845a68b09157a0b1c761903905e2073447b80cb12b23bec2c28589184e16d42f9843916de3014066804b22321564234893b228e0ddc4c289af078e12443618598a28f060c887493b8512092489687811276266286fcc17058e0e0c3b38c4b21be295c4b38dbb05e220d4065902b8b6a175c8158586a1bf1d9c6258c1711ca188486f88e3149620d48a1c5b50bae446c60250df8706305c3b38c4b058e0bc4065858908b6437a289c7190c0207042898b81207640946d0cb35154a2bc41638383227a295c528896719ea3424178837510fa21fc6d8814f01621fbc0c28da0a27b0b1c1c188e510c213a467b89f502a605741ba90fb85e2259c4c2503b97ca0ef45db875b19fe30f24fac64311ae27d2289c7190c020b1c0e083830a2640ec5bd8b11150243ec196913d10fe29945318967078e35cc4c188e51f2221841ba83730c76099447988d7122225144989143171220f42da85e70be62df45bc91150272060423685a0a2870cfc8a15145803627ca8a1c265228a037c17a81b72285451600580b105ea450e39281daa27b0cb433d8b7d21ba358c5c450fb95022c4416383831e3a43ec43f8a6514c6259c6b989831d860bc4472837506e609840db80b10c7623cc47b88d7128a256449881db027238ec894c083049143ee78e8acd16220b1c1c186810cfe43ec52b8a5112ce33d468482f106ea0dcc43e80b106e143ee33d8b7d0cfe1a0478e8acd15022c441c188e510c218ec36090d7106a3a1c5c450d7858e290451f889b13063424761837310fa09ac86b503b858e0e0c89e903b065a0cbc19e833b225221fc5328a6314d2259c1e389831d9a0dd41b98d730c020b1c1c188e51f22218431d826516d62b2487d913f8b6a44cc7818a7d11e6235c4888931227d450617a80b101bd44de00d8a34a25319ec5b59133107940ee89e8601058e0e0c78e87851e9e295c528896719ea3424761903905e20dd41b9887d10fe0734058828b0d0204e449889570fc609227a7cf1d058e0e0c47288610c4218ec67b8eff10fe29945318a69124a259c4c18ecd199e3b0c178837506e6073406580b10b0a16d47818c9711e623dc88789c1122225640418085030205e406f82490f324512732c993199e39945444eff91ca1b14360867b0cde1884163838322823d3c0508b2d1df6331c58680cb01da3bfc0954f4f91ca1b1436086810706218467b863b1e3a0b1c89b88d7000a00f401d893102722b241ba812b124a261278ec2c7070640ea3c2c601058e0e0c7a78f1d14ae29444b38dbb19ea34246678ec320720bc41ba8373119e21f443f81cd01620a2c3408139125e24c4488895701be09243c28961127a002489c8b45223b176c70c4f1d8c020b1c1c188e510c2188431d8cf7223a3c7443f8a6514c629a449289671d36260c7668ccf1d860bc41ba8373192e23cc47b81cd0162443c4e0891112b2020c042818102f2037c12483190f322efc2ed91449e3b239478e86c1156a000e0018a889e9f18041638383061244a452b8a51124a259c67a8d09199e3b0c81c82f106ea0dcc467887d10fe0734058828b0d0204e449789311222246c4ab80df020209243c28961127a002489c80a301423d3c5a251298c020b1c1c188e510c2188431d8cf7223a450c43f8a6514c629a4492896713063b346678ec305e229bc1ba8373192e23bc46b81cd019602c488789c112a2244c0418085030205e406f82490f3245142ed9128a28b1b5c095804b0a6d450e47283830d821b1478e91419b8e29f278ec8e50d823c7489b8835160144f689a913d065e0aaa89fd11501be04e417a8181039a16842ce8427119944f61638383227a2ec489f903b9f22295c528896719ea40ea89fcb29153218041638383227e21fc5328a6312ce3a6c6b98983063223941ba81810c76443a89fcae516522a64300913916b944f667f8bdea2773e4463d8f86a27319fc34082c7070644dc52b8a5112ce33d468482f106ea0dcc43e80cd06e144de33f8681058e0e0c47288610c7633dc64b88f718fe289c89b887d14ca298c4b38983221e0dd289bc2c707061fac14587e106e61ec44c2896714dd33de1638cf6a26b1d6c6094f1d858e0e0c5208a3f1ae6226c4c18d0911ca3e441ba887f0c761a04887451383820ef42898b7316ee3c7467f8b88a213296c76686d28a6318ec2984f1d8c0243747cb4919923224d463f81a91e393e5e5668a8116220efc1e082c707062d442ed8835148228fc5248d731136260c6848dd311ca3e444308ec305e218ec13580cd1f2e325c46b88ef11ee21ec63f893112a2289c47887df02721ec41bb81cf0491144e38c81c10a263774884512f8b6a210a892c0af0ab6167278ec6d71e3a14042ad80fd0b4144260e0871921e6144a868c7e3189d) (ReplayFast.packedGroup 6 0x22c43ee8b86a093316c5f688b121b136e63b88bf28963316c5f688b10eae315221ec33d211d07fe7de81fe83832db45ac88b116d1047e0e0811f17522dc45ce843d172e12c45cd862720be36e45328a6314d23a6c76690748963047c0e08ba9087a2e5c58a8ad1150a2e745b88601209641345328a6314d23a6c6b98983143e3b3483a863b0c7a41245c782cd077a431464b88ef125625445a9833506323f1407980ef228607e40fe837506f2231c63f885d04921c4c3f484b10f0d43161c2886104ca0dca83fc3c1077e31fa83acd7310c60df45c9907f16a641d45cc85c30da6068c8628cff171e0b3419a8ca4a18b0edc1de8413069e2e3a83acb930bce20f41969074a09b047c0e08ba9087a2e5c8258b9d209a19ec7438b98a0ff19bc33d8b990bce331c41e80ed065a2e4c1a78b8f205f0b34817504b823e417a822c87f077e0f04431885f0d9e1e9c1c284e319313df63ac8b94887b2c545428b9d16e20d7c31b843d173619d42a8875b174a36e45328a6314d235cc4e28ecd14aa218c30a861304da137c1c3813306ce018c46b8961137624dc216877d097213fc36786d50b9e06a26dccb9b173a19d4826443d8a262e945b8843d16a60cd482545138eb62dc221ecb9d0c6e2c545688a8516e21d6c5d290e5087a295c5288d7313a23a6c68488cf10fa21fc6d88b990d022d4c2e78b9319fe2e3c16683191f8a352c14780ef03f217b463f88ff21ce23345ca843b0ae110f65ce8b710eb62e948728637162a2b44542886310be0e141c38b530b9e10f443f8a6514d2274474d8ecd0da61b3c27188ef20922e3c16683191f8a04440fc90870ae5141658b8019003a006c50d443d973a2dc43ad8ba516a6173c31b8863070e0e1442f90e5162a2b4454286810cfe41245c782cd0a0a21f453289d11d360c647e280ef03f207f421e4505973a19fc3408b1515a22a143f78c7f192e1e844298ba0823f0704289811f0a0925ee08886d28a0b2e348818b8d0a0a305c7d888e514ae0f1c61a8c4121be31748228b6f12f62f0c7be85c31b713df67438e4f184d25ee67f8bf08a0b43d4620411f8a260d7c0e0885b023e0cb47be8b8116222b345bf86270cea26c447283b707820ef41df8a5714a2296c5bb89d1078e265c6848ecd0a0a2dec86e8b8916a220f42da85e70da62df408b8fce8a0b19d443d832d0aa2387430985050a16173447d897b0685415e6b988e4a07726c45b04f7d823e0cb441d90f3023d32ae31b8f7c823f144c16381c10706047c5c08b1115022b345bf86270cea26c447283c1077a0efc52b8a5114b62dcc5bb8967078e36ec4cb8d091d9a3b0c178887b08fe2e241a78cab16f620f45a885b50bce1b4c5be81111f9d32ae2a880d312c2184c0dc871888ff2e0441a85db16a1047e28982c703820e0c08f8c29207611fc4b188e319ea342452e837510fe1814472447fa076415c23f8c0b058e0e0c761903905e207340658cab14a2342443f90459d0e3f1a655cc29166a2a9457882c707060d7c52a88e509d2188431988f31df63f1c60d887f0aae2994531896113060dd409a870f119911fe61482c7070618b44728cab14ad0aae5208a3f130634241ba860510fd047e28981c1023e26c43ad8c3113622cc45768aa11e3a0aac2b18b6122720aa643f8a631ae63d3a08fc3bd208a047c4718a5d11ca189c1548bb4843b23cc4d0914e823f0aac82283bf077a0f041638383199e3b0c81c82f1039a0874313867511ca295c5288a5b078e265c6848ecd20fe44ec06690c50bb2047c6da86d5014a09c463f88c90aba11fa862c6751e061b4c66f8111008216847438ae8a0ff239452d8ecd14a2342456490fd1fbb3c0c3d386d311f605547ee421d877a158c5768b31176a2f8c889834f16c220f42da821ca08b0efc1e082ab058e0e0c837862711ca295c5288a5b12ce265c6848ecd199e3b0c81c82f114de0734065875b16022d146238b6b205744ec0668cdf0b6a449a6bdc45b0b0d337e33a87a70d9e31fc64b88c909b2157430942ab858e0e0c15589b115422bb45988c090c6e23945288cf51a120dcc43e887f1b620a2c34091069363189c33a88e511c221fa3c1c63711ca295c5288dbb1a12430c6bd887e85570ef449d82ab077a0b1c1c1863711ca295c5288a5b12ce265c6848ecd199e3b0c84f903905e2073406980d9136219d42a8887b0c2625842858783085a2b0426c90fd0d9d2b0625c89bb00c62b0400849b181b2034c31b88e514b63b345288d0919ea29645118a5713a20efc1e08aed166212b483f90c4927744d41df83c1058e0e0c31b904511ca173452b8a5118622ad45808b4512ce265c68486750aa23b0c178887b0c2625840e680d30e33142c2168c808a27144c5c691030e32144c60b8b8d169a2af46208601058e07041c1893b1e3a40ac62e89b112c625ac4718cf51ba629741ba837311ca2184132863b11ae24c48a18b6f229616d42f98c05009604ac09481a519bd450e0c080b7027126c68158c5d058e0e0c4d8502b982e1d9c625902b11c6297452588e5106a18848a1502b982e0e0c3b38c4b058e0bc4065915111ca295c6dd902b106945461c182c705e2032c81c8c170ece312c78e8b4d157a188431d890b0b0a162447989850b6a116c4888375106a301488780b1149206040bc80df1ba6012c095493b8e32)) (q (ReplayFast.packedGroup 6 0x42e441f46c590a6307a360c02b005a0bd22f0c6810cea22dc1c182c7067644ec2f086c11dfe295c528896719ea0bc4665903906ea0dcc06681cd027224c44ab8d0910fa1f843ec82488d830cec163913b07060ef448c86c111ca295c52c8a5112ce288c67a8ccf05e2332c81c80cd039a1b143b78db48d8b19ec33a84ad1aca2cb2360c879077a0b1c19d913b0cf619fc33783830c4218ec36086c50d86371c52a8acb15aa2bbc5744acba0fe40a48a582ad0f5625a4516880a94ab2c645778b2c92330ef4163833b227619ec33a866f070620dc1a78f0515aa2a2458c8b1b176616ac25886210c9e194c472807714ae2964528825f12ce288c67a82f119961b3606681cd095912c66638efb018612c22f0c2c7067644ec33d867515fa2ac45a08c212272179c1de8def1779055687881c1023e1b3448c815514c635cc81d88e482ab047c0e090f10d9a24645648acb10f61f7c43f83bf078239840e090f10d9a047c48c8563070620c41638a5514ae294452d896719ea265c766903b16c2413c47a907f13ce254c4db85e102aa45622f0c6d50da614d429985e10aae2584309842d0971413e05280a30da940ee3138b6094ab0d7c4728f9114aa18ec31387ab15422cc48144f4fa1720ef481d4acb823e070487886cd123222dc5b44919916e0e0c163833b227624645398f4f209e29945318967078e35cc1788ccf11ca032c06686210c76189c77d8aed16622b2c88c85c30ab245744b0504f8ac621fc57f887b1cc21f7c186904f15da36d4313908118ca2392827c3bf07820b1c19d913b22d624944b3910d20723ef4827862722db239463286cea09f2cc4827516b94ae45b489fc62711c93d3e1c182c7106e0d3c7a78a6514c6259c6b982f111ca032c31085849e9f2bfc5da8bb90c4e239452b8a5b12ce3b346659081039637142434919858e0cec89d838315fa2ac45a08c2f0c4e26c447283c1077a0efc52b8a5114b62ef44b389971a123b341a782f1199640e46c980cd039a2ffc2ec8cde8d9b070408f88b721e245ac8b88a6514c629a44b383c71ae6260c7668b6915920e0c43087ab11ca18ec3108f910c02158c16389191e9e0dd489f86cd0b0924661c188610f562394310863b1f220b1c48c913322e924661df83bd07820e0c163891922e93ef60528fbc923316d4781891914fa325a8bac58501961b2c178415580ba0b1c0aa814d05ea45ce1bb81cd049145c645b8da316d145ae30081c1023e22dc2b190f107060b1c19d913b22d629945318a6912ce35cc4c18ecd1996333c178903911ca3d3c43081cd01960334310863b07820efc2c28efb0b6a3c0c88788ef06ee25448968249138e1e6457e8c210ab244628b5c1c121e2047c45b860122d621ec3ee8aff177a30848b7c34f1ac945ae43d8aff10fe158c2e1916b177a2a2458c8ad51cc21f7c827896722d945ae1a7887b0fba45aa827c33b1996073481c8383058e0bc41df83c1227641fc7de914b1b6e18ec8278986a2db0efc1e082c7067644ec1c18a0114ae3c0c472886111f6444c31d87ab12d623bc6e9910ca2d7364c3ae8bfea1e343c408f81c1171622b45bb51698a9e16628b3c74b189143c68788bef038243c408f88b70eae315a8b2c99713f9458e3b78c02a2970cec7139039192d440633a8b60a1e3047c0e088a9115a43be3ab8beaa1af145c2a54a67858e0dfc533502b8be6446a577c5e7198e16ac08384b18bce3bec2c1915701d210c430f807310a611fe28e84d0838311fc5c481c121e212c23c2c45b0f071ed439744b1987a2e241c182c709621e1460987830c6e23945288cf51a120dd41b9887d15de21fa258cb4516022ad461e8b8907060b1c2588c311f8626c447283c1077e295c5288a5b12ce265c6848ecd19960bc481c8a6f039a311c8158b6aa0cb232483f502b819640aa23fd06508fe3e5e19e90dc95df0a2c880447f83820e0c49d847f14ca298c4b38dbb1ae6332c41a886103961c943ca875b16f63ecc8958b8288ff07043ad8aef16fe189c4728a571b7611fa577cacd15022c443008f9710fe36c43408aef223a2d42577cf1d070629046b988e510c218ec86b493b8c6e430c6ba88e48f0b24ec8778aee8963158c5778f1d0ac62bbc3c241c1a0ca047c0e084b11711412631490489feb313c3838c4683531b4c367817b035214cc7fa41c1838229946dd911d224f1d6c5a850fd8eae2e220e0c1c120c9412e0258dd5025603340805049826218520e0c11f224e21ec82490fd224e21ec08f904b0eda047c893914b038145660d488f5126d452e19e887f077e176c70c843d1482292444d89c51d9a33ac7138f030eda452c42491591a8641fc64b86250d9e1364309861706c63f640e68ec2a2c303b4094515f81e223242ac89c722bb10a42cc515b841e0c8a8accbe3116230ba8abc163018a03a2879d0f31069455643f83bf07820b1c1c08f851fba0bc2893d1271b0a316a8a8c5e50b59449e87e8675224e453e4248b7ea2972bf44588adca24f19d408f884917c622c43b68c2ea20f1db461050fd8eb62e2a7c2c2c71f090dc616382f106ea0dcc069818506e143d66d18c10a1e729247668f02a1cb368c5c34f8587023e1286fc1a91f7a1b5a86cc7dd15f9423e3b68c10a0eb212462d4e27858e0e04713504d814a028c05086d9025a2494500504b96ee) (q (ReplayFast.packedGroup 6 0x11a448c41ff88b607062f2858282ab02bc07f405d823e070402e8155116e2f920aac05d023e07040aa8c3f1702230461d81ff095a0ab46058383166a2a941638a6514c6259c6b9898311ca21841ba8373218a18b431f86410f2a1e9446b88f7186e1b0e49889590e62072c17a80d30ad604e44b080830bc306fc89644ada04a12b42b18383058e36843008fc70bce159c4728d731a9637bc5db4567858e18843028efb06ea032c87d44ad8ac60e0c59a8aa515e20b1c43f8a6514c635cc4c188e510c243141ba83730f52054c4fa88ef026a18244b081bf0e1e231a0ffc11f038201740aa88c1187630fc5c083bd176e0d3c0ff8c0b095a2d8c1de83c107062cd45528af1058e0cec030896b11c6374c52e88e510c218fc32087ab11e6235c814891b126e1a340d58c1b1d522fe42e9904a895b01740e0811f02aa30fc16383831702302c5788aa5166a123c0308b62843b23dc4ac8383058e0872247c38312c6238c6848a5d10f6239443087df0c7e19043d5902883ff070408f805d02aa23041de8bb7069e30ec5c08d930ede2fe20aac8ad17c901760e0811f21e20e0c02e815516f618dc4728a5714a2296c4e8892512ce33d46848ecd03fe21f43ee84ac83ff0b1c1e083bd077e2ddc45b8b871b4619d45a880d90b9e123c178415580ba43c40e0811f03fe0554256cb87116e2dda0aac9b102aa0ab63ee887c82ab2dfc1c1815483ff01740e0811f16ee22dc1de8b73069e43c40ff867b1aca2df20ffcb87070607fc47282399b5629420ffcb870c4e2dfc872815594c635cc430879910a62e1202ed0f107060704163811f02aa01744d881ff116e08e4156863711ca294467a8d0906ea21fc6d8887d030a159a156cb5d04730e0c16382ad17bd07fe4d8838303fe08e4340867f095a18dc4728a511a1221f42b3cac9161a0b1c5288cf506e60a2c1ba8a5712ce1b0404488f518fe2564498910b0aaa439c09c81cd220912b60ff8b5c84730e0c163887f14ca298c53489671ae6260c76686c111ca3e444308375218a255c31d86370f2a23cc60889110f4a303439881cb228107fe4d88383058e07fc43f8239055b18dc03082a998f6239211cc33b05520b1c89d89b115322b9489c41ff86760aa4163913b0706299453189671ae6260c3608061199640e4472886106ea0dcc60881cd0c761e6447b910f12b244a202ec383058e01745ef863711ca295c4b38b5900c30cec703405d916e017403085e116ba2c34564867516d20b1c1c188e514ae259c3608a5119ea29645118a2d13a221e433f83bf078241fc47f89910d861b2c06980db02720ddc0ff87ab055a08e440590e7119a1b1c4b084230ae107fe16388e514a233d41c183c101b619fc83f89910cea034c09c8377077e23d449b8a5712ce1b0452d8ecd14b2288c25681ff037e159c4b046c3858e0e0c360867519960bc481c909f039a034c25645e18c6e2d72030c383058e0cec154806115ca18dc06c88e5096331ec17842a9965218dc06c85cf20990186163833b227619d41c1806111ca295c52c8a5112ce288c67a86c119960bc481c86cc80c30b1c19d913b10f219fc31d86370d862a645658c1080bb0ef415490b90e7212c45288d0910f643642588a5b1d9a255c5288d0910f6295c4b383bf0782178402e806114ce29547ee8f690b961fb446c915913861b54404853694ab18dc7b445e18962296c766895714a2342443d82c70706295c4b386c10bc243d452a80db0d952956163838312ce1b041df83c1061a44c48ac86d28bc318f42f047398962296c766895714a2342443d8a5712ce40e486c873892af2ca431b904e8e730e0c163896705e221ec36083bf078220fc2da91551fba178631d863720521f7c60844b1877e0f041c188e51f22218431d863715322ca45728c110f5640a446b87df126e21ec5348ecd061a437a154c383058e0cec1548a5714a2259c68482f110f603647b442a9858e0cec89d83bf07062394430863b0c6e189c54c8b2915ca30443cc87ab205223dc3ef895910f62994531896713060876665914722e50556878885b0382047c0aa88c1043a19bc33a867b15262c8c5f18be10bce16ac5ac84b10676188432988e514ae259c5378ccb17ce072c660421d96b2158c19d821d13620aa210ec2c7067644ec1c183c1077e2a445908add043a2f8c31388e514ae294452d8967132e342476682f1199640e453780cb019a07345f38cdf0b6a17646bd8bdc843b2b745908a910676158c1c182c70c02178439c887b14ca298c4b38d7305e2239406586211b26161477d8bdd0b6a08745f0473995ba2c8454882c7067644ec2b18383107e16d42f385f317c22f7439c8a5714b6259c1e38ecd05e240e429880cd2052446428789198ab2166239ccadd16422a4410e896319ea342439c421d91ca18ec1c1886100960efc1e082c7067644ec8899039229626bc1e3821c8bc32c8c5498383058e20dc2f082f1199629bc06581cb17ce16143298cc08bc3258c6c0860115ba2c84548896311c633d46848a5d0e7105560e090f1023e05542f08fc70bce24647a7883e923319d45988aed15420b1c19d913b22720ef46f78bb48bc319ec340867507060b1c2f0891912ae0cbc77f8f1d14ae29444b38e9b19ea0bc418c8375016203fc6b5914292af42e433d9133107d246633d9133077a) (ReplayFast.packedGroup 6 0x76a03fc1fd023e3bfc3ab807e95df0e0c1638d73130623944308def22d60dd43d4815313e9289e0e58c8e8c1b0364094456797d2214c5f14239818603a210ec9f50d1240a203fc07f15fa2ac45a0821d047217c45b48c110676159a11ccb4115622bf411c91710acf0e0c163856714ae29444b38cf51a12332c178903906e60dd443e8db1039a034c0c2828b11fe022446689592181159e1c182c711ca218431f864119ee23dc64b8a270ace1ec4537896319ea34241b9837510fa36c40c2828b18fd159e163848912ce42b417880d3223112264c28a6522c508e611c833b16d108e66088b4115622bf41c182c70d7e08e452b8a5112ce33d46848ccb05e240e41b9837510fa36c40e680cb0162061414588ff011223347d78959185e092430690aa847330445a08ab10706239489e86850ace308210ecb4115622bf403f8383058e1afc1e083bf22e616d42f885eb0bea2da46088c2117fe018406c868d229225ac47d8a571ba624cc4728dd50c8206aa03fc383058e41e42da85f10bd617d42448d3d043a21fc5328a6312ce0f1c6b989830d8223944308def06e60dd43d4879902a6235c498807f06762d745af862d22b901fe16383830d82054c47b895911e6332c17881cd01620924041807f221e23343168609180e2bbc5f9421d858e0e0c69e821d06762b2453e8b5d16be45545ad421d858e0e0c69e86bf100a08e410e4d3d81462c345948d3d1649087610e9092900b00ac0148993199e448453e421d91ca18b41c188611bde20143d483c111ae087449b803d00762b2457481ab215245de09591759252278a849c76f17e512261c182c716d230446108bff00c203642a7896312d6087c68d8599091215d283cc75720f1123e3878960843b0e0c47288611bde1e6440287a9077e452c24787df043a424c43d48059f0a258c684880510f541e61c182c70d7e2bf45588b4122e621fc5328a631ae6260c4728861218a0dcc1ba907922e30cbc8b8507982a613a447b8a2711e6259c1c182c714de332c17887b1039a02c43bf88cd20f242b44fa5173877a45c65de8beb10830d3c4204d3d81b2018469e8dd4a2d71a2c3448383058e23946f786050c6218cc1ba8c97131231fc535910aa2c70dcc3bd887ca2bb450c85451558a9e368c5328a63078e35cc2cc846b229d36862a780d30ada36828a7c8e51bde452e320863f205144ee3188633205144c652889970c25411e4c48a5ca06f04d409880de83fb047c89881fd17162e1c81b90470bd62df4342914ea1b715d486acd1b1331411e5bb88ab058e211c8168b8516e61f641de887d14ca3a6c823831921470cc45a85047915640b45b9866f01da428c2d68b7ca06f2ddc16390471ad22df20fed131023e40dc0fe8bef228217ac4248e6597c224163428be283fb22e40fe8c571cca241281dc43108c13ebe32385849ccb17d48b14905a05a2f041de832f21a907f60fe903a8b27303c5fe854f01b2436a0fec5930bd60b1c35f913b0676241418483bd1cca3ebc342915503fa299289dcb5f0d0a21245b049058b261afc4828faf8ede37e2482c8b90d0a33fc8a54691920a1a422c9c8b91f5e45745328e9b204e44e445c902d227507f674d868f0d1a1a1486c910922960ef418c8fc5007a164c07c81fd03f223fc3658960a2bb211c89c88b9205a45743ec8c89227545765dd87dd1911455688487d91912452e4248bb4a077359c2f58c210d0a40ea81bd131023e40dc5f78beb15222c8456e91410b6a17c42f585f516b22f7c5f08bdd229229946d151498096153c06c833b058e2744492896712c215d409482f31c4e40e4220842301e2445a8a3c6fd0e0614642a45141915620e281bd131023e1d5c81b4d19888634624d6c33b01b2110c4d6513b8ede2eba89cc8b9209717d441c50379172315c8258c210bd620f41a790371779412e4238c4d058e412c14951338be220f2898ceff225b2e1c3a98b88a2531a7c34d9058a08f21244238b7f208e2e12889c0a9015a37c437f510b877e1f8443e42ed8f9a0bb2884c847109230b2882c1690e0543c601a80370e69019e03390f0a20700cc01b8a9b0cae162a033c0a9015a019c38150fb8e0e257a87ac551058e034c09a88f8a1e302a405687009547212455150e58cae161286fc041007a167a86cc8491661417e03189c2a09f0b1c1c09104a09b0df4209504b8aae40ee4248c2ea04b1dc45ff4eff8eae1d6c62a4c6581b215d2363c5ef0c8e446a08fc11f0d8e319477f88b717253f766f78f4f11de18ec3d4885e9e9f18f478ec38710c53bfe3638cde8897112c4d088f29c0f2804794853111dd37be1c28dc78f5621820dec3c713a206f48544db594ca29a44bdc9d1078e3b3472d897b215136ae135886099bf337c5d14da181fa167266fc75716e13196363905e8e7343ac43d46c7823e01743638b8d22061ce2565cc650da91ce65c69149171a1d6c62e8acb11c6297439c88e483c7078c3984739971a310431b8c170c422fc445b8c5919be17cc39c4cdfa2361ce2565cb8d07060b1c66f8aca9b031dbc62c4cdf971a337c5f84d6ba212239266fc75b18ba22dc62c8ccb0396371439c4aef88d21662363c05d023e317c52a86c69597255c60b4a6791d623ca52ac8ad17e1255e0308b6e8e731dbc60246cd8aa215c2365c71311991b1e02e9068895b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c68d8a5d11ca218431f879520ba108e6848bed11762d1458087170b6a12142a285e9184620742a787d50aea257c43d842308921a344cf907e843b07f415681bf023e08747ff8ffb87060b1c19d8a2d00c22ad45808b4517da311c4b188e31ff622ec6848a5d0a8a239443086210c7e19043d786f9205219bc6a1421d843a34f63ad8b6a843b07f41568383037e0b1c08f833b145a01845a38bed11c6013c52e88e510c218843ca86c320b907f6156811f043a07f2233c8990bde3fea10ec21d16ba2dac2f7877116b5087689a85b50d7e17bc10e905c887b40e45a28b01156a13a44fa91192052155c2338880843b0cec1c182c720a210f45208a3f1ae6226c68488e510c21b0471384e90ee22c945709029043a350a0fec1bf023e07f45f6876717ce2f7c591804f1a5634f20fec1fd111a3ffe5b2876716d5223608f81bf055a22644468ffba0e64484600488d911a3fec3108a5711c9226644c8c129ff70cec4b38a6f0eb6311a446c54511760e0c37c866f111a258c4718d0914ba21ec43087d50f2a2072446c33b07060b1c17880cb0b0907f60df811f03fa2d744468b5b0ee22daa6ebc033006e162a446c8bb00ce013c69541fd823e06fc45d8067009e07f454d8d2b1bad07f608f81bf1176019c02782ad03fa238c52e88e50c420e0c43087950d861d744464d718a7a35c2723c5af1b73148c6904d198bba171c611488d8eb63002361c8bb00ce15142538703104e20743988525035a0acc15c801b03dd07f608f81bf1176019c027833b055a0e0c1db82c719961b0417881cb039a0334361888d03fa1cc24d6c6851c2107f645d80671be619640fe488d9b72304a361c8bb00ce0f041db85451a562ca457287310f2a1ed46f981fd0d862184607864d035e188452b8a5118121c044b089971a1219bc389861310f6142c7fd46c395ca2ca445d8067076e1e543da8df303fa2184607864d035e294460487011a12157433788c910f61fa483f42ad877a06fc08f8267116a0ab444645938be240b2156c3bd058e1b0c1be82ad19a216d42f585f50b262d645f08bdd01b201842a7896b1a3615d421c844317ce1f0c3974593916a0edc72390bf0bea17ac1be86bf1092348c42389ad1a32258c4b58d1b1ba6164c5b28b6116ce154487d45938b6a158c19d80d91ffe405c4af87070b26307a80bc54f0ed237e27ffcbb917f60d3c0259161064934660308b6515df1da45ad49ad916a20ec2008de8855b0b1c15646c3877a0b1c1568cd10b6a17ac2fa86c315262c8c5ac8be117ba0cec06c854f135a2f9c0ea8d18935b22d43e188750dda3c7c41382770e611b0e2fa85eb0b6a22d41db8e4715de1b0c5558a7f153e2a5c0ea89ac8d8717d445a86c3221e21d2361c8b515de37340d78413069e121c3b48bb8855b33442f885eb180e21244238c09202e303a133c1bf058e047c133906106fa0ab462d833d0d8630545168b6c855b0df416382ad1ffe426280ac06112c640542a78769184617a46005099982621244238c31189e15445b580612132258a7ffc2c70bc63ffc4248c231862405e2ab868505250ab61be85b5058e0cf482887671482226c17882ad01b2405c5b242ad86fa0cf416385b520a2290444d82ef039a333c51f8d09043e1d9c80b8c0d15ea2ce42f18849183a2d9461590c1055a21ea80bc37d067a0b1c2da90511482226c80b82eea25b1a2443d50ab8cae196c32586a71536348c5ef5061a1564182361c5ef0d8542ae1db82c70eb62fb489690ab182544b645785ef0cae300443a87c322431da4623510f8de21054870c2b91e3d43066068c2b0bc6360e3428c1c84cf0edc0df82c7023e099c3ad8ab7168e316c5f688af21560df4691865b0a861f2437c87030cde101c4118b6b0faa360c03050ab96d6036419d8849108e30c462785512156311c0ea90e0a1572d1c57750798a861c0a0fec8bb1be606bc0fe4aef915e1f0c43a8b0315dd40de2a8861484cf0ef41db81bf023e1d6c55b8b4718b6304c5df8bed115e195c2c282671a460e9c2a18703080608e41924267915e21d41338dcc9d5b22bc32b910300ce1be42a285431a4634f63b88bdc996f149c4004aef9e3e0ae420a890b8dea209a435c8af0cae440c033886b12161614532816f10f61f5440f881d04f2150c03b46c38ee2300a287c2b910450ab62e485570b3a16648af850f20fd099e0b481fd882a206c38141bf823e07f403f8b8704ce06fc1568a8116220e0c1638a6514c6259c6b9898311ca21846f7837306ea18b431f86410f2a1e9446b88f70d862e0a516c5d501b2386465b82f0901716ec85441bf959a2a0458886bf10162e240df8aef14c60ab2214c1b704c209220dfcb7b159a2a045888383058e21fc5328a6312ce0f1c6b9898311ca21846f7837306ea18840a987a90f4a27d446b88f711e6182409a8913128e25840df81db119a332c17a8429019640dc77d8113024216845be480b95022c4435f82ad07060b1c5328a6312ce35cc4c188e510c237bc1b983750f521e940a988d711ee27d448989470c1225840df81db05de0bd419f903684cf2e1c5668a8116220e0c16383bd16e62ddc89688410b6a17c42f585f516a22dec5be8b7901b2153c8aa88790d1a453c52b8a5913a2259c5168e1f0aea0bd48a587ab04ce12344054cf78fbe11ac7564c8f8372) (ReplayFast.packedGroup 6 0xcb4199883b156d46fe35f885b237a22541e78a8f002a004c00b83f114360b1442789eb14bf3ea454d8a5f216b173c53f4a5f8aa242d436044058d7e005c00a8013029210145228a5714be3c128dec0150026005c45088a5237746cc51a51b981f61672202caa7002e0054009893b11ca29143108ef087e300cc01a8303060a10141f88894a36f28fc645831aa36b235c4c6838c880b00cc01a8303080a0c128d9c7530049469e54182bb045d468e2368f24821f468c5458017002a004c4228851109e28e454789eb059a043c5538fa9158a2a6c0a48ab714fe173c4438a1b0662457e06c86c0910f00cc01a91a6829300cc01a91ab218624ec5208a871ae63a0c182410f909e01ac00988510292223c8af83d9035a06840878013002e00544278845111e221c035806f236619ac37e85eb0bd228d43ac8a96a347005c00a8013108a213c4f585570aa2468c52651b38bc63c128afd15f0ff20a6c1518017002600540128031006a08bc3ab89f2a363257c51f51af8baa28128d1ca4523463c128afc09d0fee149428d8017002a004c01280370062005c00a80130eaa457a8d6c033006a0e8c18251ab865a0ccc8d4c6b7150d469e1aa8302a34b1d2c55551a38bc63ea27c4c3c11f1128b619f8a2ca34315442b9519f8b76396a8cec15f02b6396a67bc68d19ed466e3388ea0a3330e0c5295197841a0f441945195992e31fc8c9c3c3051e21f28c8c017002a004c31086371de229128c7c6510b111c766b9871d10bd15be2b782f28e3b34444e3871d0ae1463617987290af1462e29b81a70db1461e0188035230d46262a284a8a30f0aec11a51858bd6460e45c894aa3031c2438588c6a2ff1d444f95175a2ea04a28bec5f11e0945ee4cc917993363c928b9c755004945c645c8cfea2d729fc731c54f0b7a03647318e72a1af129486b84a8a2c708044f9515f894628aa8aec70d1de545567508ec79d8e27fa8a7c2911931452e3a58024a293111421f8c92a27b257c52851358b6e153c7398ca11c39448600b8015002603dc18c8977133639cc2ab910f909227aa87dc3a910ea43de13f82fea1c3178c2c250cd8f821efc03b50c180e601c43e950bf88de11c4640509987520eac03b507392f220ba832c5510c463872632c54f0b7a3192830c96114ae218280bc54f0b7a03644ea8574a02b15142534fff8862120a33cc5c30cf23ee27fdc75718b13ab63a58c589bcf16f470f4db78632327664e89709a7b0a1c0dd82469a5720ac1774c91832606c252ec4db088d27c60f587c10f7e0bfc181816f00ed272659b801b003228da4d7c1cf192124d61c487af10c1226638582c9138d22361a583228a1f010464b850e90d7322c4af8319062e1c3c07780f319051b061c1862d05e234542b94643832a042a287c50d031631fa233c319051a0c6a217c55908d2167a211c0cd05960bc21d7c8b719fd07f645d806706760b1c2a281fd075e036421781d505e6258c4b588e31a12346c525887f10fa19bc3ea86f90e0206bc23385d5156e108c62d44678c4241442b98c5b0aa2192c618442f9176019c6238c49155617548288a3f1a1221fc43e866f0faa1be46ff84239e3e373428743af9132151445d842f08ce108c4b18d0910fe19bc37c8657075d108e0ea833b058e108a233c5451176019c6238c491556190c2e48d230cae307421ec457038110be2a288bb06760b1c21e8467085e190e45d806718922aac32b88751bce1c0a233c2c706fa3b0c0ea8c47189221ac3378eac887b258c4718d09149621fc828866f18b6195c37c442f83aa108e17980cb21ca0ebe3b38c5a83fb151445d80671a5612a421c803708b207f462d8c1501b217548288a41147e3444684857910fe0ab6310866f0df107f645d87c31a4621d4870882682b30ab40df811f03fa05647ff875b188e0e0c163901508cd05663ad815916d5087600d801d008905665a28ab50b6a0e0c1e082c70d7e0cec0ac80d900c2258c4b588e319ea346c6e98a5d11ca2184316863f0c821e542118c010096375409481ab126624d44958c97228643320acc33b168a2c0455a85b507060efc1e082c70d7e304c2f785e31802308c025815914ae29444b389af078e33d46848ccb20720bc471381cd019603343618c310c8e162421c821d092209c483f90291b6e232426c85590e2610ba10ec46908d641920acc04b06762d145808ab507060efc1e082c711ca2184274821d12c625ac67a821f1ba605646ea812b01aa1b0c274864313ea27c4132892b22860dda0acc159035624cc49a88fb13921a342358f810c8508761c1886111ca0cec16382f11c4e033421e41fd843a3ffc10e835f055a216c0fe83af037e047c7fd888c843b34f40df811f06be0ab442d81fd075e22ec0338383077e0f0416386bf0676013c3608a2d01b201845808b4512c625ac471821f1ba62974472821d0c4218b43208c011862174c6ea81a303561bf4499866f0d2623ec611846b22d11b060df811f055a07f43ad86c0935b1a246a146c38aae26b2360c35f10b60ebc45d8067009e304c695905c843b0e0c0df811f11ca218431087950d8507f61568383037e0b1c08f81fd043a1b0419d8a2d202e405462346c196d616d41df83c120a229046b988e50c5a0b1c1c1889b0d822b2458690f6a02f0e0c163833b145a0364030896312d6)) (q (ReplayFast.packedGroup 6 0x19c42ce50b7a16e28d2541c0150026005c19686b714362c0c5558a0506762a0c0368a3ca1e317d42524fa99f52009285bcb030e9a2aaa80bc54f0b3d3ea658191a49de31c3c38888cc82ff05f40bf887e9ce31db44f94e3d81b22a8a6ebc1b10e010a8615082109b8f0a8c1084db781da36ca6afc349060533861688555138d140e36c85030a6d324e21d8c9295e7188437c4ac58b7a39ca559c62d10c52a8e2a8862d0ae524060698900951718dc4724a87928a076a53fc1d1222d11ae346846b0b3129e63ec887c806f00dc018918894e310fc4664a5f90fe36c434849d58e1a26624a4c67119c1009e0138a928917153c2de80d9202e0bc44b1896b043e374c245489181b216f44ea8e1e910f174c85b47198bd6450236dc5510b7a387c3428e708b1f17c46b344898ba629fa013c02716062aaa202c1291c7a0c6a1f8c20108da3dca036d187229500ce45b8842804f009c0198ab6806b12c443040338e962acc3a88a8306b2461a013c06d006600d40138a8707220c12013c017002a004c013875b13e50dc63f488fa83130f1418c818910fd0a1e0588136804f009c3108ef1050e009c0368017002a004c54d862d10ae27aa145c3891b8d03ce1e280f3063101ae41a8e770b3d009e143806b157e2a2c0188017002a004c01a828b0576009c5538759145608bc79e82a30429009e01385db14fd009e19982c514f229c40138835148228fc5248d731a12322c766886310be3e447c587a707121e548788aab0f5a4652145c017002a004c8d9428780da005c00a8013109628e2057c999105e346c47185750e4e0bca037c8b11abd01b6545806b151e01b403780ae82931d9c51a40af815e29fa087c5bb106902be00b8015002628d451c810f148a02bc55386571de1043e55f8013002a005c51c8a3506720ef41668037006a17544a483170292043c55587c30e6d052600b8015002646ea087c031006a07d43b391a6815f2afc01b8033002e005400991ad1436447451f8d0915fe19d41f8406f8026005400b806d14722a3c0358abf151646b450d806f154e043c53f8331015e29340a48a450bce3c120a4c3310cea0ef41668a7914e2009c31185511c3a345c4e68d091916265c4af88850632184c0dc828f01e603bc38c410f8026005400b806d154628e2057ca8f077a0b3433d917880df00540098017235a286c54783bd059a01bc0578149021e443a0a4c0150026005c8d68a1b00de22b40a489c712e20c5c41e835922c5052600a8013002e1c344238a2e821f2a3c1de82cd002e005400985b50bd62a7c5028685224102be0578551154502be00b8015002629142f8910280db2a3c0358a8b00da02bc543810f110e2ada087ca8b00d602bc5438abf23560ef41668a7914e2043c41a8a41147e36ec6b989831a12322c43e8aff1b620c6418b828f031202244ac814883f318fc42f4149859a0ef48628033002e0054009803506060c141a9837d13e621841b981f909120922087c5b5002e00540098f05235e2a6a057c6bf157e0ef41668a7914e2005c00a802700260e0c037810f146a052405782f112c6259c6848c8b19ea295c43e8aff1b620c641478375218a2394430818911f613a40a988ee815f0e0c1de82cd14f229c414388e51c0a295c5288e9b1a1233d418c8aff1b620dd405781150302163c7f742878b6a005c00a80130c4215b46eb8a4482930e0c1de82cd14f229c40138a53106a290451f8d731136260c68488e5218a21f457f8db105563e14274837113e9043e0378383157e0ef41668017002a004c6b385eb0be22a7c54d8a0501ee03646db406d80d62afc5478a8b077a0b3453c8a71002e00540098aa700da286c4d88383232223947028a5714a2259c74d8d0919ea3e2c6d8837506e60a2c63f899100de0bc418c814f228501b60358abf151e2a2c1de82cd14f229c40198017002a009c0098035110e0c0c1828a35065a0df450285db106a290451f8d731306342464588631e9e43141b98f8b1b620c5c31d88ef050e23ea035c06b112201b204ec41f096d01b65458017002a004c087806b108a297c51a91ab0cde01b4019803510a221344278a8f04b627ac1668405150e0c0c1828401140a0524350869d0d46027454f82a70aae03dc67081f515e505260098015002e28e45538fa9158a052454d440590a22a3c4278a8b002e0054009806b108a297c51a91ab14721b6c5538ac508091b6e4288845151e004c00a801714720e0c54582cd00d6297c51a91ab0cde1a7454f86db22d62a6a36dc0370066162436d8f0494bf004c00a8017147219bc450888710a2286c547884f058a0e0c8e08a5f0d3a2a7c5028e6322fa291252fc013002e00544f58887143628e452f8aa69d0b03dc7428e72a2f3170c89043f1a31e27aa035c10f1516005c00a801300d6211451c406b802a004c00b83f1143601ac037c33114fd01ae8df8aa7237a22541eb83d9013a0f3c54783b7002a004c00b83f114360b14037884d109e13544f5806b146a29fc1629179153617548af5179806e00cc2c48f050bc617bc54f86ed152e155c07b8529063211948bc8976a2bf15448af406b8026005c00a89eb10b60f3c5478a0500d616d48e1406b80d600dc019806f0b0e20f433583f90df9470e2f585f1153e2a6c2ab915ea37f46f400a8013002e0fc450d91bf2383) (ReplayFast.packedGroup 6 0x2340458a77011e444c2f486fb0cde1a743498b4f1fa618b42a888351a6a290451f80d71a2235cc4e28d090ae22acc42f90370c2621ec43f84db1d69444e5878c951c26444c5938b2311763b4a889c5d51be22cbc4ec8b4b158602b4054809f011a022c53b808f00ce1bfc88985e90cde1a4c5a78b271fa618b42a888351a6a290451f80d71a2235cc4e28d090ae22acc42f90370c2621ec43f84411d6b09b40c1850b229d325675a8df1165e27645a580ad015602a4046808b011e0df464a80670dfe444c2f4866f0d262d3c5938fd315662944684876b10f639b45a14c9586fa2c3c2ea8df1165e27645a58563015a02a4046808b011e476441a8a411ae62acc7e98693192a1bea75acb0f0f2a47541be8eb4a3b32c3c196833f06820ce458b8b1316462c6c0f583f7159e373275ac5d513b22d2c05580a71d6a294a8eac795161e17546f88b2f13b22d2c05680a9011a022c0478e131dca1bfc3498fd30c5a31f663e88349dbb215c7e94e13961e0cb419f8341162e341c58949d993b222ac8ea8b4693b3384c4ec8b469c27019c2fa8b271dba2c9c7098edaa3af384459351d5915e236a8dec0ad01521bec34991bca3a70c0c0618dcca3a306943694eb5865a0cfc1a08eb4a0bf417c29b51cf938214da8e6c08d0116023c31b862d166e1a5c7e951cb823a1b4a775c7991dd5472631b8eca9d573aac5a151c78bd6019a889cb2f0d3a444a8e2c9c7238725c465251c193b639ca8dfc5571ff2443a8dec0ad014e023c3ac8b271fff129c7ff84a89aff0f241a380712376058c0b4837b081e215414a8d7f05fd46ee1a38300a35f0aec40f51ad86a220ea2cac82d0b2900de01b8326a35705c46fd91a9804203aa8c8c30305fe05bc8c851a785fe46961cc839b00ed465618182ff0e621ccc0b784f723230a0403b518f90be218c3d4838711dd46261ab804ea30f179c2c1517f89f205cc03b50778aba41da8bec9c50c2640dc43f850b030602c40a7829111ea23fc63f8931119a432c09b82d3138d458e43a91298b121cb418245318a8a17bc37c452d8a621b3c369852d02ae326287dcb1b0036006400e8a3aa19b22c485bc2bb104d42662a288bb0e0541660318a290f612816587801b003a006450245338a6618d45535009972a1d545d14fad8fae2e827d4d0091795246620e89188027004c84c4fa7802644a210ec01304390bb600982ec9f2b004c86649f1802627c2790c01320b13c7e0098fac8127004c049409180260242022c013008902560098094808f004c0234f1980263e9a024c01300913c160098f209be7004c6f94e7180263c7a6fec0131f2937360098f189a47004c6fe4ced80263732660c0131a452ade0098cc080ef004c03b4aab8d0a21ea51bc4eb099d28d613c82c084af09cc12b490b921628d445691ba946b242c0128a37156e0e8c51a801313d20bfc180827702e23c840754a3580262adc48583a3012643ec15f82ff1afa07ac5558a34956f004c0488047008a024c55b8ced1e092afe1d183f9157d2ade48580250746104451bc35506a639c451a490b80260e8c048809311622adc51b83471f5201c43e588751e0a105448581b29f53004c55b834706a628dc45883a30122024c4f48fa910ea37343e18845109607c41f78305216b05a420a4fa980262adc1a389e9146e22c41d1809101263c7c77f84151e0b211442583ee9dff05b40d94a37956e0d1c51d8a0506aa28d41a9832d109222c41d182b9109627cc4f589ef146e1f0c3b389f8946f004c4f4884510ea28c478f8a370cea38e62ed8b039a3e2bfa55bc01313d221244f588b107460244023804501262c0c15d82b91c72211443a884b14623c7c790884713de2adc51b8a45065628bc33a8551203228ea71cc7c303e20bfa581c8b10746212c55b8410957f05a41804ab7908a0c9c1f74aab804a1d7c4fc4aa78cf61b3a4d7c445087e26ba54fc59f0a1a167254dc013008e011416282c7147638e44f74593839e0b24179448987aa0a861a68328806f0a8419240278bea00ca00bc1090649005645c859280272a6c01385b5002e005400990b5154e122451580371f512a6e0098015002e009c52285b51e090aa61548cca952f06540864a938d0a3982547c80f0dfd2a0e455904a943711b4018c5570ce21662013cb031556005c00a8013004e00c450d835122c5286e5818aab002e0054009917e84cf03d434390a883fb042419541498716035417b406d8d1a350a018ca93002e00540098031157e355c85b4031952601b45818aab002e0054009914b002e005400989f300622a5c5498b031556009c00b8015002628140fe89ef1b6603b413381488d6f06b420b4267802e005400986b70066286c2f985f50bda2a6c5538a9f0c6e42446508e1e83fb00c454b8a931506005c00a801303fa2adc35b8033143617cc2fa85ed058e0e0c54d8aa7153e18dc44841fd80622c0c5558a83106a290444d8a6f235100c654b8a9315062c0c5558031002e00540098a39235a286c4228abf1a0628d441a8a41113628144258a8f058e01b44f98eff023e075413381fd05e617bc06c8a9a80db2c0c5558017002a004c0365179852e105a890c55722412a5e54b8b030e9e2aaa8b5c7e310f925960768964a2c71d3451a51218d0a167288bc5f5108533f60768cfca21f1a1443f51038aae))) (q (q (ReplayFast.packedGroup 6 0x3c6a75ec0650f2a38845938a0316761cbc771845b1655395e7108b2714062cec0338b371d7a2d1c1b48e5716553af60338ebc9dcb1db45a14ee394062cec0338b3700ca18dc3ca8cad1e353b6e00f81e51b99399e0338b370cf6399c5a74e219c422c8a747c0cb0af138867478e21015a02ac76d88b7104d3b863cc80649dbb19d431386ce9d2722c44134e8f93d23b6a733c0671cce2cda709c67b1cc131f600f80e893d3280c59d87950f8627a259fcdcd23a6007c01b49e980ca2d2a4eec5cd13b9019603289e9168d02a68898e5280cb2cfc5978b2301520d540328b2b00ce2cdc2db8637161e20ec4508b4f10be19ec4bdca5712f6296a59fcb23015227a45a38e2906aa2c4c7548b2719ca3a3a4f4c0a900ca2cac0338b370c6e280c59d85cd167e295c4e88dbb1d2627a4065857908721ccc17e8e1293d30cb45018b3b060607ac5898341161d02a64f48b2300ca2cac0338b370c6e217c63e808f011a022c2828065165602a458d8331161d02a6196808f011a022c28280a916260cec5874e4b9b6603b472c40a992de2d3c1d78b4314a2342452b896713a2019c59b8637015602a472581cb0fba21f41db8b0f081e036470e837d105a0bd263ec08f011a022c2828e91168d27a663e80651656019c59b89e91caf173c5874c7d93a2295c59fc0651656019c7558b3693d327a458f808f011a022c282806516562c3c06c8aa31db927a6047808d011614140328b2b00ce2cdc31b8383058e219452b89671cf60bc24ecc5cd0c6e31f201ac383006901a606c833105e101960338b3714062cec72b8b4706d22c9c7718b0f0bb2023c046808b1c52141403480651df62cbc236858908aa2cfc5a7867b23b227644f48ee501da168477089da967f280c59d8e57168e01a40328ee31df62cbc1b48b2708da019c59b8b0f0bb2023c046808b1c5214140338b37011a022c047884f10a221347e98b1f22ba2cfa032c067166e280c59d8e57168e0da45938ee3161e1764047808d011638a4282806900ca03a48ed8f23109e21444268b2f1fa62c7c59f846d22bb155c33882c722b9476e7718e57168e38a403280e901863b948ecc35916453b9600f8067166e2d3c047808d01163b8c72b8b471c52141405580a7107e08cc2f38215165e0c941db88cf14c63b866b9885f237a3b9458f4e2994062cec05580a71c51395e0338b37011a022c0478e570a0a2c3c2ed8e19148235cc7af8fd3237a3b828e6c67f1a85395e5018b3b1cae019c59b8b0f0bb6280c59d8ee303d647342bf8303060a0cb48ebc37d14a547365018b3b18e63b8a791cf2311123a1a714c1eb1c5146f61c18860a12307ac1a982fe9e473bec0618cc69dcb019c59b808d0116023c3138edc9dc72c4c5018b3b0eb61d745a38369164d16562ca8e729c5f228441c4e258b82440a6ecc20b064519e62388678940737647178a029bb31d2c5a18e2f169e389444e8e2f169e1c5c05680ab104a1fc46ec4ed9803e070c6e64ed3858a0c6a767c3d51c0138be7178e249c9302ac054834d0792103a717ce2f1c913abe1628f229cbf00840744e2f9d5e2cac5918e2f116e354472f4eaf96463abc5a588ad1da620ea757ceaf1646019c59b874b0c6e2d0c45b8ecf1da70d643a88b129d9f02ac054841708320edc1be8eb19d8a21f2757cb23015a02ac3ea87dd168622dc4124eab8c6e217a73ac4e909c61b6272cc5b72121387e0e181f09c1b08cc10a89d98156029c11a81c304651a9e33d85c3194a3a347dc406793b22cac0338e0d164e1a9c5a388b506d23aaa353c9d91656383459385ef0d4e02a405686fb1c3e023c04591bd1db21af270fc0ad13b22cac7068b270bde029c254806711462d0c4ec8b2b1c1a2c9c22d8eae9c1b019c59188b911763b4c5a34e0b8c6618c464b4d8d803e0512033c9d91656019c2f88e0d168d1a9e4ec8b2b0c8e1a9a698c87f030e167264ac64110c52c5e31f84410ae127666c68b4f1d9e2c3c64a85bd162e27645a38d31106927666c68b4f1d9e019c64a854f161e16f44ec8b4b015a02a403485f50dfe2c9c33791cd1c16276c7084e0b8a9e16f46888d730ae2217c21c84430f2a39d258bcecf1b1a2d3c58b866f015a02a47054e178e3a112258bca3f043e29046c68b4f1d9e32542a78b0f0b7a02b40548e730b3a2c6c0768b171c171bfc42786a6962f34446c68b4f161e32542de89d91696473470f8b171bc62c8a6c6cecf015a02ac0548eb11686382c37f866f1b1a325405680a91d9e382c37f866f00ce153c58785bd14ca27441e38dbb0b3a16642328e170bea475a70bc54f161e16f42c68563015a029c5a385fb106a044c70b85749c1727645a58c951d9e2c3c2de80ab015218840348b471cb229945318dbb1ae620d470588629cb33b3c0348eb1168627645a58ee30ac63b3c0338c950b1a17ec5a38eb116862c3c2de80ab015220d4591832d082e3cf41db8e589dc7188405680ab1dc53ac67588c951d9e019c2a78b0f0b7a02b405480690bea1bfc593866f1d753b3e7728ece8fc31f848eac3c310f9471e07a868f0b3936b610f8d091b59453e0f283049d671fbc43e4c95965e32545a38eb3238d444e5328a6313a235cc2b88eb590be10e46974e1b9bbe2a8a64acc951c3537c631686cc992b2c3c64a8e130baa37c459789d916962b0c05680a9013e) (ReplayFast.packedGroup 6 0x34248858a411ae637bc43f8db10d1623ec63f8e0b231d486602784a084ab095400d52178ea6308290ac395072601da909c2c512d948462578c98a41f0d7417f520d83be3712905c3c9064548262368ef2a2ff1d343ad8b8280cb01948bf518980ca46228c8c0652321469e03291a6a32b01948ca401380ca004a7d3c0651f4d0bb603282ec9f2b01947ca49f180ca27c278fc0651e3d006e032801a8033019400c401d80ca00727e0c0651f813c160328f049be701946f94e7180ca39c26fec0651bf9348e0328d2299db01946764cc180ca330255bc065156d013e032804e80a30194028407780ca01da903c26d236946c62a791b1021d48162a985551905480e03286530c9e01da900c845109230d28ffc27d03e544de032801d226d47f60328f050fa147ee03281eb1b2a1ccc27b9190a3f308045db51f7916a35428fad10f0b92347a8d2c065234947ce31b8e0e951f2034547514580ca00748a251f18ea62ef28f7c5ad23db030c08551eb80ea07ca8f4c5850b1217bc23051e780ca195432c8076a3cb16fc70851e38eb62dd28f0c0650036006400e89eea3bf019422d911b0e5e1ccc56984f904fe01da8eec3590065465e28e8435099d457e083832aa2bb00840864d13832a344a8acc6fd102e1bea874c169036143963cc8ba0a17f18b442f50a588f216aa82fc2bb1e79414619c8b8ea01b1d345cf42878c32184c0c282869fd3019440f881d0572150c7388cc110e9041608280909fc318dc33d8a4f0b6e153c5328a6314d227441e38d731d9a39ac72d859910be218c553844502b611c43d7905e9d8f209440f852b0f2a3b1c3674fad9ffe08ae032822b009d3c865318c889dcb0ef4166831e9dc3153c2dc8eec9d7b047c5c84ea780ca1ba40d78dfd10453a661068e009d2702f409b4e91837a1b4a73dc5eb0b5539a61de8e67938e298c4424e639d7e383a72bcba91cab1f8c5d04df580ca15142fa80330df20d6402784a9094e10c46fa4cd599aa2e7a725cb91059a2e3a724c5b71cd138a62a78e21a27a217a706cbd50e962f426e1cbd103aa2dd2336c0710cd9368606c80349a27031c0a24d038eaa2e5266ac74b174508760328019043932d67d68ba299571d448524c9d9956302c3168c28969f2d1c6228b4b8eaa2fea5a3c74b16871d3c5ff4b3b841a0c8a59bc54f0b6e3bcc417847108de25e465a4b2f96463122595cc9d19492c9e3a78c0296471d2c62b4a3980ca006c00e801914712c7e3a88b8a88c7129425384ef08c52c6e3a88b7c96270a8c0464a3d821216b2046c06501191ff6414900c82b30b5c0ac407f842e01fa360c5510d8106fe43b81be80bb0b5c02e47fb858a28f2333c7fb01361ff2331c66300e6199a0d4cf0303512c3e06c8da082b3085c0ac407f90ee01fa4d7c02d135d2b0e02090be8d830b1c36041bd8b7a06f20dfc2d7037d2a5e0168fe880bb21dc02e41fb807e07ea52ec2c722bd28f61988e629407028c8ac42678b7a099a4f4c34d232d25be2f190e491b7107c52e45e184ca1782321c29d21d1095e0e2825686d3031c32140ad894a145c25440a780ca006c00c801d1479027e0638a96811f01946e1408d80363c82045cc1518be396461240679252275a032c08f011a022c66a85051646027c5a38065161e0cc458d8cff00ce22b45a540679646027c5a3808f011a022c66a850500ca2c3c1988b1b12de2d3c5018b3b1c422c9c1968ea9165e0da45958067166e18dc75e89cd13a2087c52b88e51c962c7a032c08f011a022c66a850514062cec7108b27013e2d1c1b48b2b1646019c59b80ad069e2c6c58782c50b9e03640538b4b00ca18dc3ca87310e5e072c21c8fe11d49029e053884b163e211466a8067023d02b6053809f168e2c8c05688db1a062d2a46dc08f011a022c66a850516360b145018b3b1c422c9c7548b2f06d22cac0328ebd0f2a275c39888e31d4d02b6591809f168e2c4c047808d0116335428283af19fe25bc5a188ad169e01fc5a58b1f1dc2344a053ca0316763884593809f168e0da45958b2300ce2cdc1ac8ea9165e16dc2a780ad169e029c1d78cff168622b45a587dd015318dc05440a7813e2d1c5918359014d02b604f8b4716460d644b780a6813f027c595915d1585027e591809f162627a45a580ad11b527a60338b370b9a023c046808b19aa141403286370f2a27a45208d111ae6226c7148e4916360b14587808f011a022c66a850514062cec06c8ea50af202ae0e584390e6d029e05580a7011a3832724c08f011a022c66a850511ca2c7c7418e489c53023c046808b19aa3a4428249e980ce2cdc2e6808f011a022c66a85051d2220d204fc9e91696019c59b80650f2a2b0c59585cd011e02340458cd50a0a0cf45018b3b0e5e10e47148a411cf6027a714c08f011a022c66a90510a092b0e7108b271406379459d49e996463b94056c0ad015627a47494a7788b6162204fc89b1a22023c046808b19aa14140338b371586027c53b85750af220b431a86391fd20bca66aca03167638845938e9916460d547548b2f19aa2d2c75e89cd043e0da45958e571cce42a407680650f2a1cc40f2854f1c5202341088b0f1ce63952733ce21164e3a6459183551d52399c59751db859a0c6a8ecc34707aa0c8a74ccb4714062cec8ae8d951d3145764f488da9e470ef47e24ee38c6e)) (q (ReplayFast.packedGroup 6 0x4aec00d4afb81362bea9d2c1bf173d4e8e7258e0d274306fc5d18b7116a62e3c10087dd066a4e7e1de8e9f19114b0e5ff8c2117462da42e392c2a73b1d545fc5365a6ca30929cdcc570c6e30ea9cccd111cd54e5e4319395a61e2f129c9c85f17d21e645f55391a17a21ea99bc0f7205d346699b8d190b922fd29c7c7e317d14e36046821d06514e2e291847ca7032c2c9c08bd2a71343a437e538797aa06fc5d140c7818e0112872d0e517454e165ec8bcf0c6e2f22944d28918b9438e8718c16a7074d6443d53819cc22f52150c045008e0a829bfcbcf0cf62f2a9bec34905fd4dee1b99379830604e29bbcc1f1ce62d9a9bac75716a14c466058c1b173a36445b14f439e86308c60985bd16d53d0e9888f42a6e70ddc1ba828904914dc65e5936511c91fc63f88894a6df38445d7536d88da1c349b5c2cd1de54da66038c0b23ca2fca85ac16f21694d9e7818b34a6cb306c31b8c06a5634ac45c85363859a2efa9b0c0c300894d7e1ae8a60a6bb0ccc19f8b54a6b72f446448bb8a6b31f745de8aff17a94d5e00c801b2295072610481c8a6ab309460a8ba71b222db29a9cbd511ca2e8a9a8c7a523794d3e0f382fea69b2ee43a58bbca6971d2c5f553498a423bda9a3c1ad21314d161c18376a68716bc0618f18a6832fc499fcbe11ca62f9299ecc251c22300a725cefd1c954cee1928323008a083c10e5339877a2ec299bcb5f0b8a2d6a99acc3d16d6173c609533397b20ef45e053318566208a997cbe71c1e2fa2996c7dd0fc63132995c355060142ee85d8c1ca65330945d38bc1264f3abc5b6532597761e645de532397ae23945d24957971a255c5d453218c9a01da98fc75518414bbe98d92ef10bd4c7660a854f18494c6e472931997463b2c5d05317971e3954644530d81324c3298acbcb01ee2d5a183d229060d0fe61fc83fb0e014c4e5e48c17037e2e5a988c5d50b762d7a987c383172549561529254a61b026c1f752c985724b228d2d1a506094c2e5dc833916c94af65eb8c4f18b6315495e8ba4a6131d64602530790c618dc6078f7f18214c1662c875717194c0e5ba93018eae2f52957cbd718ba4abc5c452ff8b8a16ec5f952f3a5e6305a97ec4eb0866117a823cbd7189e31545d282c70f32411a97dd22906094be65eb8ba5058e0dd297bcbd918be06fc5d352f58b723aea979cc050b72309a978d10d14f94bbe5e9879917a94bb6629879918b14bae5e392e98eba2dd2973cbf30eaa3042972cbdd0eaa2faa971d2df201206fc970cbc70eaa2f5296fc11f17b533ae6758a8ca5bb45ac5f452db8fc622126e1cdc317214b662f192d4a5af31445e08ba7184a2db43f18eaf1d3a221296ac5ad0b564b4e10e810708f60122968c7e318a14b3e00c8024a59b312c60292cb8ec23162964c8b1104505160628144a58f2b8c43052c598961d3c60243b380e601d41d95005a00a312a961cb8717fe2ef45b483f118414b0662a92bf8eaa300295ec79923794ae657192b918914aee12981c8a57331443cb8c56a56f312c3af8c58a56b30343a88b7aa56721fc43e87dd25254ac65eb8bc9145a2d5a957c07f17494ab645d8822a5570f8c1f0801aa553047c70652a7a53e039c0f08076828b058c0a252a5823e2f62636cc6d1802308c2df8c3c9adb0b1c6b652a39822153c61052a18e1a303a8fcd1f917014a7e914929d868e0bfa94dcbcb0a9e2f22801d00318194a66601875518ad4a5e1ab82fea52b317c612867b187d4a1e9438c1ca5273164610867b18754a462368bfea51f3014946c75518b136263828d88a517310460b85b7184d4a26611867b18794a1e33d8c36a00718dc61b5001a00640045ae85c31815400e60d9003180d4a161628316a5072ebc3aa8bbca503217c93fcbdf24fb18dc5f2509b893613bc22f486b90d6257c1e1909aa4f7320c18b514ba29627e293cc07300ea0ed21dcc3b9077631fa183c1eb06a60c1a518c01b146141e645d9078a4ef0abc93ac3d1082d49ce0d984148b2b276c4b885949a5316242c180cb0b6a34a417852719cd615c42a88c18a4df13bc2a4526d812e02643ff526b8aae19c42e08598a4d30b544af526783be32fa932c1e7060d166e098859aa4c71ac4357808ca08f0e0c8de904706e949864958136a4bf1794852525d87c20f8c00e40e98b0e2b4c0744fc1803a11ec7e0525b81b22f143608beea4b317542e88b5aa4af0f8c0fe52558532208a929c4ab086d28c600c801d1461494608385b2a49f0f4c047834707a20874193524d904a207413d82bca4972514479524982d606c2526c01d0032006c52652478fee2c4a922c4bb0a5213bc21b5243874206ca473c8e700993d1610e8107041e3d1402242c1846608c413b82c0a4830d2459d523f80ee11742c1523d9b9a03ac03881f0a47735cc7af523984ee0afa91bc1ed23221cd27e0cfc10b6548d623c85b0a467372c36a52318a9e3bca917c297057d0dc63f58370a45b175470c522b8c5a1862914c3a1073e01da913c8b71aa148962f385aaa44717cc49652218692464290fcb5906722eb2648c70319221be290ec5f31cf1486e32c8dfca277077417f512d86b23ea65d98fa916f90aae5208d7307060b1c15588e486cb29945318a1f12c20d943c44e0b948228fc6b98d092216382c89d87df225944ee1e08def227623ec8c74e0b947e) (q (ReplayFast.packedGroup 6 0x4a1ca62cdb51ca547cea21874b0cf62ac45a08fe110a64eb2666d4c517ca53145f791f3298a53945ef8637199953961ab94e397ce4cbe3a88b76a3e74cbc8f9858d186e20fca70c74f1bf147ce9978c41187e5314429934111c247caa6dcfc914c54cbea62932f107e17b4a67d4db17cd0596075830106060ecc0b2532fa98a2fbca62932f299318dc5ef532fa98a214c9978a51298f34249a08bf0a98b22dc6728ce3065a0d641a794c5187e30dc5e78c41173a2e045db91f914de0ef46a78fc4a98b533ca6294c70c6e532259bc331166d03ae062816301d5537e3a88be6a9bb2e348178b72996320b46588300a9b71d3c5ee4e8b9d163032666c601178a2f7c196811f06a22f9c3828ccca9b31d3c5ad488797ba2d6406c8886a9af4e5c52b89610a9e2f82a2bd3a317a133365f88bef1e26392c9cb930f14ae29444b389611a1233d42aa916b1f1221f41b983751726515c3f78429213e3332a6ac70529a7110ca5e54d189f213c441354cf9aa2533608f94cb9b0e2f42a64ce4b298a047c94d8b911b86345c5ab54c798be30949998e4b15722c145a48c4917822e2c94a8ba70e0a0cbc59b54c5823e2f22a61d49117f153066028769171952fe3b18b8ca97b43542b854bb8ea22dd2a5ccc370ea22e02a5bc32f06762d52a5ace4b17224e845d454b381ee122aa58cd7310c94e8e3a78bc694e738349d18c4b171a2f0c5d4832f14e552be9c38c5896872d0c62253a58e964e92a56cc570fba317aa55cc450fba312aa36d46d16d952a64488b6ea94f0d5477454a5a6b6312aa51d32d0fae314aa50c6470be2160aa4fc46d0a9e50f6100943ca59f006c967549da6c22982a4dc755180927e600c89f89d5b3ab4625549390ee510c7a3874b15622d0461d929329262ef2a1ecf2501ee0cd4a1e89e2a9331da45be517b859a45eaa4bc99b133152562dc85c716b9237e23688dea9273f8457f54918eba2e029a0cbe90fc64d02a47c75d17094ce699c8bc898d731ac613548d97fa1f8c602548b83ee312aa44cc0f0fc6305aa43cc030eba2e2aa42cbf329071d745bd548184ee09f420a547f81ee0cd418d547d87ae0f6489b4e298c6e38a2850d0a1184543265ef90c9172551ee60f8ca516cd357e0f58d5e82cb09f40b28076999b333409c5479976e2ec45c78e1d16a951de0f3937ca8eb14942908437012951ce3ac8bc6a8e34dc45cc49f186a627c2583c70d160d51be5f3885f0f4a2faaa36cc15184a379c5d3546b8ff20f5c44a546997924f5c7e28bb0a8cf4f5c71854658ab619f464154638ff20872a30c33d14dd517e60a85bb184927e600d801d13f151769d38c5087cb026404d87f707ca22528f9d32f20064e9c5ef91f317c9516e0d786fea8b34c3c430545799962e4a901c07124054fc61eb93f0835306a485454558a9e3fca476c8ed1345514e1be8874a8a3176c2ea8c0aa89f18d42bc544d973a176c5a9544b97220cfc5ab4ff39f923fcaa24c82d0ae527de2ea8b648c8b018c4fb86449c5b0ccc71654478c76217aa22c16902d60c02a21c74b184151064779269a10e49a4463509d833e4272a1fc2c712bd3a9e15987f51d4d50f64bc831ca4331b9490c43a58f960e9443a49c9803a2722a1dd21507961052a1cc01f01d550de7a98bfca8570edc1de8bed28562efaa1ac34d1bb22b3c150543397960b1c5cc5431979e0b1c5ce542f97ea19ec5fc542d814a028c36c542b99820d3403742e385c615d2a08d41f282150a61db942785760d4c45d92290821509631d87ad10bd39062bc857101b63902a11c399269d50865d0838317a5507e3d7838510c1507649a88eea83722ec4695419979e23945ce541782d61bfaa0ac5db1619504e08f8bd0a28b00648a254119e9e40a2a07c9bf0a6d50369148412a31726fc8c5540b81da049a99dc34708f211dc9278acf267532561c58c949fdb19048ce8862934f142404e45919fda109423984b7136e269a213c50d0b22109c2395409872e21d20c6c8af10e905860c681610361501e2a285e90df14f9e323853086cb298c1b293e6a4b349645ae85dd17e550169278324a46f01d491b5221a4420ecc9be54038fc62f4aa00c6410c7e23ba4f8c1eb13e21cd2901c0e724054ffe1c182c706e54ff619e834116a54fee3478884a7f30e0c70253f7a65a21f29facb9527e71d745b853f18ff20acc15353ef8fee208a9f6c7f711294fae493887ca407480c2c453e9841202329f3cd731efd102e37c840b0df544de00c9136a643192499053c987964f229f2c38910c54f8e2fe8582a7c307b48d2466d80ea19b29efcf1317e14f76605853517e54f6e3ab8b80a7b31bd420a53d796f608045d853d5809201142d853d3970e315c6228bd517462da40ea833b05514f466018b8b0ed231229e7cbb70c6e2ec29d3d3a718714f365fe876917094f2e1278076a7930acc20a53c7a78a2fd42e98b5ea78b16e42de8b5aa7872fec60685d316c94f0615d834d081d38c65d88e3116b94e3e9c7887aa77f2e5c0ea8b7aa77b03dc76953bb841a0a9a9dcc54f1c214ede2e28be0a76b14642938822a7672e8c61d8c2118224e6c5de913516d14ec65dd8c1f0ff62d9a9d7c7e317094eb6996887aa6631fe44529330a7574cb475f514da29a2e3265dc79919763dfa9cdd39b18214ea65f3879b17d14e9e31b8c0ea577) (ReplayFast.packedGroup 6 0x1d22983c2c70a9e23948898a572566394c03689d112c22a945788b3520fe41f4387871111913eb60b28af319fe22841a7883f0b6a22e41d78fad172e2e745d48b5321d618dc33d94c49f5b05945798cff114222e41d78fad17922f3c9c2929b17b62f545ab867b1c3a1f7402c4fad82ca122c5798cff114222e41d787171f5a5424429930687ff0ffc1195307858e4cb4987854f07060b1c9839511274e1c3489e8f7eaa2323946ef8de6a61f30ec5588afd27364a4c7ef8e52a60f2d8c9878b669f5b0e0c6058c17182219ec3ee887b14c635cc595c853260d2bce0b286011c963eb435f8af317b22ae45a48c15184a2e9c5e08b6d0b7a0cc407b884f18be4ccc8178b2b12e20dfc1c08d111bce4d542728644aa1f0d64666550d982e2e5c5d88c1126722d743ee8eaf1d3a21f2a77c3bd246d4c9e6be93a0a2f70d6488b4fa9a2f6305a579caf3117220e46be85f51bb52bce45c8e4b109e214c5798c0717962ecc5cc8c2716be0ef41c180d906620bc44b18c8b1afa3ea2579c84f1172392c5799327163a2f2456c929b17222eac5e98b5712da16f406c833101ee248c4b889db025203cc2338ed30b3e2a7c47d820108da239a993c84f11722bcc8bd854f1c964c9c5c78ba116a60ef44b685bd01ee25c44ed83190b3e0cb423688430bea2e52993c54f11720e0c9938b5517761c3441788e300c235f45b953278706153c45c83bd16562d9c4b68971264e17d45ad8d7d29dd4c9e42191dd065a328c5a84b2b81b20cc459552378fc625b4531887ca2f7392c54c8b2915ca2e5c5d89339181e52245ae83831d5e0cc44b88e9b1136260c4b68a650846332c9ff8559110a06dc121868d0d1e3202579ce4b17b6305c5d48bc322f62dbc1c185f50a8a0cc457988909f5b059491b8bd9187e30945d38bc11f5a315ca868c5f1a4e4ccc5328e9b264d54364508d7d2a171d5c5c552379f5a213c4299236a9b31f741de887d14c6260c6b98a6507063814320863f29b14d662db854f0c6e19ec88993591ca554266208c17175218dc4728a5713a24c866f38b6ea46f392c99092372a12302c60b8b971822303ca448e53070623847bf55098a9e5414996950714c635cc4b6945d2635541e7298c89176d541662092ed18a61c3471453f9a7f2305aa81cc212a031d5c5be4fad90a63eb29fccc0b172e2ec499c8b5d1a4e3a747574fad9c96213c7d69321979e2f2c94d8bdb17a64c3e33d8292a46f4d945d98b99184e31ac9fc4fad82ca213c377ce7d023d05965f7932109164c3c7d695010696365c41f81650bea1bbc30f92fd10a648dc7ac872eaa032f142459321261e213c7d68bdf17c22eb45f890bd0a9e0b346448a6312da53fe4298be8a9fb1d5c5bb4fad909e22d47d694fb25d6527e6cb94fb229a3c4c5ef8be1175a2d645ee949f16ed53ee0f58357232953e63ae8b72a9df1d745a8517b98a61c348bd530f978a213c99094ef261e2fac5c98bf1037e0d4441f85f5268153be42994eea9b30a2c8de88ef12562544a6c54ef978a392c987884f17be2f845d68bf1217a2fa42a794ef191153de1a88ddaa61f4c8445a884f1f5a4c3c8d694f597ba52ce3ae8b76a61f213c7d68be11c9622d441d832d178a2f7c5ac8bdd175a2e4c98794b2a6434c845f754f18eaa300aa77c96d14c5539e3aa8bfca9c32fe49d2c75518754d063aa8bdca3e716dc8f953218916213c5ef8be50c6e40044298be117e2153c8899340a3e718dc5f08bad17e2153c8898d269dcf214c61c4ccd8eae2dd2593d43f14a12c8e7739396891733342458b270bd631246688b22964f122c6248ccd23e62c9c45c8c491bea2c8a8f9c48b189233348f98b2318922c9c7d6c8b50bea3eb442151f389163124666889f107217d4593448b999a122c6b4932094e71d445c3448b891633349908a73188a2f445a58c45117217d4427884318960d541ac93a494e7122c7068ccd264222e42458a73069e210c2fa8b4694e7122c5a38705199a4c8445c848b0bea210c196835506b2392c42791f3296a20bc53988e314de2e1a990d32117cd536674d82cd1e5625841b991430bc20814772534b90a64cb26f0cde118414c86245934a9df317d441f4d9188ca14ac24f448b999a22d4a73832d29de36441a78df506aa0d646b48e4b1b0e2f445dc8c1d173e2d945fd80f70706122a6c8cccd116a36442f588389b232f9c66688b51072539c6c88351199a17d46c34d91999a539ca778ef917a24a6c5d58bcb16ae36445e385f529b136462de844308da1d747928b7513b60d5c6888d9117213be65f38ccd29ce53849908ef8a93352645fa4ef99df253664278faca64353bc382832d1cf23eb4a7894d89f5b22d42a287010df205b499081b10132025c7d694f3904e20943dd8800a9c33334a7394ef0d7e53842fa94d90e0a0cb442794f1a2f63c4ca788e4b06ae361aa78c54f0e0a271c4b88ca50e9e2ebaa77ccd10bea3a2a7bdc2bb046608d40e191ff03e6106413f8f7aa87b11b4a1e517ba1c630146138b6f178611b48bd54e7a9ce3332a76c33116b1539e45a883aa3e71d2c9514ccd909e33348f994e729d72fac3a58be6a3e733348f98c9ea9d3230441d54e786aa0d64954545598be309494a9454a3e73334a7391f3165d539e666883f0bda2d3a8f9cccd1d5a3cdc80091f329cb18dca558c1d16ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2dbc7398bc2a7f322dc60393f92a8f46b408f54dba9b64e42515c019003a006c51555438fae303aa6bd4d72a8555165d7874f1771550e4248beea933526460e44f389e6152aa6bcbc5058e216c16b8bdf2a864d94a6b55438a9e54c45f255418ab211bc779553f82ca54dc424816518b6214ca9f40ab81b2319405582f4aa7f05946098bd7058e308c2a7896114ca257c5288b01168a2ad4627884f18ba0e0c4308c9522d601b43d187a1205154f6511895caa77101c413553988b201daa9bc70d223d37ae2a08deaaa6b036c31c8572aa671f747f95075987a308c2a7953120e945f62a8917c91e31fac47854a390ee4aa28c7cdef231d4ace43b92b29e8b04247a253578d7e0172915c551245524061658900a4f7200ca514d7f873635fa822c31901f603e493d4f039e0641128bec02b22f906a62db81a88a5b3c0c2964f7b91763dea3fec0410ff910261a3840891bf16fc46f5311a0024c420acc87702b122062388880a4331ba490c4ea7803a4d5a6fac8b71be914ce2db853280ff0b5c03f46eb8dd63a9a724c6231c913fa645d8fe8806b0b1c01a49018aaa24029dcc5b927714b263e592c8a68b0b1c9a25277869a49da8fec4f923f9286e2df8a1a874b22c41d2546b914a51aa74cc3d11d31269e26d89a69aef0d1c6bb4d199062346204ec4db013946ae2c091aa946f10cc51b406585020192a98c2c70c6e54be89e88e4aa5b2f5ca95c75317a954a60bc8138aa431d3462554c18cf63d4a9e6c0b126e54a8e89e939682cb21240b24b47968e2fea5a5cb47169521c64388fa30025408680092a318422da494990208ec31d845ee5303a982312a976c8271ede151a7aec74b16c93d26178943f12c53c4e5dc8b730ed22eba666d3cd1885122e7ae8c0682cb059424585eb109e35a441c883f0b5a22d419680ed199a0d2c1ab885317e24cb498183e914ca3a6c81794dd1b431d5c5de4ccd82ca122c2f5883f065a20e445a8d69109e3c4c1a8885325ee3684a578ccd037e2e4a6d0cba917b60b1c6d04f1382ca122c2f585ad01da20e445a883f1ad2213c429832d17de392c6d08f131789368660b8ba917b62dbc9768da089173d24245835506b2213ca908839116e549ea57811f199954867a4848b02ca213c1ac83550bda4baaa82c75d18054bae08f92ea8917122ca9081651e92122c41b8853113a16b4076950506960cb4a92cbc517e23c4e7898bad25ba546e74e902e8917122ca828165107217b49d25505aa362fbca90884f107216d430088532a09546e4299525113a546aa92c8530c0220e42da884f2a472fbca82d50517bd548642788c0aa372fbc300951aaa2f2fc475e805d17922f3ca8b9504aa372f7ca828be52a2f173c5ac4f598e5e3d6421b4f4982ca122c41d9517116e3d2475480512a36376c204c1eb26fa102411a551b907622dc75480512a36376aa8fc75d0eaa2e1aa8ec75716f1546e8ca81eb046a08c41578214aa332f1ca7d92e8aa2f122c0b28ea91e9247eca7a53a5a9f653d27a4c16510763aa4a8b88b725320594245883b2a2e22dc7548853107e16d42c68f4925de4e946fc52efa5c218dc80492ef07060b1c52b89d112ce3e7c06c82f51d9215e27a4d5171e920592a8bc83f0b6a18045ef884f10a62fbca82cbe517e218dc9cb8a5714b2294452d89d1144634247668d330f4e4e3c5f486810e1a1f8c5c98bc51a1221f4a1f83bf16422b742a98c7f136e439c579c2451c550d963aa8bc682cb05945798365274f22e46ac436589162bcc0b28355232a355c9d38365187e309462f9295295a21ec53283c7011603b4a828bc119fe545c6c75505982a153c61f85b7198b39cc5b643658916059457983551aae4e9c9e7836526ca2f2c41f85b5184e30843ee8c1b15d22cb454e87170c0217dc4298485183e1e643868ecb14b2294452d8a231a123b343c3878925661e9c662824520fe439c77554c58fba2f2c6448a631ae6217c3ca8d952a010d96245816515e64e9ca82951901530d5441f85b5279e153c6ab8853265a4e6c0548c39179e1c343cc835506ca4acc1db8d4923a607ac9ed40a9907e16d42a780a8a73730ec9cd9293298a2da2a8cd5050916059457993a70e8a4f3aa82c16515e64e9c9e783551aae2f6ca20cc410c6e31649458b4d16122af42a78b6f10a6541462992ed294620ac1698ecb1dd6295c52c8a5113a2288c72d87870f12035c26d841f047a51029e7c3551aae4f3c60b5517806e54561fb950783d64df29e7cc110fba301c605867b10f6298c50f8d7315ca2ca454c8bc91fba214c60792a10f321e2412283651c87156c721519583ca46527adcdef0c6e16dc33d8d331e9e06a23a2c54f20021d145e78bd517562d5c33d87dd1eb621ea3a2d0012a2a1f74a838a6514d23b343a282cd16aa2edc9e7867b1d211d1653283c71d36153c4b0911326b24f3c5b183bd01ee167c3a2831eaa2b4d6461d55138eae2dea9d3c16519ca2bca7d6c4f50e5d2bce0b28af319fe228445c8fad17b230546128ba718be4a54163854f05264c3e4298c509f5b05945798cff11420d3c41f85b511720ebc7d69365179630845968ae918362e649b88c27058e0e0c3ee8a5714a2296c4e889671426342476692b31f1221ec88587a720fe23fc4d48c1b15d22a7460385f716be121406c8e1d05ea20a421390e7036a) (ReplayFast.packedGroup 6 0xa5c10a43eba0ba2e22054c3eb040e2534424870d261e081c1f5894d0ada1ab43828cc50d8a2c3c5e58bdb01522f42362c6ad0e1a3a0c36293cf1d221d146204e91a6b24782741c705193e3ab460e8c0d0b6e5392662c20707d633942b64b23a7b630ea4a6c56d10921ab4672894d17962f245ec8bdb1c1a02a43a2494d90921ab467281650cde25345878c3f18be315ca56887b14ca0f1c04580ed1b1e1d2c62487571b2e54545c54b0f82ca21243378b0f184e30849b287dd10f6298c6b98ecb0d892c3e9e78b0f288202a642480a8961f4f3c4248c9f0b6e3ab4a72874b26964e6a4a6c8490d5a33940b2866f129a309460a8c3f18be52b45e0854f0b6e21ec53283c7198925363568ce5109225346138c2126ca2ecca2194c518392536356816519ca19bc58793cf0e8a153c945894c961f327c75694931e6e2ee42a782cd1ff2349a57dc49b0e5d25368198bc28d5b0d546ab461d859a48222b6c1650cde2e445cc8b9d0ada2e8c4278ba90fba21ec5328a6314d235cc7668849078e27445cb85b7174e3d6c31b8e908adb213c7ba43eb8ada1c34591856d040e1c140b2884f15f60fac5c9884917be2f9c5f0861d069622348ca91fb042118763828be717ca47cc5f7456d978a081c5ef856d0c3a1ab44a68b991b2e21244604af78422007c57b494d8ada18740b28afb07d62e4c6c78be501da153c33785b70b3a0f1c532939117e11ab65ef894d02c91876424861c8d5753f45f5461d82ca1ab4355856d0cde18745878ba71472315c1f092412a152c3e0b2866f0ada1aac356861d161e2e645268c2107c24904a804b0f82ca1ab4355866f17262c3c4e48c3b07c249049ed4b0f8696153c31b85b7014e0f846c780ed0b3a276c4abcd111ae6271c7418cb08c3b2f845f285b7175a153c7198b588adb0594427884915f60fac3378b93129a363c0ce821d0a32149c5f78d8f111a0d2c5f0854f01da20fc2da859d23a6276c0e18d73042215b4110861c929b19bc8008b5917c2153c7198bac8adb49f442f4219842207ac8e942078c020b5ca9f866f1056304c6118ab5168a2f5c2a782c712ae1a6434a8697226e317477382070e0a1c346238c4f2212316c1c1821918aa1f74a6c81bf10f62efc15789e9069a2994531820d01da08b44b383c71ae616740e593230ada0bd210cc8bb05661ed43fa881e840f0b1c61190a11442295c424869718ba1a6434a91370a9e19bc62d82072a663152103c3830a9e3f244ed93b918020b1c4af896314c628441428b01168a2ad445d82b30a8a3cf441387d50fea1e544428c4f10ca1e241de83c10c7e190411e824511ee23cc814894d123611c4587874905ea08641034ee790562fb24abc82b2a6e20ac5eb9075182520aea9f882b12ae3b9c3868b229dcf1a5c337937110920b5c3868ee727f24ec445c8d7d037d4bd63828829183a311497a8bfaa7630ebc42993b0a8b306fca1bc35910854fe638691e0a6e31c34a7f530799d24ee28f0c85318a5255ea9f882b0d2e1a5434c866f12ae2f6c5e28bc923c22f2c16b9307178e11b42dc92311c960d3c1e88323041a4ba2983d29b0bea3ea45ea87dd10f621045328efd12c1406e3a78bd092af21244ab4b3797ea1d3c60e4957858e54fc41586970d2a1a6433782d7166e22e47738957184a317c2a78999138e266c53193b9180617d47d494ad110a40b49994d378a9e4f144cc8ef3133611b48548b5b075e03dc5d7495785ae1a6434a86970cde2cdc7738d37117219bc4ab8359108616d437285f500a2406c52682af082e023c119501b858e153c779846d252254cc602495787060b1c16b81bf21c6362c4ab4d3787060b5c59b8ee7058e34dc7d4901a9a6f0b1c6138b5f075e2ecc57f8d3700d1406e2a793c5138e3bcc531846d180a214ca1b4fa98bea15148ee8f7b809e3ffa773cc15180e22e47738cff2a193b9e60383af10a63ea26a0c3591ef6477259bcbdf17c2153c16382d717de26644af899b14a24ee4a2c80a70f2a2f7459594db17e12cae45a85451a8120aea9f8b370e1a21244158b2390a62f4a415c84f164651c4337882b184e308461287dd1d7e4dc2415c829109e2c8c382870d28e22cac388870f105619bc77382d727f240049838ab9160a317c62b94ad16da3aec43d8a651fbe27441e3863526aa396422480f120354c1e80082d72a1218dca8893070fba2da2595c66f1816305c60887dd10f6298c6b98b2aa8e30b5c7bacf75023d51567468eaea76331441c193b09eeb22dc1ac82bb1f3a1aec0cf8f74a7f33124801951116c92c8e5e2870d0d8a21245ef87050cde2fbc5f2882905ae16dc31b9397164645b452b802f13a20f1c3fe85989e232094788881e966f54fc33782d729ae2cdc42793f9184e30843ee887b14c635cca38884918494fe6427866f2a9a51545ed8b5710922f3c2a7938527f15156aa6884f166e19bc424854f28aa552c61d953318815156a569454aa9b213c59b866f179230446058c170fba21ec5318d7310922cae60a838316552cde424866f166e2f2c94d8bc9179e4e144278bdb16ae4fe62db8e1d226a27345d58d09043e0d3c4678cfd21512cde16b88490cde213c9fc83af166e309c6128bb326e2238457f4b37966e2d8c61f8bb707061fea59bc2c72a962ae45a48b0518be2db49998b371781552e2a79530aa93)) (q (ReplayFast.packedGroup 6 0x302c5fc93b91835564e15c881eab2304ac586558f9dfe1052ac6c53b1041562e3a68e1916c93f468bf8fd0a7770ac49dd53bd984a2db45d38bc1067e4ef2ac4d1df18d141469ae905116a5561e0f4822cab0b079439a55838f3229645118b06ab03315c5d1838317a93ef60d28fbc91b7236c661809caaff139427086ceaafb013c251557b97422e8c7bf8ba6852b0a5412b55418e1e55029bcd37906ed55e63a98c4caaef1d645fe4f57856a3d5a736c52b1cd955b63a9956caaeb1d34ab9c75917f555c63a78c46aadf1d34624556d8eb22ffaab5c759145555a690f8834aacf313c623879b18b555963b2876716f153dea7b883eaac717cc68755618eba2f1aaafccef1bb555762f9854aaab70d646ab5559997e414c0f7807508bd48f691e8a609d6b2f2c5e4929b1d69553eaa78bdeaaaf1e5439792b89d8b3b1443d55558dc61b9c41c5321984e2ea45e18eaf16dd38c67188c069fd7305c9908c269c272fd45fc8bff1c262ff2630ce1d173120ae5cf82c5177118767f58c4082cb2aec30e869310ae05923a2c5eb19a1187655d88310c3a215c415874518c2445e45c8355222d3dee45c85f5286e3deaaa9c04f095155463868788aa9f2f845d68b592a9b153c562554b8fba3a7a30ecabb1062187442b882b0e8a33946304405940a2934515850521f6451407b85bd01b20cc402582c504021012a9fcd411e1154de7b38df29a8301446a0427984f2209aa99c27f03e5549e5158b378eba451230ecabb1062215c41581650e8a1a5434c8c61166e549c30e8e0caa4f2aec418882b18c2542602893cf1bb54fa645c8d7ca7630ad40f4938d80a208d2977d2e30e5e13b403b4069858a01a2975cf5d16d14b8e399827f0e5d2aee42780a887ff2aec9a940a9a74a02a41ff922710ae549a1ffd3a507fe39f442b8ce525d50ffe5a7885710a602a40b286a90d4a19bc9d28849251e0ffc6ed938106b220fc53285b512ce01449e792e725c6072c11893e90ad94b8e725950920124a0c9778bcf16c60e0c03443ffa74a02a442b81650d521a941a783ff27624b8a1ffc34f107e35f42d2805113d24e3404683feaa4f3aa41aa83592a4d549606c82f4a61f0acc1e8930ea7574eac42f5523955a2be459e8c98aa332aa457a8b391931545e292881caa2b13e43e8550d809201142d95509974e2f041628ba717822db4a72c3311d49536e27c872ea9930ac41068232a74b215c0b2866f01525324a6d94e529c6214ca84832d274a17b4a9280ed0b5e11945f88f3514ca284c5f48dc1175a542e1008b76aa133aa49d254e5a9b653240548d0f06ae17b402886c5299d536ea6480a910ae059435486a506964ec69d885a5107d532642b81650cde536c4248bf117de2f9479a8a631ae653249cb54db90ae1804424885329b6545c95254db86a220fc2da9522a9b30df46b754d7904e207414d82bca98b1d745ca54b59b0e2e7aa4fc79b1741524e084821c9ea33c640858f50a8bb218c430945d0f36400a443c88717cd51c63a78b64a88751045f985cf16b551062e585d916b9152e25384a509de152a9fcd02f17894f3e1ab86c4a763334c0478d8e96770f6c59d539b97d61d863b08be6a6e307a439b53658dae37247a9535981b210129a5c2ed03d21cc2023c045008e0c9a054c83110ae02a2987c417082205ac0d952f588a61cba74fce9f10f912c62588862a5e7435470e5297884e3702945cd87181949f662594ab1ca54826a858c56a3e707ac94b4a7193a225842b882d1059e29c28f0c8db0e55469e44e8e5ca2f3447c539ca731889447e3a586968627153c18951098a82209a83ac7c51e6140ce03881ed156d403e3ae8bf89ffb1d745d74ff9a34e3f263e28fa29f53544c6084f758eaa2fd27adc2c920393b9e24686ce91db013447684489d5b0b144b04e8b8c7234de0d386d28d2f1d5c5c1461d82ca1a6434a8b370d2e19bc30e83551d5a37849a68f370a9e34dc97a8e829a6f22e488b461d82ca1a6434a8b370c3a34da59bc3551172210492783230dca45e49c6461d82ca1a547738b3702ca1a5477386970cde153c30e8e8b0e0a2fec5dc93b919d22bfa745c54f1d06551230ecc4b25e630145e187050c3934de7738e8a98c31d1445c81650d2e19bc5cc8b9717523184875887b14ca0f1c9dc8b950bea50dc42094b498c31d145cb8b9902ca1a5433783af1f52214c7258ba10e1a34da3a2c1650d2e19bc3a28bcb17224a6c5e48bdb18c22f543ee887b14ca0f1c9dc8bc71eb60d2c77c4f5b8cde2f2c5ea87dd10f629941e38eb597562b145ab4c6182ca318434a8ee72a3131860b2869517a2383477393a28e8b2e4c63093711d6a05943378f5b272229941e3874506963be49738bdd27722f823a2c1650cde3ad45ef874517c13d6e0b286970d2a22d4a4f8ee7916a17d42a2884323123ffa75ac1650d2e2fc2630cb9317c231844298d8898c353ac5ef81650d2e19bc45a8d9717e21d162a78e83175902a60548c13184630f4630854f109e317494487450e0a311c4248c5b0c6e331488989db201e21ea3a2c0a9109e31746118bd718c2081c5d28745251230f44248c130a9e316c7418637177e0d1c4ab8a632982447a748c73d0b313a0e1668ffc998b18dc6888d731d6a3b8a587c971063525367198b6a8e8b02a45f646c583d646542b6c2350462) (ReplayFast.packedGroup 6 0x6c00e80190092010c2a7955d1489334e10e808d19a6141435f83f10036007400c80490086152c50285f3148a05948328fd2995b32b42f68a2b1e33006c00e801907e245ca679c34f07aa0ca2656c01d0032006c78c4b37995a52f21f8c0a72cb643ec231801b003a0064021808d116e34ec1f8884f1fa6339428282c5166e29347438845148a28e42a8862d244e28aca6a9558966f0fc46728505109e3f4cb2d90fb0036007400c804900862cdc5159555243a27245228a050c4619c489a43f1811a007400d8019008634ec1f88ce50a092cde046801d003600640218d3b166d0fc6a938a3107e205947e9801b003a0064522965b21f60124021955513921ae450286230db629342f693d487e322dc1f88cf313910fc6b2e8a2b140a006400d801d2cae29348a2965b21f6118c33d83f0acbb17ccafb565b875e029ab2cc8b519e5595e2f38f18aab355644fc55558bea4052231c5b50036007400c80490086118c89b874d0eb21d4cb2b44638b6a006c00e80190092010c23180250e961d544fc8a2b0a961294253845b148a28142de8a4d2aaa4f52231c5b50036007400c804900860874b2c8a2b2cb6118c66c9659145616d400d801d0032012402184a70a8a272452685c31409596eb2c8a2b0b6a006c00e80190092010c25385451392129410e845b1cf2059452286b90b6e16c452656598b6a20e450288b50bb22722b2bd2cf13f228ac25284a708b6151452285cd1391595641a80a713e70cb400e801b0032010c04687530eb64b3c69c89f2aca717bc32b911aaca3156438989c6ac9f1d4c89b550d803a006c00c887f119e19bca868a4cac9b161c27a8efaab6b56d411a4cc9833a3324086564b89de13d437f564999da039c4b756479b7655a2b22cc170c6e317ab21c0d70ae545f68be887aac830df4559563f905a0cfc17851cb8bb615443118835239615cab1ecfff01323efcb1dc6f90e0206c60b681b0ac73149425355ed8ae6305aa11c4b30fca1e1a8bdc8b922f5385e1a9942281bb2cc44278b4c816735cc68885511566217c2b8826d02b6139c47788d700c6244c4d18a292c7602cc06e82e12c7257b44e340b3801a02cc70b563b9a2215442b884e7138a110c21d87b12c72037405980b1138e1df491556399a2215c4273907d2bd6231ab1bc67b0ce22f0c4278bb4ac6b3bec2c3845d0cd158ce2f88faeac6358145b2562f84860dcab16cc5f0cea30cab15c9ed14ae299430986151e06582a7d8cfb118bd48f660d8c250c4e3062530ca61018648f2803cc2b200e2dfab14cc1b0a9e302aaf3c70721a9438e871884f1e833d04af38c06a7bf4f7c5e24fb59f6a2f02744ce8918bd589e6158c330f3630b2b12caa30aea300c2218c48ac4718b49f54f41abce3d02b10cbef0c5a2f7ab0fd3df1f895876033812cac371a7437c56199c8e348404c91ecac2f317ca56887aac270834767560f806a2f12b05c85f10c6137c0a892069a9f583c3378cc701da584c9cb86211df6032c9fc8d4f2c15584eb098a56ac1f179cb0780cb0b0a1884aea560f9e6a29944b38bef2c17392c5c982f107062f12b04c5af0b560674b05486f8bce20fc1a88e872c1221bc22d8e4710d23bec9b8d60f23d921be74391871e0a21bc9b856099d0e22b4b0494eaac2b4cb4b0a83e987d22f12b0aca652c273a6c9fcd3f9175958469a780769c8f179c7238cc6ac1f02640ce960d9a424892b05d1ed02161614010865f08c158264548e86ac0f161c07480c300424e2e663938b0b5d581607b85c32205580e0b28c34ac0303642e98574abff087c50d55fd8be24502afdc1ed00ed57e60e582f6abef22dc41c4d378c5234daafacc3b1b463102af9cc0d1856188c61b55f1993a30cc61f8623182957bea218bf90ba62d8a91ac69b246957b68c087130f6157ae44c82c90f6257a638a89c69e63067435a4d2d80ee0bb479846bb982a309461986231a591ad635a884f0d755796af395e50ae5579e2a8854f1831579664e862318654996914926500ed578e28d85270e01578622d8ad2abbf0d547dd449babba1cbc04d829b09362072aeec72f1ede209c24dc49b2085576e2a88c34abb30d645f855d7935e15d2aeacf3511c24e5aae9c56302c925262ab8948aba32f5c01a8ba4ab9f11940fa8748ab9b0ce45b455cb97c216ec5ef55b7975a2f9c5ac82cd2b6d572613d82810829571e0f68730a59f007496755c581ee0c6c3a0859eab871d6c5c255c196ae01a45c855bf8eb22f72adec7a10f4623ca517c01d0032006c51755bb96ee0d045ac41f98f5207e2adcc24506e556de5f08be9194a1c1c83955839336167aa28d58323915006a288b5d0b9a2d8a12bc2570c8608b28c7c139036e0dda6f7cdef2802463a3f8c8a50fe156d60e18214ab6723f449c55ad866656b2ad8c13906ed49761f1925d0032011aad7c1eb0e6d09ce1398258ab5b0b148d85017808200f480b8ae8ab571dac3b68b78ab532f242e68bceab4f1d6c5c355a3956e46e60f480768cfb19f48dc4eef98ee2fb2770cee117b9202e01e8eee8a0318dc2a78a41147e29246dd8d11043e3b347948e5b22d2202c86f86cf0da61404ad155a58822105c90a9229050205ac1da55a382f6044450155a18e9a3072acfc74d181956763ac8bf8ab371d645fa55998e0e38caacbd43f147d4f769ee8c10ab2b))) (q (q (ReplayFast.packedGroup 6 0x2d544ea8b66a32f2eb45f4870d2151275616289d4995332a470e8f9e995332a42b95175915a35f2854c2c525e5414e7669080990f19d4760488b8be248fc2c291110a3f038c04844d3858a5392219c5bd22ea42a2054cc17181630249ee8edc808f13b443380a9008e134c26a809b00460844191888b07922162023c0a910ce1e54427885702ca22f440c843309da4644914827f06021f4c396807701c205a48ca840f008e493c21a8c868867047c9528bd7179e2f24a2589d88153219c054884f02ca22fa054c86709da1e54af884d3232e135404c809b0a3e00840118433042200dc191810d076e222c2d588bf0bda02a482992c527a2217c52892039a124b72054c4ed232209fc03b87d30e5a1e4401084d5240602a23c8c72f0f2a0d2c8ca81eb2cce00dc0f68d611b2e043404885eb0bda179c2d38165086e219c25587911eb22274a61966b0eba2e345bd8b8b2cd22dfab35cc0517ee300cb348bf29c37386c85f56698cea1544b305667869600dc04b819b04222232b32d22f082d324ea2281b2962f15442e98aa30ae22c5c06b80cf19250c361868572acc71fbc1df887cacc3189c8988f5ea8b722eca2d506b8e1e41aab2fc3d907ae0072924c3f52491596e226849eacaf2da42e48c209a3334646118b6b0b8e300291fd1e7247d5956398872f03da117403b564f81ce19642c2540196d217546085335a8024cd2b08c27f03e157365b78b61195a2d7a92cd25916d6304c2e98c00ab6b217c62f556b8cea302aaaecbf90cea3012aaccc4b186e19d46154e51954618b472843cd879a0072aa1cc5d184632b4618552796de0ce45e1550dab9a2ef2985cadf261620d26acc8ad1ab1024e3ec8c54812302440494933926606aa04ac3531f7648a4b084093812a024c00e54f3a42a0f3420a53fba35a0144ada8232a7ab304c3168c30a59f1bfc37e85450bf546ce83f93fb18fd46262f185aaa2e722cc6608412a29721dc7e38f35228b299489bc3c72a9d441662d8ec518b943ee4508cfe9c9f17247274dd7ac36351c34e86590212375a81ec5830b0a115c0738076a04f17bc88d501597be17545ac4fd38cea3e2c78cca2b0a593a9e451869d1129362e3a68be681d311f4690802101d106c62a281b09abb441464841b18d3a3574b0d8701012e06c26aec54510a217a434e83e50b5a1c040c7801c9a731f0c6ca4b0f81da2c3a679c75b16ed2a6e2a88e20949b443c6749120948b2fc44278be29473265c5284a318efa184a517c03d007e3b4c56a4a2b90f60a4443f4a058b821b4a4fcc755175d27ce5e18aab17651bce6c9845b19de462425486f3205527be2e4883493d70adc41349e585ae2f9c5ef81d50a9e362c86449c9aa8630424cac3551419242e27b85828a97110c5ad450586960c02244cc0918222ec424587dd19590fc67df854a866f1e947af42a18f460e2443040a78c7e02363d0885e809355fc2b84043866e409a01ccd49023d00962f79014803b006c8a283f10eb644da00dc0a70033007400d8019009200944f78f1506a6010c0468d391d4d00961f89137004a27242448a3108c6006400e801b0092242c51c9655147e342415090fb140a0ce47c58c8b148235cc1a989e50086265401c808d059a322414789f911f63f7469c92ce80930fc489b89f30a0a00944e483f1226e12245188463003a006c00c8835148228fc6b98d09191601244f582a121f60b1450280f3003a006c00c89e5132a00e4424885710a628e44f78a2f11e23222150c02513921224518801d0036006415083b72a1927e624487ed1461012601289c907e244dc2448a3108c620d451f8d09003a006c00c86011a9a1ae41db82a121f6012450249498f4e087650186d280930fc489b8463106a28fc10f8a411a22006c00e8019009208748328949148a29342d885e52ad5122601289c907e244dc231801b003a00640248043043a023442784891fa643ec67992cf057608cc117832d06a6072c3ac874d0a0a281451589f91536334c522845b094a59542f28a3f149a087c4a44cd38c46154468b402587e244dc0128a4d2ad60fc489b801b003a006402480430bd240548d94025803a006c00c8cd3004a33ce1f8964e99a70aec6698a31011a229c1f891370036007400c8049008608cc11783532ad6151425188270e5a54ca669ccf310ee006c00e8019011a334c021914b057622ec2a28233045e53cc1a981f299a733cc1f8913708c6595451f8d0919a63f4c342887b0ea61f5482f92ce99a70fc489b84632caa290444d801d003600643638a4519a60aec8d94cf394560fc43ac913699a7007400d801900860234119822f065a0d4c1a681cb0a0a43ec50282c51d490fc61f880a694770b1c2ab813501e2033421188f912d50fc651d89c907e2359a656d1210d0a40f2202c55719a50fc600d801d003228ec4e485f1148a17d445c821d011a0fc4679840487e328c46568a4d0036007400c8a3b139217c4522854f0bea28ac1f8802508c605947e98cd38d0a3aea202ccad1ab235f42024a3b995a2934669884f1fa619c478c8a2b0d7e0fc400d801d00320124021821d0a9617cc5028a45014e188c4508d590a0a44d46ae8a3a99a7006c00c801d07e2009451887dd195a1afc5188f191456293433d846310f629944e883c719a645cc5028e7321f545ce6568a4d07e2) (ReplayFast.packedGroup 6 0x21145f2862317d6126c5f852118966484292ecb570bb22f3a900c2c71331452e5bf8685171942ee5a884432c012bde1928af70645422632d8cc0a0734aac92e5007aad63022789cbf71c6b15445f94dfb985615446064d8396fe15445bd43a580ea01c433283a4999b16ac2d79609033a2c6e8f6858695df155c5fb8ad78eba2dfa4f2cc270aae30d2454d339182d152e6c489c6844f089c45488451092212c423883b10720cb42da854b0bce17c47e389e51afa46b472e8be71c964f7c6668be115ae2eec5778bb495af3f1c5f093df17ce3cd47258a651d364fe4a3d8ad715df1c1c8df49e59092211445488390a96179c2f88fc70be616d441d884b044e27941a5835517ce2f8c58d8be517e22ddc2ab93df15de237c5d74aef978a155cb438aee999b211c42588452402312c6138c5317b62dbc5e185572b31279645488390a9617c42f9822710962114a66454b9152089c4f28f0b115220e466685eb13ca16d441d88471096212442282270a964b6c6c190070aa24a2a6c1c32d1b060d3c7258f13200e37ec99c8c0b181a303c33a87072912399a6fdd0071c6a532c1de8dfb186e2e7c62195f32ab2419497989cd1a12265c84488849bf7452c81c8b9d1bf642ec5ca514b970a2e045bc87072177188ca6950398ed207546698bf89b072f9c5bb876917b9152e41c85b51afa46b47258bf117ce360c5ae8b6116ce2d8c2a585510e0e188ca5e4d83975a360c7f3cbdf1d6b15445f14d8397ce360c5cd8b9d172237ec33a8e829b07392c5f28be917be2f8caf39064999b27944548845044e33349818d7d17e133364248f41115220ec1968847109621141138ccd1afa46b46c14ccd93ca089c6668e3596ca2bbc5a84ccd844e27944248f411c6a5264454883b065a211c66688390b6a212ca658eb5069e392c7f3903921762ee281cd03901ee25c44bb89c713361c1c8908c2aa1771da45b95039877a32927f3cbfb17ea2fdc24387070d0a38ca75ac9e517ba089c5f3876916ed38d64f288a9044e3c2a4f2c8a9107220ec19688471096212442282270bda3d044f2834b06aa360e9ef8e3493cb22a482588390bda16d441d832d108e212c4248845044e360c4f292011752312c620810316de2e349d28c169b07412c41c85ed1afa46b46c149e59f8e3d0419689e5069e392c85d89991a36266c75a94131fce2e646038c19183641945af4fe79c9626646e992f112be258c4e38a631336346c8a5859d21be2b5ca6b8b5316ba2d545a88b0d16c640e484f867d077a3f9c47783711109535e7198b8f176e41945d85413986e2e7c6069413183942ee7a090bb1bf6452c3838c37181a504e5dc8b652be644d28a5cbbb17a62e14b438b6693cb504c8a58b9316ee2f845e282c713c94f4604c809710014e960ea8cd2a5b7089c4229302a29737ec383805d17a503260648090a1db2eacae08bc89c6b56dc5e24dfba1da2e7a6c1d14b17e1345e1ec841482072f6c1638ba8808b040c022496babb6305a376c3bd25b50af66c18c2a84ef213c9d24227915220e44b585b50dda1f0c398827703961cbc21c88a91092211c422884b2d0620ec196822703de0af4011834f0802392c43a86210af637ec2f68fc71e8238d484d94bd1a2e1c345d0509b9792301c5d892a11c65345e68b93d09c6b2d745b3870d297925ae37687c30e6209dc39788a90be239c443a96831076089c20081ef29ae008c84d46ed8f8622a44238827103e38d404b82a50546212439787311c0610e40e5884b2d0620ec41c832d0b6a57743a285f10dda3d0484d887500420df4660810d0656392c5c982ef12c625ac4af8d1b254242cc2ba4e358f8622a47b7881f108e38d2b08c2a3052e207a15ed5dd057a1cc2987c097261d49d627c827f1bfa37cc3e94cc987aa0c8c66486a1112a1fdc5898211035a070c20b929f167e205432a86fe99930f546f182b328d649d48ad84110d3a1ba4372816b0dc24cc46648df32c22474ab48c2b307ae105ab47cb850f362e0a86ed0dd16e149d615992748a97152c5ae418d8cae06324c3c379130e1862b46c33504023a7a7dec6d31f7a1b3ab45c3a32d1322cc43a4fe397323f8c33d884f17515a1e07b83351ce63a348175685907e20ec2f588c087e30fc42d5449b8cea245215ec49b04ee0af2b41cd390f863394454883920665a04aee849b05795a064578e7129ae21d42a18012acf7038404847cf8f9e571a350c6a12cf559fe29386b4acfb16d42fa889f0bd62fcc60b8405180d4d9633a9364857f104c20c8299057d59ee351801c930f26f44c35583ab062662946c33f066231745e18bf1116e46b2071cbdb01c62e3441c9679180a0b5c08f88b51b01038e5ed892d17864a34397873108ba11540e581e903be01dc04880e30b0a18843308c5f2cf60aa2946d679180a1ed4946567b86622dbab3cc5f323bd28de3da9304852b207440f853d146e0a543c947f58fe61fd400e5131a262217ab3bcb69177a308407b85bd149941ce16690731f8959d63a68c5cace757bc6a89000ace30d346d9503fa07e286a52ad5d914a959be0b28fc694ab295441d566d9d520142b35c9cd1a124e42b34cbff1cde3112a72cce90d854f763ee8aaaa7a32b145db52c597c22e4c5d6913516b14a965fb8ca18eaa30ba562cb9d18362d8c6f38ca11589493e358801c93ab)) (q (ReplayFast.packedGroup 6 0x296c6848ecd0d9e14d46d18c04901359e442987bd0f6a588c2da880917d64e745f0915f0aae19c470883c714022f748cd968d8c4e2fba404d6230b6a249cb3c88530f6a0d646ab8809187655266148bf91836101462048098f6a1ef442989272cf20d646ab95091f8e588c2da8795254a189c7af8a5714a2296c1e38d091d9a1b3c4048c2713ca5522404d6790f6a21ec4048bff0d863082b11c9271ba24556b3c87b517d64e743da87bd10a62facb3c879517de2f845ee8be30c4e19c48aa55ef97c22416482939114ca0f1c7088b590b8e2f72a84cc5718be30cc6018b6d184a42162e38404924f57bc4934ef9973606fc5e649278f7a1ed490480e10f6a337c51b8927109a214c3da87952a12421477c8b69185e036470d85b5107e0d3c5f54ef990a61ef43da87dd037e588c77c834f29f93b267648576ac47154442a8bcc9df33aa477c90011f8e57c4889887aa10b1ed47d4479196b62d8c3c89084946f213451b54af973643acb118b96a4b7294452d8d091d9a1b4cafa49278f6a376c07088552bde213442987bd0f6a1e5492d85f50bda249a92dd5ef295e2134070925aa5bf18b436d4927a002249c96f525b8f7a1ed43ca88391172047c42a925b179d249e493968cabdf59e4a8455ed917219642f89147835e451aab5d0bd17c658849f554af8f6a1ef4070884d0f2a2154a578bf117de4e544308a510fba55aaaafd4432bde302a816c8a120594dbe5cd8035179938469b7859d1c2203dc5ad488b8cb2222aaa5cb5916ee0cd45d640e1909a0382a84c7b51bb550f65f08b5916ee2eb4a1e8bdca9d31a145f053d7acee3162070c8551f2a0384aef80e10f7a1ed49eb834b1ac217c4a7453d7a7ae230472e955ea7af17c43799508a2032e0433a8b7e8f2344045b140e18f7a214c7ca87bf0f6a1e54a7d93d7107e464441d85b50e5a552c91488b9060257c406580e10f225a3442f8a5713a25a9c4b595ecad4f249c7548ddaad1b317c5ec8b8b16da4ccc5e082cd295a5a32aa5d4fb27ae20ec4608ef91bb54f5e196835506964f7c5f88bef2d4e4f5c31694cd185d4f5e9eb954aad4f42f49f54927abe23f1c7a089272706444c454429988320a642094927a56657c44935677982259dc61756a5ac8a310297bc6371c39496e97b96a524b6047c5d556a597b6305c5b78b8d17520cec06c8034a4b7047c989925b270a2e4475585cf01b2295cb51c9d112ce15e476484d2ad434ccc994525da4ba2f1ab4fcacf1bb20242b4ec33f16d15a6e3ab91fb1711050e0a18090ad334654b3d8300aa972f246088c1711522ec4166954a8393077c0e45697ad2e1db45ba5697837e144ab4ac5ad0b6617a423e525ba4b62d4a4a7c54f0b76253c08740e381c62ea2b49c75318b105b60b68414ad07153c2dd8dac94eb16ec2a78a75021d59b62f49234844331541108ba307460bfc63481eb2b4d51d633a93aca47320b42e6857284430b1c4258bd4818748e4914839f0646378c2038297245e1a846ec8221112a592c426926d162651d40618302a4730c8c208829705fe088491c534f86a64d3a9a5c071269559ae27c8413082205b413d8076ac13163435f86712c124a4ab1bc3c3051e220a14cc299247114062e08a3f0a023424515415f82ae057c50256158e9e3112983c685260e443ab04c84f185d321e3138c868427070c1094f279d3a328a10ec67b139a34444e88d091b5a27fc7948f2714560872b00c3a1081d57ce43795daabcf05942f88cd12bb9407e80f8c409e230d648ee88b7057617cc9fd809b1e215776aee835929d557760b2883f0be62d3aaedc5e71d0e20fc1ac88c0ab8354cc0f9807525d956dea3d8bacab332edcb1b8bb2aad734241f4555996ae2f3c5c8938525364bcaa76c4190822064477f54d794f22fa21d6c16f04fa0bf41d654d38dae224c73954cd8eae2dfaa09c2271bb54e963b78b7ea673200c6ed449b97c62fc4311849aa6072da43b78b50a5cf1dbc5b852ab8ede2e02650cc41182e30d45b78ca1178526c61de89b0a5172d645c9833b16ed496e0df8b56a32f2f7c5ac8bdd0ba632fa7a8cb6d187e387460a4eb597be2f9470e8b5885830b0461c4cbf97be2d645c9925b17c532a63aa8b6899430b1466949d5aab6376a160d2ab181d088e11189d5108e0b024eac02300423aa42f6847706a216ac2d7819d1ea10b06437822725ce089c4378165058215446508f12858321bc38c95ef044e0594a7d82c113aa402465f8b610c4632a265fd06525492756113871929c10b0638c917517ca21bc1138165254a34444ff8d1b29f6089c8ba862317260b045b48b5b13aa3a8c8d6867526050b068ba94fb0c462e4c99c91ad232d088e11193a510963ad2111d175044620fc437928a84470b044378223197d357e0658d5ea74b24b443791752515457e3aa8bf6858345d438c82c1274a2f92160c22706a23aa4028823305820a648ad915f01214e968ba8bad22ea4fe4a3d884b274a21bc0b28eb52826072c65f54cba0ca154486a547ba9da2e4aa09ce4b16b22e4c6698be29d6b4fe49d29175108e089c43792db02ca3aa419685ed1c9658545f480ed0b5a19bc75a8292a7f34f3c1ab966ca74b21bc8ba8bdea673089c98186752cd54c0e44b8bf0a5b7354444b8a54a5572d9c616906517414a2e11385eb0bda2f745ef816517c6) (q (ReplayFast.packedGroup 6 0x411a068c4af096a154463f9211133e232406884490aed35e662a891f18ba211462d884d189e1e644278c3100362ad45808b451846155c6bc93d510be295c52c8a5114461f5c3868147160e55444b08fcb096a091412182d50d0e32027a2c1ad0dfd381616688cd119223fc1dc962e9af331a448f8c5d109e30c4611855718aa211462d884d189e1e6400d835f156a2c045a287d70eaa1d5c3868c011712477c22d85ef0e6630f47e181eb0ce23f2c52892bc923f31a462a90fd123e304c00d835f156a2c0462a8b450fba1d546008f45108e214c62d8c3127aa15445f68fc1174a35e4163838314ae296c7028ec51d6225845df8689076e1c3c388834d20fe0c9446480ed21e93f061a991fa9e8b3d147a8d1fb06a62fb27a2cc4f0e1a31543ee801b06be2ad45808b45174a0b1c7a28c5b257a1e641c18a5714b2294465d89611446342412290e7160e4eb49fb850920fd3d164248c310aa23fcc3378d850d0a308c5f685e9269637fc6964d79908e214c62d93d52645247e62a92bf123e35e4611491f923e313c4298c31108e316c00d835f18aa31a48ef845b0bde1ccc7e193dd0eae298c5c48d7303d64c8a79cc13b0191247e43b8d791846247c94485ef2b1135e62f29588923f31543ba8e6114c631a422d8de525c61ccc8fe85891af20bec48f4d799ae61dd400d835f174a4af41638849186208de2ab896c8037315400d8d791e721d5411b8c009e732f5c42a8c4f10ae30c44288c5d18462a4c531884b18b64afc6b98799186217bc7af8c3c9af3006c187cc55061e4afa301c5490a2e35e2187c5e5046f477c63341c9960e180c42f401b97ae215c6188855189e214462e884b18b6315460993d51d96154452b8a5914a2284c5118d091526308c6338e6114f219bc33a8c3d00362efc95f8855189e214462e85e90b561c34232895f061e370200dc84b18b62154627879910a231743ec8755180217a42d685ab2aa21d5c084847908ee08dc5c4801b0392041a745d61d0ae537362b195e498c31d2c7f04acf8b86534a48fc7532d3522262b196728b5320c40ac43b38612587a188c227285508660119266828f1c34a1140e58b9e3a2a048c0e5012105060a08090827704ec0484107820e0242062c0c5012100860108146803f007c0a3410b803e042a086c01f0219011e76d80470d3a1ac435792631926023c1d98297064a2b3c02785a50b5202444448311082e3ce4630404784320ecc48f832502122c4c44a80471bb6229444e8c6199e60faa023c219123e0c940848b13112a2b3c4268edb01220ecc23b8f45089e17a421b80470e5d247e1f1808e876707ac10691d320720c9210ccedb0136086423c9251123e373210cc09b1db608641d9491f83d60842482cb5d16c22acc5b6445f96fe18b45bd43dfac422f8a1d9c09b01323b6c1928fc11bc60f7c01b81eb05fe21141d9922108be1cda404c96d18991ef63a98b688937077c11644898ea6569a07ec53908f2127a070c8531f2a1efc3de87b50f2a1dd4070892701c6126c07e884d091230cc60a8c2518be52b43428aab14ca0f1c9dc8c0322f62fba39cc6851d81122624485f522f624b45c98bdf17e22eb45ac8be317c2588436d4489891246b449688b90b6a1ce4608967d18111ce6630873916d22dbc5ad840516c11ce66308f4117c618b439c885f1752295c4e88fea8e7318b43428e1b2226036439c44899e8212244048905117257ba244cc17180e2d745f985c7091124169e38809123e2414630cc1916be386c06c8b98920b0edc7a0890506b206bc209837d242a218452b8967078e43b470883bd0d0a2ed248fc80927ae318448f48099e8230d4613862d101131866308b5f16b64c1c5b04c6181b2386c8af491fa95e2ea2404cba9178630145b78feb08da273410f8f2481fb20245ef95f101fa060442f8a5713a23d04800857319663f8c70e8b5f1fc638743388b60830330cc61f8671184903f640495f101fa217c5f740fdabe23d0452b89d101fa3d445d340fd94ae27444048beb2be23d0463090010ae632cc7a090010612296c76686cf0a5e295c4e8857114b63b34abf86d30ae629444cb83c717c62f8489886152206449448c81bd0972060407e891f1375318689b8a5690130d646ab95f1107e16d44048b6d16d2217c5288b6116be2dbc68493dc90133f1caf88f4118c2217c5288d092bea20246088da3182d3186a368c9b2c2d20267e38a5724b627440de8c608937038c07088530f7a1ed4404849b22a91e463c88b6ea2ab2e9c6198c15187e2db483289cd1a1221347b8d62d2c2d126e3de885301c6202449380e10f6a1e5442695f110be295c52d89d11d9a126c1ac8ea92abe02a47b88ba9186a2dbc8328c409ee3557c3c892a5154603648758d45990e2e7224dd5f110be296c76688c117d63544aaf80a917ca126c5ee48098f7a35a45f787950f6a214c07189271a8a35a43de85eb125a5a14aec885527be55aa071c92701c23e543da967901c6179cb03892d1c8e2134af9865921c258648f6869f2449038e493967901c2214c7ca87bf0f7a1ed43ca88092bda19642f88585125a33c406588552b6e5424071960f26de57bc2ab8b989013249cb3c88530f7a1ed43ca8809125a16d48aa90fb2a12552462c8c2f17fe308461d86c31ee23d7aaa4cfc72a924a943138f5f14a2) (ReplayFast.packedGroup 6 0x45548a08d491a3a0fdc17f8225094e4d3c04a85f8a69f129c25184570bf147ae4f4834d15c60aec427885b0f2a515cab393a3104222ec9a7942b092e16cc028851708fa08d42a39405004647aa9a7d2211b4e176c295885b1d1227a41a68ae323fa499c92191550a8214ec89b801d02ee527c70c9141245227ec9a7944500ed527e2ed885b1d1228fc5248dbb1a123b347948a2b0d9e13a40369250a8af0594af38f10a8571aa4352801ca4b7496c8aa53b9909e200429286a50b654e8e40f8f6f10014a8e57193a9116e216c9dc8e092d1e0b5c35f8da72856213cb1392a3274647f48aa8e870bb229748fb542b8d7e0b5c9dc811ea8473a1c8fe53b995c639f49d453a395c659746d391f72713173c52e52a3a442189c8a08383058e2b8c1af855725464e248aa965d1b4e22448fb5389858e4e2453795ff12c54e262ab8c43143625b44ed52a39b124a8a9b7ce9d1a4d37ee571885b1b12369c98a91f702ca589c6fd862d26de450406c93891056257c4e68aa30aee16d49e1843923ba1514aa95389a6de2b8c1a780272a7d4dbe98a81651bf6216cb1391f71b4e362457188b718861e8c59c8aa915ea46141aa91fd004e4554236936f1b2e3ed29b7c5bd0c5a03dc792958313b60b3c6888b16a62b2b8c7bdc5f123ba013cb4788b70f2a3a1c3ae91550a8a5554a8b8f7aa16f42dc8bf530780963a2a980c62d01654be63bc8612a5d30ae48f352e1869e36ca95fc2cf2bd113c62788546a4cf121492dc7652ae548869108c36a4a3494462187af2a4549463d1879b2a31490e2c6867b250e48863cd8c389a631a3c69851fd983e1e6c60e51f7981e1e6c606515597fa1e6c5fd513787a20f4c00e4e09a26e4ea47048fb5226e369cb4783412ace0ebc95c5141a93e2e7a89bce091f6a2e2c5b683412ace0cec5d392b917de22dc6cb4e099c122e2c19a8b6c9c135a3c19a8da796ce1e6c5b24d57917648a42098411035e0ae403b4d538d42225268bc67516050a761c88d7f068e0f246d98323032a0dec14e81c704e6232a0cacd17032a007a68bc0c7032a008264dc8a71c1124060d68d1686670ccc16281888e430d94a96456f8e4215ba0cdc19b021916e60e181ee80cf15d40338128894b1a346d34365894a2f240b28bcd06ca16e4316862317b22a0c5e745b98b722f1240bcde719364f722dcc365227216e4a8784a517922d5c5e785cf0b720d940b28bcd1aae3aa45ed8bcb1f8e36d49ee45b997aa44dc1b285b9244e2f122dccbab094a2f245ab85b9179e05945e6822717b218b41b28d53179644d45c88ce5178916e61b284f3916a412a1b2cbc5178e12945e48165179a1544480836517aa089c1d78bd9175618b42798d6917964c545ab80510b7211b42cf89db1a22379c5c893cf25d113ce480836517aa0ebc2528165179a2f241138bd90c5a22dc5e38551179e172c5ab8ce510762e447259155065a334c38681cb0d922f4a252d14116ea12942f88cd1260112968a08b752ac2450448085f319de116c02784a9094a145c27988171bc9474625484a50a2e13ce2798de4a28345041ac8bc4a28320ec8a088b7178945066c992e0a26f0ebc5e249659ea629941e38a130b4225946e051258c4e39fa449c893143543b644e91aca037391c2c34e7f8ce239fc50d4e0d8a7a3482480cbd11c1a240480d8bc7297617cc8ee8bc49b8746b47844d4f8bce089c6878e7d2b6e353a480cbc512022eac1a78bd10e96338c5ea490196ae059489b8bdb17922f342a88bd10e0a0c2489289010b6a174c5e391d11722392c4af896309a643b46e1917b272a45045ec51d19a1e52ea480c165179a44dc5ed8bd117922d5c89289011c1a47445e24901861215443828b1d15b22e44725915501b225844af882f0c5a18bc53289cd12c62f6426982272bae4e0c0778605120147461aa8027274545565c88e4b01b2257c4e68572a24b0c245e786230cea173c5e285510e0a2a3458e8ad922aa3e2c4d68a2b270623fc1138a7117b2280452b8f29224a58ac72592f2a2ab173c33a86230aa229945318a6914e227146708ecd125e40dc0728f51026d44dea2b8165179a2f443829137178a45542da85ed23a217d45e751d197962d5c5ec8bc90d7e25ec5ea90fb19ca392caac497b8ce218b44bd8336a2ab57dc7065137844e38322a4c549013214649c44f6188923d8429b4d539aa62f3c8fb85f5179639e43428bda9aa719d43388bdb1aa62f2a892c62d0aa20b5c5468b1d10c6217c70787ad17a6481c0ad81510ae627344cb9037109a2f6c3428675179646145e750fd857622941ea8de3208e23740c7924287f30f541ec85e30e020fe48f783f50601411e1ea9039869a104200cc2bb0a8a417c41387b70f861f2c6768d2328b606bc293909d082a0a9400c4fe1821e29046b9863f14ea139c42f4f958d0205fc3694f518d024742059cd1101662a8a6bcc74d17a1247e16580d305e50c3e7ca9654803735e4187801a8c1f06140c592f881a317948ef401b98aa247c62e884518b621346278799109e30c400d8ab516022d1460993d50aa2217c52c8a511446265c06889b50fae5542068cc55123e31744228c5b109a313c3cc884f27aa217c52c8a2314ae27446098c3100360d7c55a8b01168a31a43eb87550e961d5c0a38b072aa22e24307823d048a090c068818b1ea2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x297472e8b8e9a830d9472582cd234e2dca595c2271076085c386887721c6213c1968b2b06aa392c4af899912ba20bc4e6899b142a25e470894670cde22543ea8cf917822e3c85c8e3d176933e61008f2f0e912cae10b94f4947b17ac2f885b5113e213c60c8c0716be28f45958c2110760cb4428836514ba2e646728be0965717ac2fa8f7495c73b6c1084a3d8bd617d45fa8c25044e4c7a4e0c5eb1081255e52b8a651f1623c2476d639100108ae115963c9113155c34380f50b39205623b965a90271a6c92f479b8d3e28f22c8c525100102ce05993a8844b01cc2a184f51921069e44e8d9682bf047c092c85706c902ce571885b024a559c45b82250166370c7da40b3844a455442d81252ace02cc2c885e723fa11b40288da70b6a069c8a0815f15c61d747b9968f03ea34ea2c8c22510b60494ab38ae323ba3c22112c1a72282216c09295670166057c57188b7243a17cc6a883af1b4e3a248ee91fd1f6a5a3c70480f704023b4c74d875114ca522c43d41a78166216c092956715c60d540d391550be600ca0d3cae310b604941129566816702cc2c891548167069c42d81252ace02cc1aa91f702ca589c2a8862d02be2b8c45b8d891aa2365c6d3888923fa3ed44ab91c08b23216c092956701662b8c112c8b71cba1d74b4741a790b60494ab380b306aa47dc0b296270c5a057c5718dfb230a009c8fe8a4f22a902ce8fb885b024a559c0b296270aa218b46c4914101663a244288365164e23920c9c85106c902ce8a088770326488442d81252ace0594b1391f702be2b8c45b8d8919f2200c3ca81a70faa1f8c40e8af9167a14ac05985cf1b4d02ce3168edd140227fc4e890650165069e2a8862d10f63b1453289d112c2419416282e1217244bc551419390b60494ab38ae3032645ec6a04193ad1e216c09295671bf62b8c45b8795009e1da48aa8545165617d46fa881d1f7e20020afcae310b60494ab3866f02be3a240c981652c4e19d4342922123fa37ec6fa918522aa35043b4968e8327216c57181252ace064c7bd92208327216c092956702be3a2457188b70cf6508a0afc85b024a559c427962710a20d940af8193244219c495191fd2282179ca53419390b6049498a956682bf2b8c42d81252ace19bc0af92211bf637d43a7915482bf216c427962715c60494ab388b710a20d9433892a323fa45046a891a71e110496aba925b2442362442d848503263a240af874d18862bd459c948b024a29045238a3f1492287c50a8d091d9a47347a9916b0cea1a046d38adf034e0a341448dc10b221e3a0d3d26715c6200c92888fb0c7a462a092c74d24b64c2c8bf815f23fa0d3411288352b1645040929137280a4904a494125a282369c3a68c430f462ce4571917f05761d6c0af91fd0326216c744848524b6488467c926710061e5404c809b09fa14ec41085270a42497c8fb90030f36204c0d380d7102a27444928aa3247215e4b1390ad11da4ee40768124902b2b8c42d8a5714ca51748b5837d076e27ea409d25b0e9a400c8fb8c430f462ce457a819310b63a24242922119f2499cade88ef1342205408e81a511f6270452b8a65102527064e892390af242b42244815890a499c571880319f21d3462187a31672325c4e0853711de496c801819329162bd442d8e89244248cc36c868113fe27f447d8d731a12204ea2e9663240d1e6e0d18cdd1dfe06cc30f814b2c4e325c8e79364844b1d3492d8ade82bf496c42d81931d12490c91085c1090a33e49338ae3100645fc3a682bb18862ce4a4587a31ea63dac5328a69065a36ec766930b044a0df442e815f154e281464b81a31382103c29b84fd226d089642d925b22fe1d340c98e892442490c6218f5314ca36ec9858a631ae62b8c15d858d0f2a218c31086272c4e1e6c41093d12cfe3a6440085210c3e027c112479b99f21d3462187a324ce2ce492d92210326216c74492431ea6298c6b988630c7a325c47786272c4e45fca458f6b14ca36ec9858a691d9a260c1e3832d15ea170457187950a5614ec2a086d70346205440991eb226e4f0407692150b3a16843cd882d1c8611c483f95b8902b0aec8d793a3054a105a0c9d25b2442362467c926715c61e5442d884f114a589c313819323fa1704338817b106a45fc85b832d057614ac29d86cf2cbe27fca6c841082f719c4313817a83272b8c4528795216e2b8c0c9946b24b6488442d884f2c4e189c452853b2cbe007444a8815092e369c0848a1d0bb63ed41be83391c45064e92d922110b6213cb13862715c622943ca924f0a561464b2f819323fa52bc1b341938cde16342e086b50d9e064c50089ff1b7635cc41a8863065a4132927cae3114a52ea0bdca41147e29246b9821f1d9a218c136817a86cf1abc927417b938a17042ab859d02be2814a1689c70c2a05ec05c88ef06ce4982a87c8bb0576534aa84d1e70a61534e2a288269f1f18cc7c754bb8f2a42da92dcae311761e5485b8ae30a8a496aa57c2b3293f1fe440f5457803a146e29e851aa7df0d4c15d83d51d32326c6a98323035a491a9a7c1ad117620542a194f28f372f4c3cd8bd0a4cf1eb43d08c429ed717047b54d1d93de342c555451b914a4fba112d1eb0faa216c4278e8924420d344f493b923fa394c5328dbb1b4e170c400851b0a4a2b8c15d8795274622dcab392671c32) (ReplayFast.packedGroup 6 0x44e45f849e598b2526c8228ba91ace29446298ffb171a44a4af99223225e2f0c62595dd058a1c1c4f2895ea2533fec5c690451752359c52b89d12d4a3facaec8ea8a08b4c14a7d8357208a3aa49665045abba30d462c8c4b184e1d546028d0f2ac629542da85f5182e317c5b7897b1881359e8228c17225217c46b38bf0a253411460b90b722524a3c897ccef1b2623041ac804f076544a662c90b718be31046258337186a5774a5f50b981ea03c46405045a08a317c85bca55260941166298c590f32158c42f862d2c053bb64cf84489b0345a49cc89da996b2fd46128c071dda3072573c7991ebd272685b927b139221146c049c9a16e1f5c5b39045216e49ec4278c2d07c22b9c85c885111421ab487d8365284232d45dd8e4b11ca0cc42588a5701b20f1c4e496051d0e307a85cc7d71e7542de9968c59216e43ec5f550b7989a4cb462c90b72172211462b8ba316d22ef41988beb07c230ec4278c2f16d2214445083651d0e4e2460850b9908a315c4278c2f07c230ec3138b6918422fac2e186710aae21441b2958121f62ef4b028e3313b61ddca5850b7a65a31643568bea954f15444b648078cf62a9c3698807037a295c7555053a2ee4482822cbeb0fae2fa281dc6232cd13ed65b48c2f187630845d18bbd28aa581278cc62710be19d48298a5a9e2717c48c14ee7ad1a2f8a6c0cc570fae3142661c38300d1220e5db8c410c3a322227fc36510c64e4c1be932b2635112e9d28c2e801b411481d8fbf0bce17ac2f685b5001a4c0c2da85e70bda17ac7df903b001a36042258c59182219d427f89d1154637d4065850506fa2acc52d8ecd1dcd13fe5008a5714ca218c42f826d1e31112e2da85e70bda17ac7df903b001a3604225876f1719112e29a86751dba28044ff89d11ae62714431885f066e09b43d4844b0ede360a225c37d005e18543098151083e13fc594844a89ff419455180cb0a0a4b9a006cbff2aba30145bc8f1317e62d6c00684ff140227fc4e88d7320ca2a8c4318b9501963ed2006cbf31e262ffc775800c89ff13fc4e8906515462e54065850506fa2acc5288d09132e39843b18cc289ff27b452b8ecb066e330a006cd8115c22ffcaae8a95164a30147898bf316b615c44e68d1113a234244cb89ff14ae3ca481b86130d9e3d44431885f03f213fc403826d11de220c49583b1205212e400681369b033604608904d8ede2dea6c0c5510ae2273468889d11a1227fc52b879110c6217c1368f191b022e3278ccf510cea420457e8ab11e3141162f68b7f185e1dbc5fb4cc38cea184c76e90812afe107c27f8449198612e281dc5eb187616349558df89f7f179c2f58abb19393ed61be85048413026c10492ba9ef70e246d58d2a9e5f171c3614a458ce219ec522468781be002c9e646838d061a1c47f43b388b617cc8e8412582ca17cc0928d61175904960b2884f06123cbc5328e9b2ac6552c5bb820107660492797c84f1e5e2fc27bac46d0b8e3ee2797c853271d39ee73d85819e0a0ea42c04e7b9cf60bb407383ab225139ee3978e7b01ce11743e780769cf716142c4845d08b6004c5ee830110ea0c1441b81eb17da1dc45bb45819e0a07b41828f0503da198417685810e6938f631393e49beb30bc5b49065174531f60f4822e8dbf17ac6fa8e8718fa1b7c32a8659198e489411c903b0b0d31f66fa918721c238f4218846100e631f49b08e469c7b43842f58e7b0b5e1a7ca7b91ec9c13397c63e93429beb17ac6eecd0f1b39369e31988f29a83287c3038b0699e301dc8f386f909de160a44fc55723890f8e0d6801c87c333c442883650bd617c42da884f07c230646038b5f07c62ecc44f8b99066229744228c24913f17ac1f085f517ea227c72e8a3d8eba2df21f1c5eb07c228f41ea8be087c328f46a083e107c6007444f83d50bea46b46ed853d0fee49326a0c85106ca28f41db88770bd617c487185f50b6a227c4278d41124625c44ed8e11108a369c1668ddd1cba35f4a3d932917be38f49788e89161a2d84341862d208a1c3c21d94bc9bbb21dc8718df506ca0b346ee8ca29b4f213c5d794f9042e39746be95b71b4d35062f5885106ca21dc2f890e30bea38245d88baf16aa35044268bba9a83213c5da8ad515122c646a08845178138264288365147a0edc43b85eb0be2438c2fa889f109a0b344e3870d1c122d9c4f180f712f20c6471e83351afa2e1271eceaf287a39745c94b2b909a362251ec8510be217d42da889f147a2cac71e8365109e37743aa8e889e1352dc5a98335171d3bfe5b88b7f16f629745a84e8997ee2e545f98a5d16b538f651e85f5113e1d543ab8e5d16f138265fe8b6723462eea58bc62d162d2cae51e88030bea211494c4a3d86ca2cac4268c4d147a17d45ff8b4115622bf45b4884f185e17c460888770bd6438c44f8e091a82211462b4e0997fe11b44ed8f25177a37ee8d68dda9a8318b46888d7312da0b4c58b83850f462192595c365109a17d42f885b5113e213c1138b2b18a230b45fe8c0f16ce20ec1968a5d1742469ca474b2b947a17ac2f885f5113e35045954dc396c203646044d41844e17c42da889f109e20ec196834b069e32fa595c70d044e0d9443b90e30b6a213c5958d41133220ec4cd832d1b4e370c6facb5123462de26e1c2271cfa397465f4da797822d545da8bb116e6)) (q (ReplayFast.packedGroup 6 0x9244018c8f13060b1c0598775238a2f9c55488b720b243141de8cff177147166b991bd01661dd41c1886309d23e4468282491f7e323c49a91fd15422f8c47b88d7116e256448991c5039607549208b7ea38b158c4c1889b07060b1c76182f50d0e0cc419d91c4a3fb35cc8de885301653e7e198951b15fd09266b9838304921c5c9a892c7187634144298c2e9697020c09c42499ae6216c1c1886304922f945f58ee71efe53fa124cd730706216c43b88630c4246f427487951f7e158c647889b058e09245528c37187644bc145805d17f2576c3988c1b03960bd4065815d0b0a27d42da8404849335cc1c1885b10ee3efc6828249225e4a944298fbf1ae60e0c42d8877225e2d2c44d91bd0f2a4c9439881cb1d860cc47cf4b4b9f7e21dc42d912f07060d7c6b98d0505ae0d3c5a58c2f16d24e1c5ff85d92bb64a4c610929110a625946264b4b870635cc6828fbf1efe21dc42d912f254a214ca7342499ae60e0c43b88630c7a34147df8c8f13062aa462294ab1efe0a2c7ee805d125625441249223169509261c1835f17724d6c79583bd14ca450c9ff8e9b1dca080c10282489f7f0594137c89b1ae60e0c163826f18122f8c7df88b916c2330c03091c5976a46b45bf4fbf90b6360eaf888e484df09bc44d8d7307060b1c16b835f1b062f7c6068fbf075e2ec44d88c0b1ad22d747a0833112da332c60781cb0d913efe43b885b10c64c4c9f495f09b0735cc1c18ab284df35cc163874b0e0a271c7a08fe704de30bc3a88d8323ba3efc472426f9ae6154460888e50aa23d0444d838305ae3efc8ee93bf08be09bc7614f63907e161471fc32d1ec5323e5908c8f165247145a280a10146488445b91fd075e33bc7438b19164a2cb4586923301ee4cdc2e38e3ea48347741ac82bb0be64e32919cb4d243a39f4592875d162148868e28b45191e2ca46b98b4124662c645a0889b1ae646f43ca87a5167248848b152338706005459a8d051efe2cc44298b3ca4430cc458651fd9cfa2c3419d8b10a38b015c029807b00fa015403c91c523ef1d34a8c51eb8eb22c928e2cd73237a1e548c591c1867e2c328c5c89b22c741546654c8f9ae623942b1862d1662323c0b28b44991f0e0c1638a2d16191c7e38f8c8ea1a7116c2f78586884310848695155889a397c2c3511f9c7e3b4a880c84f02ca252a872c33f16dd0b8617092388a5f14bc33986cea06335cc64a4fb18e5e4b8c3e84e658ed63162597c87522c6039c176470b8e1629ce169895e92975a4c62e428791ae23cc49888cd083e0a1a493cfb110c6317a470d15517b52236a3788e11e6913fe732887a857b0af45b28bb92a9a30721fbc29d14e60a7488f42a7a22e0a741aa8ea9054e20fc2da816525d63d0427f83f7111a252c6c744ff9f8e378451b934d1ce60f1c532885527050a9e51b829d1ab205947e392b92be24eac597429d946e0a9c355892720620d54754919502ca3d0488b95f120023f1c9d68a6514c60f1c6b990e52cce0a7401b915d01da4d842ce84ff184943967e395f11e82482480093ad14ca298c1e38d7320423b2c9bb8bbaa063059481850b798223db46075031854e482415386ab206222e4af88927146e4cb48728c11181e302485b8c0aa1cb4cb4872887b22021d5c6178675187543965328a6313a235cc1608ecb1bea30ea818c2a7124e013c51b932d0d5633fc6a8903123162e5c5cd90e517321ce63168738a31743c48c58bb116aa2ed45d9862d102d462e9968fa926ea540407b85bd195a5332878cb69182230bc5de92df1841249e35590f106aa465449387310e5e07b422c844f2452462c03b50f18d5628dc42a836521e2453672593a0a1e344a467f503591c242fa818cc3318ae30546128b6d18a22a4c2de8a6513a20f1ca3693551f0657c421c846521e13fee616862d181d3e867658c389eb714fc78dc459095136467d08c06958b552c9ef8b77175a42f481a45339e3616dc21c86cf1b2245a21f8ca691d9a29941e389d11e3616dc6cc8533123241f47ad8fde854f212c15343e7958a302a153c2a706ca0b0e541811e854f21244258847146e1f3c69683ab054e3934399873108720c1417f80cb06aa4f7c43388390b6a17b47a093d729ae29944e8857517bd0a9e153844f0e5e28dc42588671ab2365c41c93df0bda53f4b3b42a790961f3c42381e504b634b41d5967b265614141618a8307ce4f7c51b82a72cee3f1c8a294d6854f013c2f683f108f2084c33382a7003a3ce60828f38946f47046b38847200a45348e08d67146e1cc40e58ffb20622e3462f96a5238a2ea45b7833b0552474642a8364a38b453480291c11ace3fec81881651ff6453480291c11ace40c460b8c4116de173c51b872f089e116439881ed00ee0794b3d8c5f2d4a10e44b5857113a2295c431837d26562fc251bd005238228dc6b35031a06244ba8e0d1c1175233945f851c1844e45347fd8c4117e257dc1d792270be62f0c5b78c27182e5a94b37913494c325ec61a494b9db229821fbc35507a60fdc8ae91c087ef0d5419380371db2070c2f98e4d07ee252a8e0c10d2939462eb3d932aa3070e0c2585177819614128aac8e5175145062a19140a08b41145e14ffb9ff645328a0c65519213fee8258b8d116a3fea894c8b9023d42de3cc8c86a08b0b144af4d67a16e31643aa89e5180a) (ReplayFast.packedGroup 6 0x323c4c182c711ae23dc6c18931128e25644e381db13ca02fc82b518b9de200b46b991bd0f4a0e0c43184e905163dfc647898311360b1c64a8def11ee24ac4a8894713ca2d2c178833d03b6002c82bc1b726f52d2e6b98c950706218c8de8983058e15ac06989c70272060c5a54ef19ae60e0c2a58863237a13a41458f7f191e260c44d82c71d860bd419f802b02ba235c47b88f31262244c4ac86870ad6034c4e38b4b0bc22c2477845e1877e0f042f095b096974ffc6b68b4b0bc13fee6b98383124e152c4018863237a13a41458f7f191e260c44d82c70c022acc31993d5182e2a6457288d711ee23cc489895900fe2ab476182f5067e1a1a556cd730706218c31991bd09d2323c4c182c720ae2ab2667c42927fd27961c182c706ea4d1414484288a9735cc427854b13ca333c1c18863237a1e5442d8beb07be1e945f38de50ed62f72667c92713ca2fb2556cd83138d2796493854b13ca2b6c6b98383058e3fec5568cce9ff73154453884f0d3a2134627879910ca18849ea85e30b56586c2c184930a2e49ba71fc62121c24f52667c84d189d279644d8383058e35cc56d854b0d6e279417880cb1996333c4278c8f130621346268c2d15f24b1c8de8863051613a47c28ffb11e6434c82b8bfd138e1dc46c149e5867e1b2e4268b668d6f152c6b983831efe5a74427854b070635cc7bf8c2f15fa2ac444d8ccb191e35cc1c191bd10c618cc4f295bc8a972b6c4278c8f113635cc1c182c7100646f4431879509d2462c2a587a31c7e1adc6678ccb05e23e14ade8063145248cc92086cb15da2acc57246cb858e2794604856b01a61b2c4e352418f4613a400395eb13ca15ac604523395b635cc8de87952316152c71f91c50d6f228c16b832d067a437415d851b103e1fe400e83d90d6d47166b991bd0ac61e8c1c18e3b10c613a435f8c8f11360b1c6678ccb1f0a27d4ade894513ca001c3ad81da93cb13a4647898307060b1c4f29057138d38fe6b991bd0f2a462c2a5838310c6188456d884f124e226c16393d5238a0cb471f8bbf06622daa71fc3d50646213c44d82371c7e178c3cd9246a38b0bc406590e1046d462e8c58d730706218c8de84e9109e323c1638a9115ba2f8c4e389e5109a2fa24f2c7150f4627928c5cd730706218c3108adb1146213c4c1885b058e0f7c5f185570c122f841ba869d0bc6351c1db961b0dfa3a9c29e818f28c5458e20892792b4944fe606862d1855446611b8c4f138e1ed43828c469c1b228c34e85e30a62586c2d58e0d0b0532065808ab51901428e50f898316022ad46188bbf20da04cc09a859b1c0a1e840a34e3f9146415435093310dba1b8c37485851c7e5a4282ac8a3112a597c28d853d05720ff48f386fe955b213c11bc2371861152e4278927191e260c44d8d7307060b1c851884d016630b457c8aad188641544328ccb0c6218cc0eb88f320ae152a851c92711360e0c39881cb1d86213482acc4f1e770cfc5b34237846e308a694c2bb069a08d256dcf3b109e249c647889b1ae60e0c42d82c7237a218c27486212be22b6c7e19055154230a47c890a32b7a1e8c4a288ef2232332c178896d0196158c69480b508b616145fb85fd0b1a256c007875d03b5446642790ed867e2d82851c84f20aa21346165055909e249c6b9838310c63f0c79d8adb1a0a41546b991bd0f2a462a4f2c98320da1dfc4f250578c1241dc0db9344a0ab0cfc5b14fbf8ea630ba79dc7171e7527962cd8376924f27944938f3b9ae646f4784c84d0165360e135924b0e3d27964f28a27049235cc1c18d83186a2acc60b4d83944e35cc42d83e11b05289e427816513cb249c1248c4b113635cc4f2935118b127965b78f09146d249e124889b10b6289c493884f146e05942f88b6f10a62794784d28d1996072c9208bf09deb117497649279ae6239478483830492289c49383e11062216caf88ef517c6228456bcd7d15ad3c261c18249144e249c1f08f091136216c16390572be2189c2f38bb718362d8c2ab8331138e332c0e5870d1e76038439849279ae6344442d8c35124e17c42f58c170c5a3faa784ca27049235cc1c1885b1e1230d44938ab30be2305a784cd7307060f8478488631efe213479d4f0987c235cc1c18f09075e30ec6828c2e9e130f846b98f09113a43b441d832d17ca226c66581cb0d920b1c6678a270b6a323c6b9838310b60b5c1af8add16ee3b9c5f48cbf16b221943d085e71c4e108c5f0965122313c2661d913f185d289e44d8d73107e0cb48de8a27199509267df824920aa005445c82c71e120b5c99350559e123efc12485f1113635cc16b8beb237a1e943ca8be722c606fc49695b69e130924b2c8fbe92cb0b5c78490a316e50926124896517ca22dc5528af11f7e260c44d8383075e33bc7438bb717f22d8c60d8f2b077a03dc19885c727fe3abc6658e27084606dc4bb81cb1ba6266c9209121085e2e04466804b125e54a409549659ae646f43ca91c520aa09248e28d730706218c31091bd0f2a3efc44d82c71d860bd40659233065a35946c982d70b12161422e85b5248656dc5f08bdd0cf611b44b25243916e4bb415d805ca46709248e2838311360b1c17a802b0e2e35cc43191bd09d23e446828803191e260c82c90c5077a48844298be9075e2eea910cbe3075e2ed28e2cd730706218c8de84e91f22))) (q (q (ReplayFast.packedGroup 6 0x2e240ae8bbf06620aaa0aec8bb069a0572155c237124e2dac44d8383058e0bc406c84231f0e2c0401286bf008a00b464789831ae62efc79583bd27fe06dc13082ab10ca0c8447989f5128a233430481db0e12271a190cd7307060b1c6478927008a009411b889b16d63e1c21182f101b2304c4c18bbf1e560ef49ff81b704c20aac432862101960b5c1af84d70c620c8449789550272020c30780f308523a6c53286ec86432c040168945119a076c20d871723d10aae5c482bb160222ec0e58795235e543c028822f162605dc15587ad0e62311a155c02d11ae23cc6c18931119a271c2ae8138846f009435f889b1ae60e0c42d835f10c6056411b81bb9f0a06ea11bc8bb05ae0cb49ae815d21b906ee1638c8f008a00b46b9838310c646f42748d83138e09ac47b89590d7e260c44d82f10ad627d41038609000e2b948e2937282b301146b991bd04d60e0c43184e9005a054c647898311360b1ca3085a9067a35b41788f8520b205642b581ba840f01146b991bd04d60e0c43184e9005a323c5568da6804b14f404c88bb0d7e01140e589271ae60e0c1af8025237a218c3ca86211ede207415d82b90fe6149c29085250166516c37c83430e6e01dc2da845308b225cc103861f1b1a031c2d94207808a35cc8de826b0706218c274802d191e226c42d82c7120a117c19f8a2d1c3216a47c382ab13e9009629e88bb008a072c493889b1ae60e0c42d82c705ae0d7c5b58025182603640308cc305e22e245df832d057608d4116882700a21e548b1886506424f54b368206804b249c5b5853d117601140e58c8f1306226c6b98383058e08dc5df8f2b077a0cc409793ff036e09840128343188e29bc5c482bb0a2a209c41287950fe6219462786210c3e428a012cb6b117619bc34a85230d363e746188c230576155c5c4804f2d0e009468c42378a7a22ec0e582371712075462383430d2a149c34d8c31103a308c2ab9118868714f445d83431ede1cdc15c845d23ce516c03b42378a7a22ec15d834d046a3e7441280510fe6204c9f38237189d0d0e3e38df323ce516a0ddc60913e9057615d9137082e458c0d6950f003a048602894c8816b14f47b788251f3a01945474045858e02d464781531ae60e0c43191bd09d2226c17a802b02421c5c0ae804512da41620accd73237a249c4c182c7138e05643bf93fe808b226c16383831ae646f402295250ac61e8c42d8b6710a62412022c89b058e0e0c17a89831ae646f41328377016204bc86281830f460484431815d0f2a1c7c0658ec305ae06ec19e833f21ba037c486892b02721804682935d16ba0d7c398872f03be1154064804516c62d9c5ac87f511760a520ddc89b058e0e0c17a89831ae646f4132837701624314431815d1d86152c4938c5d18260ef40dd80df121e25f40ac834283771c7c6b991bd0f2a04844938de5058e260c862854b18ba2fb41de8bbf077e226c1c182f504ca0ddc058812f030602d40658ec3065a323c19d8051171234a40ef872f299211544e387110e1e320406484fd008a007205ac12111360b1c1c182f51ae6218c0ae91bd0e3e3b0c0a9854b124e323c4c1856b016a06ec3d18265218a0ddc0c18609027224bc48880df067e1db462741bb816a15ac38b815d0c4213a43ca80cb00560cb446b905912261dd406f833f06620cec6098bbf17da2e2415d85890b0a115422e845b00a2532411a93a303d2077c45d80771f8617f40a181070191048644d82c707060bd46b9886302ba18848de84e9019600ac761854b124e323c4c180b30eea17842b580b50d0e037c19f812102262c0462e8c47182624d447b895911320dd49a293732052003c0dd87ed11aa18047e190e12a8523563f688ef105227d44ad91cd08e22994468ca130e912266304876d90a630c2343cd730706218c8de84e90a96323c4c182c7121a244c49588d7126a09948628c4b06ee0f0430481388bc3226c163838305ea35cc431815d237a13a40158ec3124e323c4e385e1067e03345808c47230250722f0c2c7138e35cc8de80b30eea226c1c182f510c60574274802b02a6152c64789830d0e2bd4625905904ca43141bb80b10e221c3c46888d51262244c4ac85e11566037a343cd730706218c0ae91bd09d200ac6478983058e24d444c88d711ee24c448989590d0e4dcc3168b4a8e3f054c1c1889b1d86249cb4e8c5482a7152c4938c8f1306226c6b98383058e46f44318f7f05161e5427487a5150e158c0a986010c661c7c76182f50056032c64b88d711ee244c4ac8687067e04840898b0118ba311c7e18de51c7e3004611855719ee41fc526471f82a6260c6b98383124e152c4018f7f0516218c8de84e9191e18cc01688f712b227943048947058e0b5c1af89c70e3e085c3b692ae82a72a1c2b18d730706152c43191bd09d20a2c647889b05ae3fec778802d02a6085c19e811f1f0a1afc4fa41539ff63bc46b991bd0f4a0e0c431828b1efe260c0a94ffb86be0b5c42d8d73124e200c618885325792a1e6b98c8f124e2a1c55a854b1006304c6f789511256325462e8ffb0706218c8de898311360b1c03f905705ea15ac0698b4b138e17841ba4a879ff635cc2a58803237a1e9414583831efe218c4c18ef12316305c03f8153a0ae054c9a289e5036e2a1c4aa5057805a35cc8de87a50706218c274828b1efe) (ReplayFast.packedGroup 6 0x2d0415d851516321a1c4188835282a1d3459a8b392a1e34343ca8b15161a00d46478463022a25c48178b4c91c300cc58882bb00fa01ec03c805700a601545208045162a34348fb4019925e006466083a711c124be458881291c300cc588875316820aec67691088033145458c868700662c4403e807b00f2015c0298055108e2114a918b4d0fc632243a98a65168236ec458883500322382486c90d1069244ea8780190f923302487c5dd161924362ea8b0c91c3505459a48d5966a19c49b345038a2a2c6434380a10146140a409c7531681145628a8b208edb212c5a445158a2a2cb43b68813166a2266445868721e5204e0198b11113247ac1a6875311aa2d045a482bb117637a4a8788e12b491db628a8b2d0b922c3228ac813166a50540198b11069a1db458a86870142028c28a8b49120a20d458e8a491b66374c07695908a2b204c59a8687106a145452449058d0e323c692481380662c441a688d5169223840198b111bb20c941918107021208347d3801d08f6204c2d548e191321db458a803316220edc1e483d5226e2c745a680250ea6298c5a0916b057622ec7b787b51679235644c803316221d4c3ac8b41164a1f0ca87489980aa015c03c807b00fa014c8fb4515961a3b3405180a50bb61b5c42288490a29222e338867b01b9204e2f491ea8edb00cc588807d00f601e402b805300aa47dc38fc34923f51c260f585e08d0f1a1c8e08b148d8b028c05286750c4e2b2c431468780662c44196807d00f601e402b805300aa47ec8fb460f8f9a5a2a304c8a707aa584c6a945e187464a72019c033224516f65248ecd2859118e5a285dd0b9217545928b2d165215146a3869d24be335ca35818f08c516a61a38cc8806700cc3ab8b408ad703642e98dd480672c840198b150b5215ac05080a3244e0ebc58694b7165a2c6407b8201223d16a645b856b244e2c3459685bd19de2ca2019cb210b522c642b583550146029488b922700661ab459a8b0d165a17cc5a6867b02ca3d0456745a9875e2c822b5c75d1649152e22685828a2b2cc433a8b4c8a0703dc095445f95da2aac57444298a061b4a1a1cc410b9a305a19ec07f12950ad615a8c4a86430d4c46542b580fe59d2155c2b500ed08de03b91e71b7d01fe03f823711722fc211bc83b2bb228da103c72f0e6211740ef81e9111601da0a9c07f0be2214c6688d6680ff01fc51b95d9107d01fe03f85f300a228dc5f8835902a622dc15d8d3b1e220a8c9fd415380fe17cc947407f97e228dc0a98a5518be2dbc2f690e3182e16d4620807f1896081c5d492f7139a346c10f8a3706b2438c61381650e0a480461a904517b636dc8814207946e0d6452a96a516de438c6138c171882081c1d7816517861c1461a8fc72c0a38cc4ed8bdb1a22271c1c88cb0840f28dc52a8c5f16de310462c8c27182e0594530407f946e295462f807f29f62ea20a9cbf1146e45d40288a3717e20d6462f815300fe20ec5d481bb88121b120a9cc05146e312c9658359116e0aec69d8e5d046a070cae0413988da03dc1988c8b043e3b4c792842f1eea19e4a32407f8b6a01fc5e1885b2d4a305c5b78bf101b20cc473e9101186a328455181cb13a21cc452b87952b6901fe42d96a5182e16d416b8b6f02ca03644b5857317e227441d78a571ace215447040458a9602fc022892720d101160dd8153042e152c05f8045005a323c4c18d7307060b1c6208d05237a218c13584e911ae360c49889c7027201fc00581b726f106ee2a580bf124e3174872854b017e226c1c182c705e2249c62e930901962dbc06c8c1721a654820acc5ef2131054e2a580bf124e317444d8d730706218c8728f84817f054c05f8d7307060094431889b05ae4d5c7e6805d02b206ea0a9c0bf1ae60e0c01288631136085c0a98f8502bb0cfc5ac41539ae600948de838310c613a4022826b005a323c4c182c711ae360c49889c702720f0456e820700fe002c8c741399ae60e0c431804513064ffc6b681b70c1201fa05fc927004a2fb2041c69f003901fe0228d73237a09ac1c1886309d2323c01688f712b223cc4a288d71262260c16381db1c764dcc05f81390106060c6674025808a00b40a98927191e260c44d8d7307060b1c0128c5515fa2da403f91bd10c6081c19f8a2d1f0e108c13584e911ae23cc4fa82371262251488e8e3b03b628fc0db8d0906ee3e2409c40259ae60e0c012815d00ba085c19082ab1a0a2bc410342ab9ae60e0c42d88632be2158c02e8217237a13a4022826b005a323c4c1889b058e2d84614833f1f0e108c88e88d711e608dc51f8931128a38ec15543219ae646f43ca804503961cc48fe42ab9a12076c7c4918e846f35cc8de838310c613a4022826b005a054c647898311360b1c19f8f8711ae23dc4fa90591262256488e81cf26e628fc09c8d091f1105766b9892710b600948de838310c613a4022826b0f2a00b40e5854b191e260c1638b6b1f8630f43008a8b1f22304c47b895902ba2e246c182bb138e08dc5df834d046a01448958c472ace073c71d889926e508de022802d1ae646f41c1886309d209ac64788d71262249c4c182d706be3cac05f81392286183c7cf415d85ae085c08f4025808a249c1c182c7046e00945b581d5188e226c0308c1306760bc406590d320b90096493823716d6009442d82d706be)) (q (ReplayFast.packedGroup 6 0x1d643ad874d15fa2b845668af50f6a36546f28ad115ca001c4238b04800f16ec2ab803d008218b40358aa305ce218a002c041007e12445768557007a1a142d189df142a37041e38a6513b627146b980810012001c0028a6d04562bc46d18afd044e2c1431386130c2a117c7af88630f5e1eb40a88ac088bf12445768557007a010434285a3078e29944ef8a1504562bc46d18afd044e2c1401f8dc113b627146b98a6d0b7908ae020849115da155c01e86850b460f1c532858d08be010401f849115da155c01e86850b46277c50a8dc115f216343ea87dd15fa22d414a8af50e9e1d445708acd0bea1514a1b88430456209214ac8b501c21e0c3648855052916f600c86271ebe218c309861504da137c0a8905889ff1a14338807f07c22bc2248c491160216f457885c1109e2c24020803d0cf6168401f84fe8e3b447456446878eb22b822dec4911602213c584858d007e01042de8ae50b7613fc80b45bd89222c043ac8ae10d8e14563a68af48a071d4c580449182ca12442f886470a062bf43a5875515ea446c5704503acb20592248c84f161200fc020849109ff277c50a8dc110a62be2248c84f16122bc433d803d008216842e18ac886c718541b1887e86274bfc5fa85d1180d0c1e7f18b9c83bf30bc1138c3082b32fbc7708be6814b57c47a09001014a51e4a3688fd058a1c7415e40dd866e0af2052c365014629945318e9b124e5a82051cc892b3221ea050c8e50706295c4b3952480fb059427f407b866e2fea03cc5c31ee5015e5f28e7d1875015631f8fd680a73354ab18b46805300640148a67009900ce00c80290076326200cc05500a6015c03c807b00fa00645a283071662059401985f101422c94363851503bd02861838b3100322d140b28033294210e4b1980cb0be22c340ac8b2d0142028c052846d0b8e12444d9892919f604b2019c019168a0c1c598816501ba2c340ac8b2d00662c4459a888b0b864d9c4fe8d091ca61f543ee8b411e222c82183cb0d060e2d240ac8b2d00322d140198b1101460294300855706262cd44458acf0c4e1b542e18b19140227fc73f89d11ae62c949118b2910c641946e6837d22ee2c52189cb0d060e2d240ac8b2d00322d140198b1107c22d3434285030b6a17c42fa8b29164a0144316846d210a293c1898b411672036445a91ad279e2c5228ac01919a22d12281c019168a140c6688b408a072c342818b20860f43641838159165a00645a28b0d0a2a2d341f08897166a33bc2e18b251126235228acb0d060e00645a282271682056459680331622421459285f31ba22c82183cb0d00322d1459088ad02ca2cc40ac8f41044e2d0459680331622028c0528503166a222c56783068a0705645968019168a00cc58883e122f62d348428b24860f46b458c415982b22c820efd5190e962d020acc033162200645a2835902b239f45a0415980322d1475487551649006603e807b00f2015c029805523ee204c59081df0032145445d81592c22238410a415980662c440ef88bb02b22d341568b25060e2ca415d8de9003207d428a8b190d0e1f1c48791e7161a3834596850301ee24846458ed3063a50a458a415983be0c1c5948033162222ec15d8de9092e2d2400c81f50a2a2c6434385bd0f2a1f1c6f991e7035e0564592890f106a294c51f837d1916506c20a8b15076e4a1244cca41147e35cc68488611c2a21f236bc7d5101e2a3c381866f0b6a347c43d45bd917600cc58882bb003207d428a8b190d0e46bc7b788270faa2c4c9a78b1d059a4e7a24bc7c319820632183c687121a00cc588801903ea145458c86870142028c51f8a491916374c59083071e462c7478a8b15161a03642ea812c860f077c0198b11164222ec15d8de9148234445a680dd055a21145928b490ba22a8c0658307162a036458641df96422cd40ef88b1169216f436b8b29165a1d640688b2483bf00cc58882bb166a1a1c44c8b490dae2cb40ef84970f2a37cc2de8b290d8a2c942eb8835148235cc7af8b3100662c4404a8b15008a215c58e46c58bca57822dec6870b9a18dc2de90c2892f2cd40198b11057622645a481df0dae2cb400c8f6f235e584441392ed16261b1424b48e183861cc2362d263285642745a68b3106fa1b1224bc497143a2c3491492150bb62c544828b1c83bf00cc58880190a2a1f14b08882709de1cdc0ef8214913300cc58887c3219a380c00c803316220aec7b791af1626433459a92ed1982287484e86d7092e2cb23b6c53d1f3a1be200cc01923d51b6632a90788daf170444c42ad8a8a3c1c350905f2a1e0aec3fb801d035a240403286fe80332c844098019163a1db40198b11161a1a1c15688350b6a50542ea874d166a2ca459c950f0f8e118e8f3911a855b00cc5888b0d00322c7434388310142028c5208a3f149235cc6848dd31d9a238458a86d701da04ac2da9415166a22ec82f950f0a8a118c3ea8795169a217c156887a8daf2c3405180a5125e2cd4a0a86d70db2140c3378637165a4544594492f961a00cc588883120be15143ea89310b6a17542e4846316522cb45a68815246a24ba498cb0d0d0e02840518503025a2cb406c85e9246a21445948b4d102a24be43d866f2d2923860198b1100322c7403e807b00f2015c02980551e2a47da00cc01916921d4c5a088e100662c4400c8b490ea6) (ReplayFast.packedGroup 6 0x298cb02812a95d344bc14e42f985fa0be411a4ae59732155c5cd4ae1a29a0d9256ec6db16a12b661e38a44947b28f45fa4a4593da295c53286150c262bfc522402786aa45ec01383f695ab231c35b4ad1988a089c6244acf91aa1ada566cb7d22962dc45a88b791d5e3a347ba4acb97322e6c5a98f2f17292b26577875d08da2d445c280f70b8e1c34ac14139a42a104200cc01902712b0e00c8c80958300646c14aad80324162143c0191fed00160028019050d1a0e00280190d050fc600283f0952f001400c9300951f001400c90b894bf001400c8a5e92af001400c8956950f001400c8e0494ff0064002921080b7001400c805a843b001410e4a71800a3f4a537c0051f7929b600c80052365299e00c800514fd29860028019162d2956002801922f9292e00280192291291600c960a946f00646f74a2f803256f2405c019101528760028e42942f001480e4a03800a29c24fac00524d1279600c80052821191600c8644936b00648da46918032001434849b38032001472043b9803200141dc459b800a00642cd4371800a00641b8486b800a006443549af803200147054975803231824b9c019240d25ae00c920492b7001400c8fca92ab001483b452d800a14b24a5c005003226ba4a4c0191c0d251600c8fdc92630064561450f8032143a497c00521cd243e0029086921b001486549058032001486748ff800a006483f48fb800a006454b48f78032001481448f5800a280a479c0051e0523c600280191fdd004600280109193001446448ef8032001482048e1800a00647ec48cd800a2332463c005118d2366002801918fd235e002801911fd235600c800511f52316002801911b1222e002801911e9022600280190111210e00c88d69027006447b40638032018a3f8c01911e51c7600c8c968d6f006447746af800a3f7a0fdc01903f51a1e00288c48b83006400288f08b47001400c89b48a2b006464141258a060492288c335214d140e5f28a4517c113fe08f836488c30f1c7ba947087f337ccb2a431daaca41c45c1419b864e066c19142258b06089423042e7a6c62f5a09dcc5d17ae311c5df87051d0502de00c800513060b346448aff077a40bc8c981890a223fbc04480bb016e25644e38f2b06f2098c87f412b800a28ac7948948810730bc3168c108103149c40e406b80d6441c5be406b821e423c5bd40418aa2188c2e68d34807f1d345dc403d8d36020a01dc51f027605d2004c2b91ce100160028ae9008200247438ae5007e00ec01e8d51107620e4570832d0b6a1d745648acd235a397456a8ad1058a4d62020cac916022b74004806b16120b9c040884f15da0014574803f007a213457c870d02561a744288ad900820edc1ea965f15aa211429e831d20e62c144b88551008a2b941fc8ad080830014574885115b21a74a358009109a2be4386803f007a01042488ea7108a00743ea8b05035a1d245088a17008a25e456888dd0b52476c56a412b801201ac58482e7010200fc01e8af10bb61d6c566812b15aa214456c82cd236e20d2248c6af27d904ae0358b0907aa2bc42ed800905ce02040028ae9007600f487e834d05762b44987841706ce068c3f8884510a204ac57c8b0515b21adc491408186720cfc1a08ad515a22b7456693ef21f901ae173849115aa2b2419c808115e201ac19c874d15ea00fc01e80410eb22b8427f8af91b82285c4bc8ee51da62b645688f1515b913fe0028ae90bd21ed48ef8d9515ca2b442ea8502810301ac01f874d15ea124456a803d01023b4c27f8ad08103010401f874d15ea25d44bc8a151496370441a8af90eb217343da808115c112460358ac909222b443a6850315ea16d42ee85d515c2477c5724503867e00fc01d803d00821d3470c8af5148e292450a8dd30ea637040948afd15f203643da8ae51bca1a1a27fc45f15b9124638f851488bf0d4c683802586a607ac15d823524521f1439b845900a1002656e802515a2002458087530eb21d6c3a68afd15c22b3457a81eb06a6341c7e49228845717946bd402580122c040128b090ea608ac57e42e78ea62bf2012cadd007e010422f8afd117622c45788b05092229045238025142a0b9c56c449180121c74580445f8012140a035c75b159900260048af500d622dc56e406b8e962bf2004c009159a2b7445b806a85cf370442a8af880d71d5c57e4009800a2ba41118b0505ce2c240048ae502ca2bb43168add1ad222dc1ac8af115fa3aa433a891515c100262f38dd115b900160028b09001201ac173c8a115b901ae2488aed0aae00f4020800909fe168c4f1897913b634440028b0907c22bc40358acd0eae1d7457e8ae1243a2b24572906515a21ab456e406b90760cb48d68e5d145e2b42004c005161212445768557007a010458087530eb21d3457e8ae115ea08ac03587c70012437c2d1926b0b7619bc578950915c90026580874d15ea1d4c57e800516121d6c5668009160a01ac3e289db133629241738ad1008a214456c42e7960207ac8c8832d13de2b22115c8a515b901ae0048b050e9a2bd43ad8acd0eb22b842488aed00d602066f28ae480d716342dd90170c5a276c6888e6b08721cdc0f58ad11bce2b22004c005108a2c22003d12b03d23c12002c49115da155c01f803d00821a142d189db13be34446b98a151b822be40028b010ea6)))) (q (q (q (ReplayFast.packedGroup 6 0x2952137ca6504de29a260cca63138a29944e8862f0ae6053c30a46bb8bce57da0c0c6bb030109c613888d5281d2ba69b7902e8303315c045916682830504064408b83022e2c04595048303060435dce7d17dd060662b94f10117060404585ed14862fba045c18118be30940458b6d17de0d3c1d791391486364ca568c3f252a16d40b28c1510f632c45328a69037a3b3435d408b978230940c08b6d01ee2fbc89c8c3f252a290c2f98165182a022c6589135078e2e9c5328ce51ee1290e89c95f71ba22ba20c0ca4318322f0464781809963188481595f0991f22749044c19a1f62fba0c0c84f18320f8461f88390bda17cc0c08c252be230545b69135174e1ab45f741c38386084260cd4871487556c5f747c590a22f622bfcb69187630845de8ba32c0a2b6c4ed44818f8a3eb2181c077245205c4180415f82be59bc1818b3d02be290c60c8503109e2144aad8c9d1fb60d946478ecb14ae259c67c830707060b1c03084808607057c18188772cdd15f66be811e8607140c0af8a43183201fc871884f10a232741b2870d19ca0ebc1838e4b2a5d057e281815f19ca0c0a240ccb116bd0c0e0af8a430a06216c3378dc71f8e01fc6e6912f10ae0d5441f91952bbe595418180910afa15fc97192ef1eb2187c0a2809909010c0e1aa932b0606019439685889b8f057c67cc6ad0a05057e18385030cde057c7e388a110a20d944938a1112e20b1c5218c192ab633bc6478dc7075e56644b2870d19460edc44a87d519f22c726e3c50302be3f1caad8dc682bf140c427807f02be0d6473e8b3d1b261d54a174dcda50e1d2c59e4dc79b8e2cf26e5c95311b12cf659e8c3a9b8f1d5c64741c98f32288452b81c89b7f45749b0415f909e057a6dbc8d515b1323e5c0875f16f9306661c875f183d290e429884d1f8d1d7e33d867100fe213c0ef44c988f613222e4c5c90ebe595a51ac66119d920162a084a884df27441e3880483bf09bc5bf81df0ea230aa405c97310c519a664791868897179c8c38ad30cd109be0ef8c2b0e9630bc73e8be283bf1c5c0ef8be3114222b445b88b900fe30cc6178c290ada3024af8826f089637441ac8f150b6a2e6c40584851d522d8460c8fc71bce0fc443d8d11100f27fc403444b83be2f8c45088b70ada0a74405426f83be2f8c1378a35089606ee1aa8ea900a206ea225c1df17c609bc1aa8a351d522fdc45b844a946b077c5f188ad117215b4af88c33114201fc45b8fc710160a9c84881eb06fa48a47628a431391202e0ef8be3116e4a92137c36503be2f8c45688b90ada57c46048c291866228403f8b9b11ca09bc52b8a5113b6298c4e88a3518323f1c7a085b71bce39646938a2b1b5a34c483e880a946b077c5f188b7185e28d46e885ed22bd28d60ef8be3114201fc45b8ef88adb077c5f188ad116e228445c912f254908c610c805104610a5e45a86aa846307ac1ab8231046a0a5c51a8e4d0ad9369e1118d8d844e1aaa0efc1df17c52b5e4638ad883bf35f45bf908d15ae35f45bf883119de35445b08c190d5a43ec5cd8bb512ca36343ab81de9b1b0b1460483e1186657c4448838303252b5e4188da7185e077c672922117362b5c8258d8c95af20c456b4da79afa533256bcbf715ae30c26c6cc2919de354460495f116c230647e391349b071d4c61846b58136025c35a4d6782e20eac18049f193e2117404a4d3b866a328a321c6431b8e1e4a695c9c513b5343682491651a6d33ee660968899ef59240c64ccf8f960632664c243047a29fa658cb610ce22d8a650d15d012132660c7840e992f19bc30f8fc6969b2d3470885bf16b5323e77d93711c8d320e57f907b205d320629191ee87b700741ed91571902147c0b7825306f5320623e8e089127224c8cd4c7f820e00da63ec0912cce4572590cb21097131861d886b6969b170c7084b4b8d725832003c661000d2d260ff86c5000f0bb400348158bca20525a2c0910b092d06743886f1aca22b41ad4b3dac12308259ccc2b2c622ee2143c385050d2cd617e8588966309142cd4b2da2ea2ca611392e4964b33b443a8f05057253b2590c9b711b12c0622e8b0088130d646c980511afa10249e74b1d8eba2fd258ccb71172a1dbc5d14b178e3e4f3a13dc27b18f92c566018c3f0bae18040c0933c962357ec94f4b0d8bc6375a1d6c3ad0e692c263ad8b78960b117427d40939392024a1a4c1eb06923fe2580c7c50e6d0c860ee83208b932d942e48c1c95fb1d349854af98166217a049c093189d2bd662d8e3b188d2bc645283d511292bb6173895e95b31e8c3d086b694e330f461192890ce2213c6184a45a09229fa314c61b0c2e255431487f09223200c00d48059d9a14ca07ccbe31ce60f1c5f28a9101f22912256c62701f22e4a235c55701ee170c8818a9115b10a3e2ec8331058a29945318a691d3635cc76680f31c7a218c29683c3051e081474f430b8fba372c84040df8ac617cc5ad8b6314fa037a07cc2c50aae0a4c19880f70b8658145768805195a276c38287dd1ae627142de40df8c4e16fc06f89db078e35cc5008a6510c638f453840df858a189c2df8aed0aae12b423591030cfa037c5318a691ae63b347c88e3d20b642c206fc0f9058a233c515812b0616235c4b38911119a06e469582f30716037a095ca0102552bb62ab91bf138e25841e289db13fe) (ReplayFast.packedGroup 6 0x3aa413b885f10c609b4aaf816503be19d42358bff172a2d6c3ee805920c911ae1f3807f0ac605940ef86750c6e24545588b691bea273468889d11a1227fc4a491cd14563d4446a427794b63b3452b89d100fe158c0b281df1bea1e4433a90651d462e52052c563014a33e206ec4391d1d02961f3863700fe09dc5318d7310be19d42a889c50c26137c431826d0c2a05445348ecd01ba1c5c052802f083e018c4d184490b96123476e40a584ee29944e883e70aa202942b18637288615c213bc3e700fe19d42a8860101ba02942b1863704ee11ac2b884390dde1e0c9c78ce51ea60b02377c07f275a0384397446b8ac6510a1b1c0b1029e04da13bc07f0cea154431b89cd13a2265c52b885f10c605d6136861502a2184c26f887f10f628ac1b181830ef2142c1b288552a45037605295d303be55141f3807f0cea154431b817514ca298c53489d11ae62714766885f15f2218c309861509be1dd40a8826d01ba39bc54a88130e0a263c4b08e83058a0e320bac3e700fe19d431b8aff06ca05d44e88a5708d505d603f83e70cea2bfc1b2887b0c6e2154a468e6f03ed01ee31b8a6514c629a44e88d731d9a40ec751807a81f3272475f8af881bb2fec5548ea3155902961f3807f0ac605940ef867501f205d413b80a51e1e2f84548897517cd029613b817507ce029406e880300fe158c0b281df0cea1544242863706ca1bbc52b8a5114b634244cb8ecd10f621fc5158be70c26185428581830e0a23644b08991017a04dc02f814d04e21b52377c3e702ea18dc235427782ea158c0b280f907ce029406e880300fe077c31b8ce5023e40041b2827708d619d451585632002154452b8a5b13a20f1c766947919b60af43d387051f16280c46b42778cea154431b8a6514c630644e883c71ae6336c2b982bd10be2acca12880682eb03e41f380a501ba200c03f856302ca077c33a855110b6198c31b82771486339445b86ef19c616d40ba8a6514c630644e88d7324e2336c2b9885f1566139c403c9730fbf036454b41758b6a19d42a8863710f61f5476382b9081a100483a80770fbe1e547af8e1b14a2032c4cb8eb702e91f7e57d881c84ef03e41f3807f0ac605940ef867504ee158c8a242778eee3cd207cc0f910b617b45218bad10b617b407c8a43014a0f9c06e880304ee01fc2b1816503be19d43ef83651e6a4f7c1668a6516b22ddc74d8d3a8fbf19d431b835f0eee298c6b9885f15662d6453289d10aa2173c60c857119b6139c4b9477790aa4e3a07cc0a501ba03e49138be681f302942f680dd01f23b7c99745bd9ae611ae42a8af881f31c141f380a501ba158c0b281df244e11ac5c940dd8ac60fda052c5bd07ce01fc2b1816503be037407c86370eee02949a68de10db64baa052c5bd07ce01fc2b1816503be19d406e82d701f2216c31b91dd057622dc2da8ec70faa21ec5328a6313a20f1c05247778b7a1f7c06e45bd87ce158c0b281df0aa2037407c85ed0b7a29944e8906525d647745d68be70e0a3ab22dec3e700fe158c0b281df0cea037407c85bd27220d6475445bd8bda47745f3870508d7154431b8b5921522eb206ec56302ca037210ecce92a99037607c83e700fe158c0ef8675043a39f41ac8ea92002037443d932d10aa01fc33a83651e7e2bfc5de8bb912f62eca06ec56314ca298c1e38d7301ba408210ecb9307ce01fc0ef86750c6e343c2f68b59175a11ac5f040f9843a200c73e82771cfa0f9c03f85630c6e2d645d68b930b9e05949fc8f4102be03e45f042778e2e0f9c03f85630c6e09dc0ef85510cea2d6475a8a91175a173c06c89cd13a20b1470d8d09132e295c979887b0eee16f23efc2d707ce18dc3ef421d90b60f9c31b821d1182354472e87df82be4b1210ec48507ce01fc42d85630c6e290c2da85ed02be05947a0821d22261f7c78a9382843b158c0b2807f043a43c23efcb5317322e3c66289db2a99087638b8637043a2d545d983f1198a201c729421d8e2e18dc10e80d901b62d7c1f88cc51ca63e2c51589ff0fbe23d4369421d8c6e205c5af854f043a396a40bc2c50c6e44d419896a3153a12c45008a651e520e245158a6e87cf0f9c61d8c9d102e2f9264ecc9f07cf340c1f3922717c90f9e2b18165193a58a40af8be5116e339467f83e69abb2aec0ef4d0397ca538445b8bf91afa524267cc16503bd205e2b1816503be18b42a888171882340c3568cf89a0722846a890fb0d5a057c1f3c3e7176d205e5b1856302ca077c316885b100621dc809939d053a290c6818df702be205c7628b9d06fa4242681c58d1ba21d546fc4cf98ac6557c4278c290aa2158c64e8cb30ae627444268a571f412ca61c388f693f319d47688afe8a9335742778548915742ec5bc47199096022a0c0c08b1096022c38c808b03022ca442481df044e22ac2ab93e92a0522ae045818106ca2ca49d388ab1c960f8442481df044e211c4e4807f27d2540c34292c313f20ef44428a6519f225946814cf987c201fc42481df0d0a4fa474d83c71c224f14afe94669157022c0c08b29115633fa658c7870f1212cc25a84af0486091411e8cb112be273467c871d0c5e590a67cc8ff11b21a2c7334cb185aa0dac46488850d16236258fc4b5095e08f456a41819506022e0458c4903022c7a647c3b71b3529564ed83c71a2229947358573087e)) (q (ReplayFast.packedGroup 6 0xcde9fc8dda85830b0411f814f017a1d543ab874b17f64fe45bc42c1847e053c00685ed1a1e529ca7e423f8ac6400419b800d109e077c05e815f058208fa19bc14f0d5a0032160c851001905e60068851029e003444e81791aa2057c3568563200202f442781df047f15441b2884d17c22eb45ac8be90e1a38ca0bcc14f19ca00348d394f4829f00340a78179047e22746a88b951726556c9f9423f87ce05e45d180bd171e2a1411f8717001a213c0ef85510c6e2d4c2e782c1090a21345d093190e1a51447758a5112be12bc25a82cf05a2285a160c179201109064e88cae82f300340bc955b017a053c4b288a11aa20f9c2b19443109e21441b28eff0eba3a220bcc14f017a0034427856310b605e444e88511aa256dc8cb4179a5ca053c05e800d109e077c2a883e70c6e3aa4196835b042e2eb4162817914ae3e4442f8a9116b24bcc6698beb0f522b020bcc2c5001a213c0ef855107ce27444b0906502f108fe11f80bd001a2cac12088511df90906006884f03be15441f3863712c2295c428836507063c24432423f829e02f4006884f03be15441f38637173e1d2c5d1889d10a235447258b950b9653520d4c7050ddd069e52b8f29051606a20a7c0bd02be003442781df0aa20f9c31b85632002053c0d38b8f150a2e64aa680f7258a276c4f18d11138a25e42b985710c26033c20f84db047e1c5caad8b710eba0cd41008a17059e0c6a11fc00d109e077c1f3863702be053c05e81a7171e2e64aa689db0ac635cc962885b173e0cdc9d98e7d2015069e0a78563200202f4006884f03be069c4b28a5d032508ee3a88bb8834f003442781df029e0f9c83289cd043e057c2b180bd2ab6553a0a7c14f017a057c00683e70c6e556c962414f96be02f42b1900102be00341f38637029e05e638686ca829f213c0ef855116aa29f45a98b510ea208041629541138e20bc4b0895f1de652f44ed89ed139a11b433e861320fa54d442684db142e299c5b38903048208ec53f40bd801a0f9c31b81a702be02f42da90fb047e22740a7817914ae296c76686d317c22fac133c1bd1eb905e60a7823f001a227487d83e70c6e51ba0a7c0bd047e20dc0d3800d109e077c2b1814f1db605e4559837d060247cc01b96671b7d05e638b80bd047e003444e81a70ac617dc87d84850b6a057c42781df0aa20f9c31b8a5714a227444cb8d330ae615c4309861517d610b405884db083e05e43888a16829f1c5c05e800d034e158c2fb90fb090a16d40af884f03be0f9c31b814e847f08fc41d414f909a053c4289396829f154431b856314ae29444e883c7132e34cc2b985710582184c30a80b109b6107c224870d029e285c4ce896112560b241698b531732099c09b423f869602f4196800d0ac643ec2da884f10b6214465f41798aa218dc5598eb914ae294452d89d1132e3b3469985730ae2184c30a852f2afe3a8c058841f02f2112450b899d12560ec446a836309721f6c11f8cba817b02f4006902d10a235849ca442d86fa003442781df0aa20f9c31b842d20ca2d62216c42d0b9e15cc8bb8b92885b2d7c2db8e5b019614145a940bd885a00340d3902d02be213c0ef855107ce18dc5598a5714a2296c4e883c7132e3b3430a8beb1d4611ac3c8895f017a1ff46b084de8ffb1c5c0af800d109e077c1f3906505922d7c2db8d991dc62464abf8a168f2311ac38b842d001a069c816884f03be2acc52d8ecd07ce057c31b8beb1d46295c1e389d11ac2137c8328b5f0ddf16dc8b48d990ffa392226fcb990a662e52235c00d085a40b4a75442d9cf200320ddc02308f9069e0d3800d109e077c1f381bb1d5243ec1a58beb16b22e4c426906517d2274452b91c88377069c00681bb2ab64b920ddcddb034f0034427889d034e0ebc6a8883b065a21442b1885b232d003600680a5075e06ea186c87b10aa39520ddc56319f22a441f3807f0c6e154433a81bb06be0c34684899710fe21ec5158f890c261854285813506da23644af842d0e222322186c0a507ce18dc4e68a5110c64e5c1be830c83770f9c03f86750aa20294184863700b22734528886306fa06ec5c9830d86960c04065830c83770f9c31b8563139a154475a40599a12265c43f805910f501ee33a8d09132e21fc51591cd0c2a060c02d40599456184c30a81830a16016a006c3e70ac600340af807b02ca01642358a6514c606ec4e88d731bea472442a82c088d70f9c006815f00f601fc9d6887b21d6137c2b1816514ae27443ee8df480b3158c0b281df00fe18dc66a8de100b203e4242846b09be295c4e893dd1be9137e54591d088d7158c0b2807f0c6e29944e88df50e960fc213bca691d9a3a8c5fa83f1172906ee5318d730ac600340b28f4100f60f9c31b8365272e047c6e885b5222501ee2b1807b07ee376a03dc0a5069647ec006815f07ce18dc6f085b725d636d41f38de10b6e158c0b28f4103be057c052807f0c6e4acc72983b71b1e03b472c8a552955016631b8b4700f6293c93e400d814a0f9c03f85630c6e01641a5816503be19d40068ea903762d1c48a9614837746b40dd8230801b05940068d6080b301645288d0914ae27441f3807f0ac605940ef8df50cea368a02cc05907ce01fc31b856310c6217c1368277053a2be442a94a284ef158caaf933908d62ffa02cc0a507ce01fc2b1863706a2) (ReplayFast.packedGroup 6 0x29247668a3f1a123e5214ac3470a8614f489b8d56847f4b247384231881e206420941c993da27144e88dbb13fe472a0dfc8bb057654dc8d7419383d244aa019c14f001a216c5f28bdf01c6006490e807f00662f840e482311a9e064c0df4231801a2f7c00c803317c20344a7141bf85ae00345ef81c901a248746c9807f17ca0d6c6a7885517d22be40df807e839300345ef921d00fe216c2f98be505ae24b408f836510aa2fa40c981c9037f29446848f55037d0726b3c8af88327215c773408d8c760232019c00d17be00642f98033125a2ddc8ef94de8067053c0068bdf0032038c90e807f17ca364c1968bad058a1d7c5488b590b8603dcaa0803314ca3a6c1e380f31da639cc33c855b0a2900ce0068bdf16b2170c5d6875f1522350c515887b1f162354b3c8be7006635cc7c89425126a1ada019c0f712e2276c76987471f7100660068bdf029e0b5c5ee80190b6a179c0af8be108da00cc03f819306ca047c49389db14c6168479a887f01da323a0c9c193037f215c0ef4193806601fc0a7800d17be00642f38be102be2d642da8bdd17ca0b5c2ab8a1b224a12b446f888113b60f1c0d2892714ca05e6515805a806700345ef80190bce2f840a78bdd17ca213c0ef8a1b13b62b6c0c94019a9ea2f74071800d17be2a440a78be505ae39e403f892d16b256dc5d685d9058a05e4310863b0c7a19a42c2815f17c2032c23680191eea03dc7b986a712c624841e38205078a3d8c0948a650712350c019417981c639e40bc81df125a00345ef8bad058a053c5f28bdd01c62d642ec807f05ae56dc54881bf02be2f84aea846d00323dcc42a86a714a227f41028be9078a218c150852c837f01fc42b8d4e82f3053c0718e79125a2eb403f8b5917ba2a445f282d70c4e19d4aea828f0eed038ea75814f10b62fac0bc8bf1109e077c5f28ee701c600345ef8be50be6179c5ee815f207e2f82071c85b029e2f940bc8bf1109e3b9c0ef8beb001a2f7c0df815f17c240fc5ee902b08b6379497180e32a2906fe0bc8bf1029e06fc5f5800d17be116c9a041bf801a2f7c427885b0b06536c225417997d6216c0068bdf029e21dca75912f268105662f8892d052e33ba0a7c159017a17c40a7892d0d550566b2c80bc829f02f4b2c8bad02b20b141f0807f017a17c4a7581bf06ca215c2b68855029d05665d682c5017a17c41f0807f05ae33445f594eb01c256dc5f48799029e15b47d788570196583a0a7cbe9217a2fac54881590d0a053c5f041598f324eb41498ec11a82298a0a7c70d0cde1a2c34481c90b56284c4b084650e9215742af851481c3038c10340bd801a2f7a03ecba101b22d9a006c0e1001a4e9c07080bd00fa00340ac85eb029e37720bad035221d05660ba814f017a216c2b193c72ba6077c7a0862d02b232d20bac07d17d5053e0708563017a01f41188dda80fb03842b1800d07c201fc0b281df0aa218b40a78cd119ca16d42f5911300fa1f5414a938f0d0a31aa0a7c0bd01c2003445a8f0a81c302f4006856310b603840a78179116a46b4ae981df0aa208fc0ba8bfb16ca4f0c5c1804b01b20cec360962506ca275c494812901da4b845f34175847e574c0ef862d0aa205e40a7800d116a46b407080bd02ea295c4e888ab0ed22d6c6f394991382221a0bac1df0c5a05d457c423f82f2053c00688b5235a038405e94b482f302f4070856310b605940ef92eb168e33542a8862d01b2174c70d96250166274452b817591ca47420a7c00d029e22e407080bd07c201fc2b1817502f20d6441e8165168e33542da85eb03be43c42028de082f305d4006814f01c2158c1f0807f19aa06fc0b28d6902f105d600680e1029e02f4a9f414f8ac600341f0807f029e08fc67c414f81c200342f58cd117d602f43b040e1817a0034ae981df02ea17ac66882c127d22fac0708b93057a3dda070c14f02ea00342f582c127d256dcae981df0c5a0f8403f80e110aa1cc41b293971c964f7c0e582a91ae6352c5c742c1801a02f40ba85eb19a2376a0bac14f2ba6077c3168551017a00341f0807f066e33442da82c10d0a38444ed83c71ae627145328ab302ea217a160c0bd029e574c0ef82c114790cde05e814f2ba6077c6ed82c1801a0f8403f93e9047d053eae981df017a00340a785eb0e8a24b458c800d0e8a45c41f085eb125a02f403f81bf06ca215415e8b5116b61dbc5b442bd81b22f745f58be90f32174c70d414f801a45c418495d303be02f41f0807f029e46b445a8beb17ba2d648428be0829f574c05e928b27ea077c3168551001a0f8403f814f16b22f843428de700b227320a7c0bd0ac6216c1af9196817b158c67c885b001a17d41f080bd148633442b1814f17d618b415e93971d9621545f442bd801a0f8442d8563017a17d46688a43029e18b45c98551107e0cb452b89d112ce0af41628b592192036476442bd801a0f842fa80bd19a2158c14e885b148624b45d6423f97262d643168be10db62eb205ec00d09e602f20eac5f5108105e600683e103be18b42b1807f21e205e452b885f0f4a30745dc86db16c905e64b383c7057a05e43428b5f16fa2ecc0ea84d282f318b43d2885f14a215443b1805915ba2df20a7cd0f07ed02f6006917922f653aa006c00d029e05e411f82c1017a17b4a538bea817b05e405e823f029e0cdc16081791685))) (q (q (ReplayFast.packedGroup 6 0x3fc09380831769049e0ef8c310a1a06fc61490c30b9a19a40938b9a871b03bc435415b87863aca0abc26d131626fc512838d00be056c0ab84430f6107c61c8830506020d4c0f844438af2110c21446db8f460e1452946d786e23222365d30f06cd1a9e1a3832287af077c618850d10690a4614883d6837f06fc5f1465d8a8a17a4b1d454b9286076a285c54b0a1518ae3e3912a8b9f152c5a243d988ba1cba0dfc6cb037e22ec1ec880f033e30cc31586210cba173c37f465d837e197461a87f90d4119760df83d9033e30cc31586210a1a22ec0ef8c310b9e1b5a0cfc80f102222ec3e48ced198219740d784150dfe0a940cf8527003918ae28681bf07b2203c40887951176077c618885f14ae36ec41a85b50b9e1c0caf1870100ca427420a82a50039173e1ec81df186206bc31543d983be30c433e8bf72a1e173a1e6c8bb1f3233ea199c2bb1bd10bae81780f301de14520dfc3330b6e30bc1e683d9037e0baa25bc54510390f5e14483d687b30f646154463818e0caa1ecc5b7185e077c61887650ece2fdc82f8b7e879b16dc61783cd0a8a10821e6c37d079a30cc28685b7185e22ec0ef8c310cd22e6c1ec879500ca118c6158df3035e0e543818bcd0b6a4662231c5b7185e0f34619850d03be30c43a88b7f20be2d845fb85dd14a50f662db8c2f1176207211fc8bb047e330432d85430f921bfc2038822847f22ec11f8fe919da206c7b3423f917608fc43a945b19d90f5e3c4878b0e2613742848c61096d0aae4598cc122e610440d782aa8667077c6188669173643b41db866917361afc0ef8c3107ae30d41e68c3307b216dc617853d0a8a44dc1e58bf7176a2f3477e804512e229045318333232620d42e28a5e87b3118c0ef8c3107b23efa231c1df186222ec7df43d98d4e20921e6c6a711661cec2db8c2f03be30c42a28bf708c63fa21e5c3cb07990f5e35383d907ae007445386db0e77209436546db83be30c429e85392ad91b2e2db8c2e8d4f077c6188fbf05760baa33ec1df0eb230c2334c1df1862173c2db8c2f03be30c422f85ea8c5737cc2f5460f85760d4c20845fb8f5a1c722fbc0771ce2183a207c347226e103c649818f012e070c19445d3812a195414a88bb20f21be42e983f51bb211462288b448beb0bf42c245d3812a0aec208913712164ed22e5d10b11aa28da286c2eb03be30c428685d31769143628685cb18562f8c0f5937d03be30c40128fbe8ba70ce45b0450d83be30c48768b9a8843077c2e88c3085d7174c5bf41b982b626d20dad11d16c1020e5208d73192a158c16f82eb0a1a18fc0dc88e916c22a840ef8c31148235cc64a87f11342204c4a38be305d60b7c5248dd31a22020c2ba84210369020e0228bcd0ac623ec0418b7f009a4584b38450d948235cc64a889b1a22158c550885f0ae615e48c6855309ce1fc45b089a101061122093ca41113634442b1812710ba370ca2482f2862b1c4446641279482226c2b18dc305ed03fe520889b1ae60b142fa80ff071236ac17740ff97c603fc1018aa103be30c461a8a3f1a12322c19982c5148235cc64a8a491ba6158c39f873b10fa257c18a896b121e370c5b08127239a24ca07fcaa103be30c461a875b16fe28fc6848c8b058a464c1998a411ae632545238a151a223b4c07f8d43239a14343a687530eb230a46e08c2b185e2fdc45d8c2d05761ed4a6940ff8ac6235446c888b0d6e06e448e8fe110be431c2738ed701fd17d60ef8c310baa2d822f5c74d1855174e0ef906e8ba31d645fb45cf8eb62dfa2e5c1df0e9a30c22dbc1df1b0516a641a8a3f1b5a3f84567442d97be2fbc00693352b6e392c9ca842d256220d45208d73008a2acc5cd456f801a022a2b6c8352ba114be42b8fc68a17160c2c284570a3e01da26fca491d9a0a5c3d3805a825736ec14b812a82f729044e28d730c4e3d7c518817a8477137c5b9823b0a16137c5b996791ff90bee6b285e72c0e161c17d87328a5b216c0c082270765142e26f8b73176200345e082271b41137e26f8bad06b239f46c992828a0b12c40658d7a89bf2eb45d8800d22ea2f02256ca0114ae299479486cf10be218c47984e312e511ae23d924488972ad45d2838310ca295c528896119ea15742af837527fe04cc1228a868883258447743df954e304a0dcc1b90c6218b454c871c83732a84604863f0e3906d62ea80d9067e226c68885730c7e15d416f89c70ade06e4224877103b5020e50f889b1812077c61880d90eca30ac19f8829105a154c2aa963f1f0e0bcc1c48755185e06d468881df18620cfc60485d1010620d20dac1cb154210e422087370fe2018c3ca87b5119a26ec61681b70f121e34285809c810728fc645889b03be30c419f8c0901b2174442d8aa10aea15e441685530aaa58fc31095f10c7e1904179837d07120f7c53387f116fe23340da844b0ed6020a225c89b01b2077c618833f05e6072c3b28c2b090a014445d8d2905762ed46f4822f062e112c1db853d082a06fc0d68b12889701145e681df1862112c15d88bb104e37cc0d7945b29e650ec7ce801c88c71f0c225c765185510b65df8b6b17ae304c6188ba506622972202d3ef0b510f9ea8785fa878b0b1423343638a8a17bc99886a12a121c0415c81ad28ad0cde22d85ef0a8a0b0425481e9009d0b062f78462857b12bc3158612852f) (ReplayFast.packedGroup 6 0x1c341ad8b5884e70d64506414d804e3744019410b804e06040a7800d1172042c47e83592265042e0c08027029e163c0c0800d290a13cc7d44027829a042c0c0800d004e2f7c2f88d0f17250536013810b030200345ef85f117262ddc3ae8bdd0ea21bcc5f34027821606040068027024b163c5cb4027830200341f08f1311fa009ca42410b8216089c045800d024a39f46728b9716e25974a62412580a6042c113808b02be003442a805904762f845c98bdf029a213c092815317ba4e3c5ac8a65078e3dd20a6cbe510aa2fa4548805317c2042c113808b02be0d7c0418ee70aae09cc5ee8a1b0b7e39fc4ed8d73138a48ec30a87a1029a202a139c227011600345ef8be510aa2fa490e85f300fe1f8c64391df0165042e0858beb1726212c045800d17be4b94ab194fc8217212c428850b1e2e09cc0f5810b0a0b5774041427386aa09cc41f419d801a21540b28c0f033a3022139c08b001a09cc2828f3684e721446ed85f3053907160e282728a17022c0068cd5172e44bc80443fb844e3d1a1fbc00d02b1091e6e5824687db2114257435b8b861c62186c9db14350bee00680a5908a022a029c0a505f62f9c17d8053265d0bee18680a505f6089c045800d00a64ad2186c6bb05f7014c052917882c7216c0ac410591423a1a029c053014a041466a8dcf0a15042e42a89c9011602cc0854053814a142c029885510de022c05985e71cfa343c4288163032b215c04141058a1621bc04581051cfa00ca082c50b10de022c052805310aa02cc2f389c92bba020c08283591dd2042e186807e820b142c43780330115014e437808b0bce334436f848522f6053c02940a5820a042c05288fd044615ba052c10b020a01640ca82fb044e214491380a485f719a40828fa8833b30445738c0a832b35a408540a581160294a42417d844602f2085c105109602f2082c10508aa59e417d410580b20414b3c817d021602640ce847d244905f62f3938a82c701fc42a80331cae3512082c1630bce215402c819526c2041411585870b0a05f4038865302e619644288b4b013609641bd83ed1d0e0fec6b2417d832a4d840be807727c206549b0885700b20fdc2f38d6516820d6c2c7963487ef179c4378dd101160fdcb1a41958bce331c2d785232cf211f20b1c5e702c60314063822b2035058e0b18857032a007c0cc8cc68e3303dc275469797c258145ac40df90aa022c0af89c910f6298c6b9808301be307c610923d1d95037e2da805901be08ea13dc27b0fa119f6367853517b919a600687188bd72f7c3118be481bf037c656450d89f2242a06fc5f101ee037c5a944eb8aae525c2ce430d990e327a0bec5e72c99059e275858880b3215c42880590e310566045822719561a5c568405982fa056402c834f1b6603b4671885513920c320b1c16302ce3bea186cd9310b6020c03f883f0b6a179cae68cad02be306c610923d06162fd202cc30d02b201fc041817d06be215402c85e7125a52e433a808300fe02cc91d8a6310f6522c5f480830c4e01fc7078a511a123d4a1fcc34b1b2501660418503016601fc184850d14a2342443d8059203d0c3642a885b02b205f4186912f118237ea186c15900fe020c0be9679061a30e45fc83f90b6a179c2818c1b29ca3d4a1fcc92d29850c3603f80830cea05f41fc871f06a2359418643f982fa0fe42f38d610b6f00645c943f982fa16dc1a59195006e31f4180839b07f1174653283c722062f822dbc07f010619d4186c019061a33a456540598c4e2f842ab80588a1b3d7c5f2415982fa00542f8892d19a205646ed43f7829e2e4a0bec85510a2212c045817d00fe0034607816517be2704af890071eda0ebc608417d82ca142c42585b7011600345bd817d172e17441fb9093182105f60b2850b1096022c03f800d1b2216dc2868c07181e2dec0be8c110ec644fc14e8f7882fb0594041884b0116142c0068b7b06120d7c45a904b17e62d74a4a804b067617ac8298cad149a1fac3f4817d00b517ae0b2808301da4b84b10450d801a143403f45d1916a365a2dbc08b001a01fc6c895f10a1b42dc00683af17bd142e425850a817b02f4045450b8116003447e8bde84cf01fc311867506a224b475485b50da6099c5f045058be6367226fc36517ad12be03f8c5c888712d42578ad488433c142854283856e0a0a193c3271db200da1ebc71d239d0e9673a9446816f36c416680b7001623c20efceed11b10046008893e837f55fc22341b585962332041c08317c505b65208a3f1ae634242e0887a8107020c619884b03be30c42f5816d010640420b6c1b5010630cc3348bcd03be30c40df811f0cfa2fdc4238753185e22c43e182bb074a46bc9d18deb054a330403b816d10e906d621080831866077c61887531bda30ba041c669173606fc61481df186214340418bcd058e01141c1893b148230241eb84430b6a175c3a6862117ee1414615408383be30c42f5885103be020c60481b5088628fc68485b7185e30c42e88c35037e116c3c181c1185a3f1c7a9444383be06fc6148c3107ae175c563874d17ee07fc61541b583be06fc3348b9b185230c40da8621010630240ef8c31148235cc42f87950e9a30ac6f285d0824f28ac26f40ff8a2a287447391528107077c61881bf185219a45cd850d2186290431b8d730b9a217c431838910a2)) (q (ReplayFast.packedGroup 6 0x213c424815301160ef443f8a6514c63a6c1e38d731dca16744a2820314390166013836522060f1c53280591a4e01fa02cd55b003100ce4278ae902a5006601383651062016407080f900f208ec00c80e3042e2e4c5f085032b6e2d6407b85c300662f7405e8bdf19de3e7c257884f0106225c881808b02c701144ed40bd81ee1fec89a80d90c6a0dfc1c08029086500ce242801917c22d6403c823b01ee03e402c85031726038c013836510623e7c257884f165a038400c8be10b7e00cc5f5853500b2140c07c8b93004e0d940458ee722d9006605e8163003205f205ec0bd0695058e013801902ca020c05e80f900f2392c070805928862f7c7f385eb040d006605e80f91726163403c823b00b2009c1b280530032022c437811e817b02f4071cb77006643ba05ec033017a21dc96d80f90116038c5c940bd81f201640138365023e02f401980592be502f603c802700b203e40b280bd085a369c5f340bd8066009c07c8beb00f201fc9ef8e4b01c20594041867517be1f7438285511ccd01e607c8059004e0d9403c81630bda24b405e811e82c753d417d800d011601e41118351006621140b142fb80f200cc1ab82fb1822179c49642fb8eaa0bea1abd4b305f701e417d85e7125a03e41ab83b3004e022c01980e100b24aa442780830c4e2f9c3a593d2876700cc03c85e700b224b402783b329e90d5e03c886f0bce3a041ab42fb80f200cc6088bf30bda24b4a89407980f20164800802706ca05940418f4107f20b1c01980e1017a01fc7e38bdf2722188c53285d112c2264c38286af17c102f603c82fb235a225c05e42fb85f600cca898bea87f303e45c943f788da155c779407980662fac03c9223268101e601980f916ee2fac03c9679215d0d5e07c805906ad042e2df810a8067089c04580f900662e4a1abc02709fd0d2e07c8078833b3a0c11d41639aca067207cc16301f2014428542679092022a07ac55709d6258407a8a210299074e427808282c703e4a7a410b8b862d6a07cc10b01f20d5cab18e5d1a0e07ac43880bc821703e435582272cf202f207cc163010603e4006810b02b20d2c006808b044e020c0708059235a3aa444b8fc700fe4e445328a691d9a099c5f5410b8216058c04180f9001a022c11389c90aa2362402c802706ca08ec166896114ca074c1ab8e5d1d52225c051807e83a7058c04183f701f1058e0858059004e0d944278abb00fe558c6c9832d069608ec9ef82cd17d21f8ca858e9e81f303e40b183f9181a2dec05e822703a5058eab18c0d07f602f207cc6010216016401380f906ae558c6878ea916ba16d47a08fdb213503e63008163017a148c07c86aa840f2f74a6a8be6833b059404180590bd603840b2808300fe19d4a218bdf2722299453489d11d9a19f481d410b8216211c05e410b833a558cb3c8207021603e44298523804e4f7c03f836504760b34aa580e1010619d479a8f2716ed081e1fc819c8217213442388530216022a0cec847033a359442682068a172c5ca67427b9a0a09264298082840f022c02c815f00fe0b5c07088530106189c5488be116b22f742e18a1b078e12b20cec35729e9053e31486250c2d05363c48cc90f0d042e03f802701c2020c3138675111903e690e94f481c301645f240df9092020a03ccb7717260064045822721dd01660c0800d17be17c4668805901be03e40c0802706ca0f8403f85f100f224b472593df047656dc5f08d4b04924e546b9885b01c255ea03cc05900f203e62f88d0e81bf17c402c8d0f00f201642f883e100fe06040138365125a08ec9ef8e4b2b6e037c041910f14ca298c74d8249194a2d4a06fc5f1125a08ec0c0885b07c201fca5086c708ba014442989c91d3e07d413d820680b30164013836507c201fc56281810b6e17c46b0405980b253aa03cc181029e335202cc5f103021bcc0a78cde80a7014c02c81050bce3a0403c808b00662ddc5c994fb273501e62f38e7880b3014c5fa8b7d263e39f45f0405380a6022c10b941280a7080458e8059066a1d7402940598bce39e43ab8b6880a7179c0138365059a2f74a539607172a391c0228b0e804f014c06f814d1096022c00680f9004e301c5be965d1639009e0ce814d01f2014c085884b0116057c013800d01be016411d82c510aa01e45c28b7b150259745bc8b5115923dd44278153078e0cbe53289571ca501e6013805904760cbc425808b001a0b140298855040201e40b28f412542271c4b88e3080f3053407c965d00f21d745ad4079829a03e4b2e805904760804013832f033a014c085884b0116057c06f82c510aa170c07b80790eba0c6c2ca8bfd1d3625b45328aef109e054ca468e52833b053407c884b0116003406f810b18162e04b2e900e81f3014c08580df033a540407c93da833b042c425808b10aa014c428807f02be4eb45318d73033a037c01382d700b22e1c9618751225e311207cc84b011603e41adc627032903e6085884b01162154029885100fe057c9d68a631ae606745348ecd01f23a847b6912f17f9053606f80270066363404540df8216016401382d700a6037c0b28083029a140c5f28bdf0bd64b120a6c0df0cd223f206fc10b004e0b5c029814d1096022c0198e7d10a201fc42b80de829b042c02c823b004e0b140298855029a022c424808304e62f842818be917ca) (q (ReplayFast.packedGroup 6 0x110a03ccea709221fe400e40598d3a0d3415d83d5193651ac24883e280af003455a8bd7189e04d40988442806700347774027972638645ac4019874600562c08b2e801b00cc3ae800d00660164654400d8066003402c951e801b009c00c8015001a102403c8057003200541aa8d65001901e600a8019001a102402c85570a09015e02c8de0804f009c00c8015001a0d546b28059001a005400c8b7d08123782013c019002a003478983550066009c1b2858d0b8e11b4052807f00f20edc1de823b064a03b42cf83c714ca015c045815f00b2006400a800d1e2601fc0198ebb18761d3c03f80590032005400680330eaa49f49d689f1170d029600a86ad003101e601985c70b1a016400c8015001a3c4c03c8c3b210a3aec041815f04cd01e646f803280b30064672801480af00646ac8014801b006400a80e1003200546728015003220c400686ad095d003600a8019017a00340198c1116ba302c00a816501063c643d28c0d29f64132006c03303020034a4193e90031014ea768874802b014c00c88b71072006400a816500a639f4427802706ca17c408f4053802a214c00a816500a60164052805680b305942c7801880af005442780531092022c03f802706ca2e740af8a2714c64eb2029c0151092022c427807f00661214013836500a64eb48048a2714c5014e00a884f00fe0064424808b0d7e0594013815f1aca57cc1a78ae0802b015c00a8053288200ca02bc059002a014c01984850032015c045822722ea376a02bcb970066006402b955b2905015e0138365008a27fc35f8033090a006403f80a91cfa0172029c83101c612bc422883101c612bc03c883101c612bc01984850476014c02b8083002a022c31386bf02be006441880e3095e00cc242802706ca155c5a689db078e0114500919b298a15fc73e8b7081c7015c00a80830066009c1b280e304760ef407c808b13622e6457288de81f3009c1b280e304760ef402b80150d7e00cc11387551f69038e00c8d010032015c43b80150d7e009c1b2808b01c622dcaa340e3802a020c01987550066009c1b28ba3184201141864057803245bc01380150d7e015c03f823b010619d42f38033090a00641b296071c8e03b46e880e3011626c475e40e3804e0d941de8019044e211c50689c9065a546c4424057820a006200ac059002a015c60580a58bce00cc00c8dd12921015e6b48018802b01640418019014a015c00a812480af00cc242900f0eaa015c5c040a58032009c1b288ad117222dc450808b173a306c61d807f008a298c9ee401581060f8403f8059014a009c1b28181008a276c01986c3292a00cc1f0807f004e0d940c0804513b6020c02c80a50d8616d44b882c7090a006400a883d04760cb41ac83bd19462b32052c02706ca0604022897107c201fc00c8c07002a17c45af823b107a0ef4198912c80b300cc006808b00b20064113848513a9016600c800d011622b40c080270afa0d92019c019004e0d94019805917e600340458181014a038c8ba811e81c70064019805917e6038600680bd9ab2022a052c01900b200cc5f9800d0116089c5ff955b2a3901e687d801880b3006402c88a107c221dc0198d5121f61ab4871823b014a40040138365001a057c6038b5d172e058c739405980660064013836500fe016489c8079047602f414e8ce5023d02f60138365077a006489c835922ea20fc754808b0b6a0034603848b149a357203cc01900fe009c1b2834f075e34047548165053a022c041800d180e30449ee8a6323f601145cb4059806601e402c80e1004e0d9405e811e81c3006402c83af054d016600c8e7d1a02016205ec1d5003101e6019823b00f202f402c8a8301c2211c6c440e182ca3f1c7a0807f004e06741b240bd80f205947a0807f004e0d9411384f301163f1c0068f651d0501e600c802706ca17b403c91dd1dbe13cc08f4079803217b4013836500b209cc4ca82c280b3022c0068f36806700640198059017a038403c8153003259742f980e30032290c66a807f021603e20a9c01906b2364a085c019004e44a41b240f98032009ca2c836481c7009c1b2885b10de060408f40e1817a17cc00c965d01c200645218de081c300641399502817b17cc717801880b300cc00c8bf50bce01648168053047501660198bf5003201fc02c807986aa359202cc03317ea35940138365172a006402c88ad01160114531897100662fd41968c83090d01660138365172a01640198bf50032358c1ac805c80b300cc5fa8019004e0d940c08015230a22e411d8e4b172a358c5ad83bd008a0d644b88d3b16f100ce00c802706ca00cc02c8bf907c2060400a88b91e2617c403f823b107a2d6c7258b95077a0cb402291c280b317cc00c883f06b20d5441c8019004e0d9445c88a1023d00ce00c8033069e364c00c80331a02006401983af1bb6022c00c8033069e009c1b28e7d17fe2d1caad91fb00fe2e543ee804514c6394a019c23b00b2013c019807910b614b40ac40798be60064b2e823b004e0d94166808b2cf201e44278083294e155c31383ff14ae0f1c4b08705167101e6013836500fe4bac07b851115d100ce11d8059004e0d941668b7902162d6c07b83350066020c88189e312f238da019c02700660d9202cc02706ca1d7c00c8e7d06b2364c0858b5b17fe2a5407b80590106) (ReplayFast.packedGroup 6 0x298c44283b70d4e01bc70f41438e2e142c389822306aa212c26f80df075e0d2c41e84af0f3e1e74383835906ae1e54006814309260df41d18cc1040e0b1c33083bf0782213c9008961137a28848248a7f0f1e0dbc30d484f8aae213c11d4661910a399c531855d13060dd45988372892712bc00688b1069621d478282b90926025c9d14493916221d478282b91ede22c443a8f050572197c330884b09be037c1d7870710a6124c11d855710ae0c3442cc2e71cd1215e89b9272892717942d685ab1076007474c89eb09262c6a429c2b911624bb20a1c7170a161c4c111835501be22c441e8795028621d478282b9276a427435941438e2e142c111835501be20f40a18cc1109f1c64424c74f04e5210642584de907f0034257483d8e2e2114285483b8ea20d92412c9c5104a12d4309483988de10fc6c04825938a271c81b82d30b352066067802e902317942c246cb95e20d1c45284050d951e5e3cb8c20901f56ac8128b868f2f307c3cc8c248e270d2c17d8797033918ae1a5879905f516e619b8f7c83c70adc0f1881f0b7207a414145b9853e097219bc3370c560b021f0c3071725058e4e292bf12da0b44221816281631c543898d11138a396c73582bd206e02c43b44307840e403440785b9060e206410383e120a220d21f0cb9d040e0f842e680d1172d203e7be82068b730c1c40c8b9d040e074c5208d73109a21444228e4b174e057c7af8af90f2a3df44268ba103a637945538b96860f20644128ba3040e0c1c2dc8ac7106a204419688251746203c45283d5040e51ac9fe801d064a2dc40c78d9e8b730c1c40c88251746203c45283d5040e189441a832d064a4c3ca49430783a620644128ba3109a2e844078b9d1482291c5248d73142a3b344228ba702be3d7c6828af90f2a0df4183870d106e189433785b8906f0f54a358af1003a1f5408481fd2b9e16ca2dcc8a507aa1b3c369852b03464cc49e08415003a0ae40fe85b90e610c1e5ce8207150a2e64183817a90630d3415d8e9907c6105a40cc2070bf220645b882ad1ef9209640185f890331d6c1034817906a081a408c20702ba0cb482883d5101e3cc4192480f87aa22944268ba1040e2a140e9809b0fee201c2488d530cde14645cc8845158e2e745d3817b106a209415d880b8eb617c20bdc557148205ec3d0923a900f1fdc57847fd85ae0cfc334804516d91fee2a8913d15651f6e2da85ab0d3603e23e8c2c71e911bbe2f4803d214a007235ec6710ddd030e1a380c2836317a40d84163905a058a280c67b0a01180630086bc8d73180442c46b38c021ae2335c6010cd519963008664803f180400f40218c020082331c6010cc5135630084d4899f180426741438c021aca041c1430105131e26380828c9f193c04146538ca6020a09fc13f0105194632880828983130404146a98d52020a34cc69901051a5634a80828d271a4c041464d8c9a020a325c64b0105192632480828c8f191c04144cb8996020a352c6a5010512f625e8082899b133404144c5898a020a377c6230ddd0016015800482b318ec0ac41b1914606c22a4d1ab0a911f1ea1289e48f830e1459445d386a6174a050c2c701411e9603991408c0701cc8a3454d8c0615323c8d30b03390a0614090f68f174ef414e47779b7a0d5a11bc5ef046d13862708f60857b154415e400180022a3a3b7c40521f900be0178a4a8ed300bc50b4765807a4b623b1c02d15810ab645282ac880b228c2024209812e08223b0c8a712011d7e1a394048e8f0194b3540fd8bd203f23a2c8b312251cee1a992648007000c1ab47198cbe10f2379c7c12b8d1b7ea0082fa8d8f33b493a46bbab3a0d62356cc7906b11aaeae583548cfb56a426f4669a896137a314d45f05391896a2682068c3f2b7c0ce45ff9f660d922fecc6f044517e663882068be7064492445f1a1ba0d922f6cd5b06ad17ae30f808282bb05745c945e78eaa09ca2e8c2fb0eae0d922e3cc570ea60a7205fcaff017e298a006c00d21a10f9e00683e688970034225456d801a15b21efc00d07bd170e0068a708b7f003457a45b7801a24422cfc00d15d9163e006935e87d700341f542e7801a0b9a2bfc00d158504ee006813a8afb00347fa401b801a006a110c00d044115be00692ce8a6b0034882452d801a3462291c00d24b1144600695d08a170034ab34505801a428227fc00d28f913ce00693e289b30034633448b801a4af2243c00d20c510ce00692c0885b00347a14409801a4c8a1ffc00d241d0fee00692ae87f3003463643e1801a29ea1d9c00d15d50ebe0068d8486bb00341ae4365801a2e221acc00d18790d5e0068ab486ab00345f64351801a230a1a7c00d0bf10d2e0068c4e861b00345df42fb801a3152161c00d11790a9e00688be853b003462d4273801a3002133c00d0bf908ee0068c22844f00342ff4223801a304a103c00d174907560068b6a833b00346234185801a31a201cc9e907a200e20c0c675049105f642a84de82cb00347e841638c2618640c28e9282bf2e9c3138b9c82b31eb491d966113fe136436741539f9e155c05c9115133226f430a41259ae6213c04193951a0a2f3c56d8b9c8217155c71041058e9a2d9207cc00d2669038e006921f17d903860068bbf184625345eb40bdaaea02a600695711801029629f84a281170034557407f8596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb425784df003a4cdc0cb89770bd6266c890440b8e2611740a188bb02f21e5420587f9095e1a8428d8761293e0072350c8bb05720acc8f380770d4206bc37e47f98ff209ca437c8bb057646bc02893a3054608ba3fcc87708ba22ec44382bb235e568c9d182a51ecd102e0a1871302f20c343fc845d092e0a749148207242a137c0228a630696074c32384af0b0a1bb4337840b0a7a455c77b85ea8ff322ec139830d0f2a21bc257889f0d421fe43ae888e913f117424b829d2452081c90a84df008a276c13981d5113e16ac11d85572345227e69087f720a921be22e8497053a48a4103921509be01145318971117609cc186879515fe19bc342823b10de03b42d88d210eba1494447d1af06c921be103830d205e210619881d48e2705e418681430f2a142c2be8713108a195c0c6884b095e037c26f82e7077a0d5467d83a303aa150c1038331113e08ec2f18ccd0b0636e4205421b8f4a004a0bcc1430f2a17bc0bc850b0cae160c22b8cfb06a905e60a183370c56594c14e4143843612bc0a1862b1081050e10d84af10de0d2c0a18179111d22ae97981d4911f0674386879506b2074c111862301f2074c2a88b3690af3dbc82146b194ba081a1fbc5c307ed151e452849103760d9c358888f26620acc365854700e649e442b43f784e608ec1fc83f6837751ac403801d24ae042410881bb0b6521be10d84af06aa050c0ce88a50f2a37941398887107b379415d8ef50e5d0d7609881331b6d0c2e180830503d60d72147d0012979086e0bc828f061606541aa84df028606740bc828f04360c2c1a5870d001a088c1ac883d053a18ac31b845f040e1024a98838314b215542a98ec51d62288c340867f0ccb0efc332483d913a088a332c8c50afe26ec579430b869620f4111421b8436137c1a5828f044605e41ac830b092715440ca430b90de0a4a135c30d11420d9210dc36506961c34006828f044605e41ac835704d60c2c18683bd0402037c14e8637246e3ac46448e9f070e29ac10d8ad90cca243a135c70d06ae154433a862312c220bc733849313da0f041df826b04ca40dc3098135096a12cc0fd89030afd22761d7908301bd0c2e1b28877028606743ca811f06aa0d1c397875d04e6116422792292d322c42147c143033a0d2c3ca835506160a7431587a30f420a3c44e84de90bb217463f48a1866a075244ec29d06b23794397827308ba221c1ab845f2b46081c0a580450e3a298c8b591cd11fd0a3e185829d0c560d540a1834b051e06522ecc20128fd091e1448246851f0a740ce83590f2a225c3138f5514c635cc431837d0f3206741ab845f040e3e4451789e10bb20a3c0ea45d9842e1dca147ca691d9a189c33a83570bb20a3c369830d034616061e493c08617212c06f830b09be050c0ce817906b20d2c0ea843b0cea1f8c386885b033a0d5c7aa829314c629a42ab8983143e3b3411d8d3703fe09cc82d85b7048209b4132878f0c220dda185c4df02860d2c0ea83590ca219d4782825f033a1604310885b10ee0d5c7a98a691d9a047c003827307660c2c82d8d370481225e1b288718eba21c2446c19509bd221e3ae836490e33794139486f8cea0652429c84b05391ece26f87b305cd213e42882e682f305e41aa4841908a0a723d9c2c70e3e081a167c2c7059d19b6163884085a31d7413942cf90a2137a120c06314521eca0bcc17905ce06540bc830d05ce212c0a1819d04820d2c14e83590c4e1e843d182c5040e0b4416782cd105a0d5c3ca8851095e19d4b2a814b088625cc3098a3910c509060a18179061a0b14173882d033a0d641ab8795044603e4425829d0c6e21440ca84af0cea090425646638cea12b2240c5411e3510ee2da80f922360eca0bcc34b10a60a743d1830903aa20b40a1819d06b20d5c3ca843b0c42120410382c705920b2c26f8851032a12bc33186751bca21bc1d984430c2627144ff8a631ea21e9c0bc887e890310ec429829d0c56050c0ce8795068e12047dd9654890319b4181c481060510ee429829d0c5607544168143033a0d641a5835710e2081c427837d07220e7c91483a109be41d416a82d304e60ecc44382230c6e218c52b89d10ae615c406b843b15ad221e22e8b351e3d21c61a5829d0f4607544168143033a0d641ab8795058e0b2416584df10a2065425786270cea21bc221861313da27144de89d113fe298c52d8e1d10f6088c2e08de507663d42437c29d105a3e3c1c58a510a6a265c97c485da0ea114c8d484c1222213cc21b85a7006d213e0a1819d068e0bfc0f291bb10a60a741a583570f2a217426f82d505a6213c0a5967b15b2106c463484f868e0bfc0f28d9523765954427485da3760d1c6d98d7f26c24bd45884853828606743ca884b09be0b1c10383a310a621d4458801a90a717840f581e51aee0d1c2c08d67109f46a49b0832682871c5c2858143108120f61ac8675210520961b8887c8e0f22c4a0441438e2e20f4285814306b212bc33a80de8d53089c2d5436f8d521a9400e41438f2a0d2c3ce879f0e2e142c389883d02860dbc257870706b20d5c006849301bd199612282031205198619d81d48927154431189611cce27b41df83c1148a184a1b7c35f0e2e158c1a584af0e0e0d5c41682e7058e081c006835511620e8c8dd83470bc221d41d780df0c4205c4332882500ea) (ReplayFast.packedGroup 6 0x142a0bcc8bb2a761bfa0b1c8bb1bd220741598800815708ec1be81430f2a018426f9215072e142c010836503aa007c06c833b0c4213d46f389d711c657e439b406184760df404081430f2a0b1ca1f89cd12c6018428580ab03a901862b1837d117633042a1865b0df20f9c0ea806106c904f689b8414801322ec2a29075104e002467d412fa7a21802040c1150f2a050c45d8081025e007415988270a8a1ba41399277110d020629e8080825f22ec35193d1235e12dc1f540c59176031489b853d0dfe0ff47b740c59176031400e853d28b601dc15c8f6e818b22ec0d693c10dfe0d94033c54505a1007e00f8194804322ec199401f8f2a1c1c08a850b0286007c42888bb00420aec025ce992745008690a85430e0e0314103829d117607541b2833b0042019c063803d0dfe1be40d185b50bd2178c1398223009603642a8862d1d15031e15982a31045019e90a8543079222ec905832b080641e42d286fe8043485445d8163242a150c42888bb00421bfc0d684070279008690a83c9117600842008af68043150c41193b51001007e0a181150f2a1c1c28580c5040e0f2445d81d5025e105420881af035a0cb41a683650042007c1bd825104a6019c03b804b20ea09ca010c3c9117610540d681af027a207c04d8b13053e0cac1bd8021018d04f645d8f6f003904be0a181150f2a1c1c285812f05660f240bc801d027a0dec0e2873082f322ec29e808128b504be062820703aa0aec1b2833b05660ae41e488bb00ee150c83a8273009604bc033837b003e06647a2406780ee41d40ea81c5038e3c7c39a832b0446148c21c80ed01b21544033412f83de096439a837b0422114c23140c5879222ec1a383911afe232c2098411060207b40f281ad056609641bd81950042031208ac115025e06520b1c2b31bd104c629e86950dfd04be08a885302f2088c2a8811506be0c340a1834b06ae1e54059862b0f4618b409784af02620d941aa88bb04822b644958265035e08040b18a111b821d7423282730a8a209cabe82b92a7109961a58179022a088c31587a3025e04c4120835715b224ac1aa81430f2a0992135c3c311a909961a5830d06be154431684af06ca22ec1ab83730402058c90a8a11279237043ae827304d612dc40095e30b6a17a40ea823b0d0a1652120c12f06aa18ac0a1813106ca05e4111862d0166154408a830d0f2a052c120807704ca0dce2a188bb06ca209c40e82b327a2007429385252c960d76abe82d084cb150c45d83650446068c0d681d5009e0cd406b826508b212dc41380a50566149400e42419176088c2a88075057209040d181d5066a035ca69826583aa088c1398523260d090645d943b274504ce45d82bb035a37a4a7941318c5602cc097811502861e541aa88bb0576543c6f493a3242a4f2443781af237104be428811582f2088c186814306960d5c3ca84df05ce0d541ec81150a160a7409781d30c5a154438683df12be26645088963137a04cc120845f0262081a120c22303a6154445d836504021d243ae846504e6151425b957d26621fdc21c801d297a06b466b842c82671f943f3877906ba48aa097c34b022a0a743d087a305ce137c0bc8223061a0d5c25783bd025e18b41dd8a6506ea0e1c6448aff1b622b643f5868b11a904be09784df061a12bc1de834b05ce48da097c115053a142c1aa814307b222ec173817904460c343ca854f047604bc6978241096e4d24099424185ce0c3497e81338d26137c25783bd1176088c398826503aa09043248de90bd6101c20680eb02660c041034241877a01dcad18365048234ea132c8bb2c9601dc15c9481103e0a949d1412f828605e4111854f04761a4c4148115053a142c1aa83d905ce137c1a583570f2a052c326945b15b21514487834b048a0c3425783bd001a080c13285eb025e0da41bc85b3130a1194468426589564bf43c787351442072c483424192e20114819820682a310d423f413389be04bc6b6898512ce04c666181d4822b0b9c26f817904460c341a58115033a15f406f81330aa204c2099c3bd07d904c64b08a65105e26243cf879d06ae04c41bc837302a204cc35b88450dae12ba098c13107d9045608a81d4826325845328240822b137c18683550286211425783bd0f2a0f6442d80df0e2e200c173817904460d2c1ab81150262097c13682651ce20dccb458985040e259c03441158f2a050c1aa83d90816137c1868845095e0ef40bc82231176037c2a882e709ae13a42738cfb198239c40f18365066a322453289d11d3615dc2b881150631102e422883e84831dec64441318aa209043178131077626144f683790f0218621ecc4df061a18ac14e8845095e05e406f82fb05ce0d2c1ef8a63212d0eee2a890ad12c21c543bf877d0b36261a1bac98514ca0dd41b9813302621dec12186b7110a1a2446a417986aa1c4c0a1879502f218ac14e865707b233ea0bcc7950e2605e4397433188da1d74792836513b6117c9098206832f1c34236958282f31c4c0bc8273061a050c1ab879508ba125c14e840b0b6a178c11d81d501ee065c1be92152452137c1738207008a0cc44b889db266e32948ed842f095e0eec0e9855714762a7c28a419784e607542f1823b0af60c340cb84ff8576221a0cbc0f70b6a22ec7b7881f104e3bdc37186f7082a106427f83cb054a)) (q (ReplayFast.packedGroup 6 0x81a132ce29141235cc4e3893510c250947c8855900c60b944d184470e55094e342862d1ed909461c98395247d04ae51f8d090cea189c0954241874e34b211fd0510619086e3ab875306c9083e323902682e7001c2448172834317bc8ef41738ba2001e22d920d01a205ccb298007011629dc0658de518e61ccc3ca82ed0396147c0d0820f06960bec103823b0b861c343eb8845095e4eb45328a6312ce0f1c50f878709563f941798465105a1662107c1a102e6001c53b845b0e66072c63980cb01a2594c2fc808b106a290451f889b1a120bcc1638845067a4eb4297937e8343116c639820f01a205cc003845b18e6160c103884b0cd2068406f41c58ea62cf20b9c0d118ea071453b9157019605cc813833d0876116c6f295571f6213b464b93ad0b8e29945318dbb1ae6217c10d820f06b20d6c245421b906a15b41ad8358838b07148ef41e39ae61ff442f8ba6838b188463a817301a216d42f7833d03c60714108c20f1069071619e8a41147e07146b98d090f2e4eb494a867b0a5e5062107c1790bf1078e1a582fb053a170c7b641c5867a290451f8d731a12217c94a93ac82e7074c06881e302e6155c90b417383c6071406883e110a255e40b9896d0ea62904b2b883483c70f840e9885101a208ec2ab834b0e1a05cc89e848a838b03441f085c703a607142ab81e306961c344288669164e122a0f1c3e1067e2d9c5b488510e1a1e643348b272379071611d833f16bd068616385b50bde05e41ab834b00b20bec0ea823b06b2170c3eb85571a1a1c3407a4179867e1ef20b9c2c70e41016602c801a82c718848d0864a82870cdc2f190e10f3644442d590e908fa14f437d413f8d261a6c01e869f0d3a0cdc2f190e10b0644446909343041e1ae495d81e507b504f619b82d0826f08ec29686c2818b1a6c062411590760672062c8af10ea178c4b7858302de02ac69082370a8a09e2055c96f02de178c45785af043608e2040c1e3110d018653989f480b3005c1aa402583861cd200fc8a31129005e0a180170446007c8f382b9022a195c28586590f2a04f413e8ab6803f005c1118081028604543ca8059003e0f4489b83f507fa14f40c692ad0a16148458280c4803f050c02c88bb0f2a007c67d81c510e9007e0a188bb002e088c04085310a16007c2f185ab0df2444429e847c803f00943ca814300b206b400b82231176007c26f81150476018400e80ab056612bc2088163068e081a030c23b004a050c2858059035a005c11180811176007c26f81150136201c2578163040e0d1c94e860f2376070c0f28ca1065100963ca814300b222ec20388270696050c28580590e1a22ec00b8223010214c429e86f7004a444423e85aa80b3005c1118081028622ec08a834b0f2a1bfc37e853d0bc6018445d86ff0a7a44dc2a184150566031200bc081028622ec08a87950ac6005c09b8875053a016437f86fd052a150c29e85b5040e44dc20a841305720acc1968077003a075400f856f09be042452e813f0341016600b8795028622ec09b88750a16020408a801f09be01641ea83d107fa4e8a02cc56311760164103860f04a101661a5870d03aa06bc0d188bb10ea0a740228383124608441b2856b04e6016411d854f047d04de00b8143022a1e5409b8e71057204f645d88271ede1bd409e4137802e050c08a8795026e09cc0bc817283df1924326807682f314f437a91372782221a0b9c8bb09fe209a09bc29d0a16005c2b18081028622ec08a834b0f2a1514a8784b7104e075402782b300b208ec21681730de204dc89b88010826074c4288405065a1ac426f413783aa1f543ca950f0a8a1c3414e87a10f4618841ab84fd100e1494257957d03de10e40a5864d1cd62b6438e8685139a24ac684821f132e22144448153206e23fc09b4173894e14947ff40599176151441382b32a1e013c25b80590bd223b200bc081028622ec08a879502f2005c844850b02e615142f48827080e1c020b9c17307d608461a6950f0042019e0288f5700ed005e10881790102050c45d81150f2a01640338017069a0aec0fed50f00a253249d1406787a20fcc9d14017822a05e40a188bb0f2a019c40e881f0a7a0acc20080170039019e3ca8143022a05e410883650102016445d93d103fa0acc033882683fb020408a81430f2a007400f824080b322ec1ea807928d6016439881c303f9094645d8207068e0a5459f86a7018e070a120c4df03aa0d2c386836506fa22ec403853d28b61bfc2f98403080e0c949568d130a4217ac2a8823f040e0e8c35c423f81b20cec3e842118102050c45d87950a1633041e681c58a8654ea0bcc08102861e540e2853d02f21e540a181c502e607be29e88bb1ede207415d82b90a4a0d9403b84f506b907161a580618e1a009611d80250a9e0182012c143044607141d1839f0a160b0401283ea838b088c0f784df0f2a050c08a823b015612bc10381c50cae058a0e2c207044607bc26f879502860454040823b015612bc0e28cfb02c507160e2927883df050c90a8655003d071689b88bb047e330485588010a860f3406384030645058e08a81430696142c14e8337008a09cc508846d0eba37041b281f5069a0aec0288232815744dc45d836310620faa030c115028602ac428840509be018410340ab822a050c3ca80ab040e0e8c14a922902c6) (ReplayFast.packedGroup 6 0x10345328dbb106a0cb411f91fb1f6d10369c08685183e10345e54435972e153c5cc44338aa23e6a206c7d9081910c60c296532ad90bb61768cfa88431e54a2940198032004a206d09713e5102ead18364880f41940ea43f3aa7a1e221edc0d903a90eee101824b12110c568358315138d071e0e38c6e856319cc1dd41c78b76485a009c8450025008e31186750aa2290451f8a49052e34444e28d091d9a008c2b88613145626b420f8b2080932ec42e68bb68027211c0098354804718d402440138562004c07c8bf107b6037c01182b100262f7c2a883f30cea188c0e3883502ba2fa42068a6505261d6c4e892391abe2dda1f9c2b117c9071e51f8d09038d0f6e158801301f2037c01980230562004c4258bf127be1c5c4018bdf07e6298c53489c51d9a2fa42a88be50cea188c1ed85511a9a188c74b4401823e478a1ffc75b16e50f9e2378931119a090c3f389b91c550f6e30986cf083e12cc24684e0875b3d4c61c43ab80062a121b6c5ed15390ac6158835485c7282468889c705c61caa158c8470066362c42588af0f860db43ad875916ee2f74a6982b70562151425b8e71100221d429394171e010ea660e948b15550e763ea84b729190db63e18d390f9e5a021b1d32d10fa29946dd8351906a1d4c36f41f38a7e11640f9431d885a20d212ec4e50c89089634985aa83e7131427d41c19b4a043a02ec6990039004e0098354802b1d4c00395a680272114009801502ba008c5c98bf110962f1402e875917ba2d245638503106a211c1f341b5958e347c126418d876620d2062c2c9036902ae3a99386812f0d5c02c834b0fae0532013c5830cbe435a011cd8b06a9006eb238a64802b211404b8657002a22bc013896f0bc61e6c00d802321d21f0c06286fc804702a40098657004e178c2c18015012e1e6c4b788af044a43a402880230862397c3818765015601c40c681f310360c74106822e804f005442588470026006c29680df06aa05740138ba9184e2f6c62988350aae1c34acb4027906a28fc68494e9271d006e45786570bde097200ac01512de195c2f18583012e1e6c87481852ca6444420385490df61a6c23e934310ce006c786880e802b00542f791df0309005621980df002a004c2968027147e34240e0939110f203c20e0caab17c103c63a981c0812f211432b80970bde03c4457825d8a8a324438181690b0903c61aa80970cae0d8c078416f80e21082078c847012e17bc06f91df01e228fc6848401256d03c62e49568812f4b9442580f1012e0d52078c8af0cae004c4b785e301e21f0c43a816f1922382429e80e881e3178c32b8583115e08942188ccc812f14b49ef8013047e20d451f8d0919164c8412e80de802b39946024013908a0054009865f075a0e741aa83db012e102c38c808b01be2a445f38bf116b22f945e28be10a0620d48fa83c1077e155c5208a3f0e1636b44e2821f11b249ac71280f100022434212895f06da186a141d37f271d025e00a83ab075208dc00a80130cbe0eb41ce835507b6025c45780df0f4a16d42f18835147e342410f828317ce2f745f88b59178a2f841df85571b5a44847c1870b08d20002141cbf104bb443c5f041c198b2443c610419981162eb45f288351cee1a5a04bc0150026197c1d68b4e802b211c422840b012e070400a825d0ca23c1421d85e50b0e1134182843503c2041c66c85ad019211e40cc86b284bb025c205881108750936555887b0cea306a0e0c6570bde161204bc35508c6102c00a80e708761c6403b8351038219442058463002a039c21d871900ee0d541268a35109621a48bf81e7056e0a0c9d1881f1f561794048825d08ee026c04b91ed0d6616c2126c40b002a06120e0c40b08c60054073843b0e3201dc1aa83510381071e2068be48383039c231840b0876070438c80770bca173c0f0801507fe061467682b70506071c126822f093a12544108cb70b55118e21d8cf70816594c0c24351a8ee45fa00ac0151bda0d4221dc43b01160d541ed8835298e28fa229c503271d111e21786ce8877102cb298657081617bc81e8ccf29d510d618281e1060a079c2c7442f8ce219d4613440d8cea4e3a205c3551cf655d2203c4ef0a990f9e1f38a3e88072d3c38f880e88032fa45f08a9317d50ff66a6910f18350fce9ef8d4d203e0fa21f7c4652af90eb6009839d0f9a11741d6858887d7114403b43e79a124e3a1edc0e306aa56ec1ecc71f1b15066e105819a879b130404843bb8cee236204cc099190107ee1ab88d703f626a43a4875d08e50e9e416836d0c290e7e3ba805906ae1e1c58f8788871f088c2a8877500b20d5c4ae89611cce288c4f683c10f12053431785a286f30c3442c84de810322bc3ba837904e60e3c73890890f961d3c0ce884b01010e3e13980a90f8633ec010888686f30de43e1819d0e8a20ea1bcc74506ca00243a8819c86eb353406f4373967a29e460f436383fe06121aed13b01210d6e3168a9a866722c41fa930d07de21d427892548657011479041a7939a34444e8821f13fe069a191c9d112c2422c2bb42e98c7218d41c7884313190b964aa848f1199055e4628a2911aa18dc755826d02ae1ec47a788f51ce90b0643d8e6d0d9d0a7e31b8eab14ae282c4e885710af220a4174872a84fb18b4098410b821608ea13cd23b14c508fe11f90511082))) (q (q (ReplayFast.packedGroup 6 0x211c2be809301ca02bc11d82230a9e001c423834b0fc602042e1884b06f103960498223108e15f40ce8013069a02bc11d854f000e211c1a582bb11621f8c3a7808104e6170c6f58cc100de10641db83c9226e399c26f8f6f058e33b455f82068127211c2be884b01ca0b9c04940e58026001c42584df108e15f41a6808101ca081c163809281cb004c15d88b1074602543e480528127001c0098847001a0204057823b01be1a142ab884b09be0aec4588e6707ee37ac1884007804e0fb405780270476001c111854f108e0d2c04980e5015e009c11d870d1096037c342837881cb009c00981850e12081c42380930696001c057823b0e1a037c342884b09be0b1c1c740af8026039415d884502de02bc3e18847219a067c18c8241802622c43e18856833f004c45888470f86067c8d7416f802622c41d183530c1e234c55f819119da21d417f81e71ce2324a057c845056a090400980e5015e22c415d826902de55d2134c2410026039405780df1162211c1388845057655d42f28319146a33b42c290b5076e32146a68a651b762bf2120c01301ca22c40578847001a09c442282bb048202a40b7c16f226e3e7492f424183aa081c42584df058e0ebc1a5823f061a09043768e9d01e502be42282b5015e037a034c2c501b2344444d806905e6164c1348727121e513c35b431980260aec4588deb198246bc9d1887527a20a94ac740af81ca02f44238013057622c46f58cc104e203e418c959f1b1209c40728013057622c42a88363069a212c20c806f03460edc05786750c463b446a640af986e2e74a188b6319660cfc05743639b1240343a68c3716ca20aca654319908e3624138820704460d640ea866d29950ba679d8ba084e303940098745108e55d4040419f80260aec458819f27464334152854319824f6467d4081802602041a5425d835a0f4c20b4241847e037c425801306ae081c2578017069615f418681d5075e137c1de888514ca298c4b38a1f1c4e0532094c0d9058a266441792f31a36374c47186350c7215d426981d7129600a40778128836f30dc5dc8d1717a1058e1e5841481cb004c07283a32122061209ac11d1e45039601382fb042e081c0728845095e061438b88471096037c02c834b0126137c1638135044615443868961105e0e3c1f98a2111c61a243458245048608f404b88d90a96413a09ac5e302c503964228027108e081c0038223004e0d2c257884b09be0b1c44e4007804e061417d80070bcd02ae33a887b14ca27442034027908a009a003c847000d009e013969280831e9c36786d304e2017c47a402781be1d4c5b481850026009c0728709170e0d046bb80cb068e02ac61d8041026a3042072c0df01561d4c0728c3a831b0cfc306413580323eec4339654804f009c0c281350876569a09ac027015630ec06f80e596d22e8c88e8a3f1a12211ca3a4027815603947db802701f220d451f8d09108e06dc06f402781ca3edc0558027158e20d46858027108e212c09a402781ca0614013865103fe203a013c84701ca013c7db8185015606dc5328dbb031a116c2f28026836f51d459140e5830a004c2068217030a1c5c055885b047e0c6456383ab108e090441a8a41147e344444d8a1f1a12097407286750cf61a0433f95991fc6307c5af8c0706e60f0c84b87d901b201a426988d5118a09a44a089bb05d2076c2bc8715036e269c3c7425d958e08fc41a8a41113634441d58bb716c618745ce8c1b2622302c0da80d900d2134c8cf919d04d20972120c84701560c64563823f030a001c41a8a3f1a12090218cc23f0156211c18c836301f220d451f8d0928ea037a072c23f106a29247668a3f19163424520889b01ca004a1b1c185169255b2072d3811616039447e431981561ab2176cb5d067e2e5a157c66f0b5505be009834d0bca5a7c6ec816f22a90aae444805a85332edc5b18e4f183503961d5823f10b639845dd8b6717420b14b1b8a2d1d4a039413482e914dd09063b58e12844328b45aa421196d2176c61d413581564e0409a959926fe0ef41ba413591062f3a055d693015616d40c2884b02c6084414c81352d2e1b7a09ac211015616d40c281630b6a10b409a85228423084405585b5030a058c42588471f6e0d8c8f188a9077a17545aa4211830a004c21d823f015616d40b18847116610b4291934b06c634b412083b7035e37fc20a82af0079058e00988b30cae594c2c1860308ba0bb209ac16300260d3445981350df2196c15590a5226d058e0098e99007904d6009834d0a7214fc89b82aa81575a4c0c288470cce212c2188135053202ac14c8013108e4cb406f884b069a3a64a9581630bfa15441088a3f1a12087c6d1831927ee19bc1db83250556108460f943304411086b4f810908d60072110c96d1481058e009834d265a22cc5588c11189a2e8c11085510e1a25744cc89c71446346c531969d16d2036465887d102c6108218cc685224233f4442429988760a6209ac185108e037c42584310bfa154409a8489087608fc725952b0ea64cb45de8c4d10120ef438689710632399c076866f1b5255b221dc013081b0e8c848413581be10c4423884b0bfa1544996840d177a30846268bd5059a0ef451940c1859a154409a80ef019e030214cc01311660e8c2f0834703da0a640d785f6881b061406f884b108e) (ReplayFast.packedGroup 6 0xb1c3e242b588de0312158c5e30449020645d80812436543a155c5ef20be4d1c3fa429f91761fd440e881f0a7a01a213ec2ab221d09c6ac9807684d3001c51f943f0f8909063428e4e833f20d45208045178906469db8bdc825b001c5f74129839e091a072c1cf0e360b7c50e89c681bf29247668a3f1a1229046b98f5f0c4e1e5416040a9876e3d9a009c1af002501a6159801c8053154418a4009830a001c014829d044600241ac8637040e01a40e9884d10a2154402c84df0706219452b89d101c901a6014800900d20d6411180f9033a1c14257823f0612081c0ea80df2996092405440f388e61d22054c007033a1c14257829d0c6e01641a58af9001a0a7c52c8e6327d6288c340867f0f121c9c14480a100b501a601480a90052088c00480f9000e0a741ac8637040e0674382806903a6154416788aa80d31214103819d0ea204b418681d5000e0a741628163095e067438283590c6e0d5c06c8129096215542a9838900d225c44ff8a6301e61e9c4b58317078615fc4828d150b2504b60ce820706b212bc38280df03aa001c14e83590c6e0364a65812d0961037e003829d0c6e081c41682c709be037c072d2f703a9037e18489cd00f60652014c0290e9a2e7c19f8b64812718dc16e82d91aaa48e2014d59f000e0024806874d1892400c61b893b21862f442de8a408013024c0ce884901260d54049819d107622ec014823f065a00242da950f20be0aec216805f04ba54cc13f87f51bb2348c3b691368053024c0ce8849012600a41aa8007012606743a883650012088c103829d2a1e1e5421681d501b2037c2a8856501ca04b61c1888c81cb0bc463d886481bf1d441b2870501bd017e15d905f11760d3412e822d041a2c4c01e90a48053024c0ce80090ea20d9410382c5061a0b1c26f85b506aa006645d83c92a1e417c15d834d1c021d1c12e876d16250026049819d1092024c0ce8223040e002438283db000e0b3c0e98551053a435455140098126088c103819d00520cb411f800900be153c2a8823b0bd21e6c112801908ee11e4083801d22b60f441aa405f847e0cb41118207000e1c144af8963053a1d441b283db21b61c9c17a835506fa0e0c45d82bb082200be1e484de8013001c111829d105a0b1c16482cb05b60b7416c80090f5e39444464009800e1d441b28705053a00243ca950f06a900260048a5710ca190401789d28013282c4e8872b001215ca014c007012606743828223040e0a7402f80290f5e0e240eb82ef12d2258c4b38ca712be295c395856910c900a602f8093033a1d441b284af0e0a088c103802901be15441aa80070d260a7445d950f20be501c3ca87d503aa18840f780d910be4fac3dd803514ae29641a589671446398c65e95510b26062c284824681bf001c111829d06aa036e45d950f0f2a0d6c71086930c42501a014c007053a058c25784850e0a0d5c11d85050a9e220453289c712be248c4ed8a11139a34c402a871d005223643f78a2b10fa0a343a481d50b2e183202fc007012606741118207053a017c1c481d7126a295c4b383db05ed017e0038093040e067411187510e0a0a741ab805f025a0d5202fc2c9105a017c64a864101b6037c072412d800e0b24165802f058a0c3416384df105a0d9424288bb2a1e0aec1e4834d0f2a569420b82e303aa135c0d1892301b200a409641638716190406d84b081bf0e2c32080df0ae503966ef89b281bf275c4e888e314ae0bdc39488648127024cacf40af87c20b1c4288bd081271d344fb900d0e9a001c6248b652b1603645208d11008a2a8c0ca8bd0810317a42a294070e061bac01e406f8c4209f2025c835147e087c6848d310b51006634985ac80270e540b140098c8200ba003c04b0032211c0408013003202bc3e18009000e009e3ad90f8803303940cf8007002601bc00c88b1004e1742037c0df00de067c0728093000e009c422884b03220cb4802909504d219d41208b751c722d42120c6751faa2c0c3b3861e833f211c42280df048212bc120809310960b9c26f819f06b10906422824084d32dcc3b38bb88483212c42380df0126001c3ad8b81171a2e145b98b7b16ea19d42a89018833f19d40b740938026012c45880e5074617841a38093033e01ba049c04b01ca004c1a385e1074622c4049819f8f8607b418188748323004c1d188b11f762c92072c04b000e02bc0728365032203941ac80df0446081c42584df058e211c1a5870d299607520c8cded05a105be1a5800d0e1a0e3a072c84b000e211475e816f01c9053e2ae855f1192238422182b1029d05be422884b000e419c9ab91e281cb001c84a40af80de024e003917e80df001c08a40538476155c1ac82232002318a025c0270ba2001e003804b00a621140cf40538026001c02587c3219a211c15d8241108a0c62025c04b108a0ad2025c0070096004c3a295750125012e0038877009601bc00988b107460d4c469860f157e212c0c88ced00a60cca037c0df012602bc025884b158e08fc3a681b680a7004c15d88b11bd63304029404b81be05bc003806f00260d340498877057622c405780e507463914a228ced009501be009834d072e0f24037416f8126001c3db8013069a0aec4588f6f219a44dc2088cc10a8255d2072d5a11b1221dc072874d2915039634285570e9a2e7c7f98bd08127)) (q (ReplayFast.packedGroup 6 0x3e4c6f98395278233741bd4275947e34241d6826b81be0652125c24b04c70b1c1c18045148220d42da83b3049f35ec88d80cb0c4212c2125cbcf17b61d645e3845b0f06500c7b580d11795004600f801106a9075e45185e30d3a2c348c4851701d1031652888648023007c0ce875106ca007c0628011033a0ab442441a591460f5441887f70c11039658980e4818b007c1aa801f053a081c257824b061a04fc26f82c5002200240ce874f04e617bc3a883650e0a0d5c45d905f2a1e1f54127834b032a0314531887b22d62aac33783b7047606940eb9508849f543c3ca829d032a020415586210215092e0088009003e06743a782730bde1d441b284af040e092c26f8355003317bc00c424b8a8a0a740228a6306aa22ec82f950f069a1f5443d887d0cde0edc3a386f883af09d41c995c90dc20c0a0d2cd710dfa1be40d781ad0a86007490a8077049e0c0a0a4c37b22ae4382072c2bb069a44dc11683290822097408691fe815f1a2c43f4011803e0d6414e800103a6189c0ce884d0afa2be452b8a5914a2288c4cb81d306b20a74313884d00b2081c1678e2112ce213402c81d30696051c2af8359053a0d5c42884df03aa332c05781d7039e053c3f3839e8003000400f83548003007c0088207001208ec2e184af06b2067414e83570ac61c143a7800100b20d2c00694c11cc62994531863b0c7a282c6b98a1f091624d465e86b700c603944d191e0800305f411d85c3095e0d6414e8357058e01144ed8a63239a21fc515887b0f8e1cf40ea808b14ae1684aa089670002073c66541299ebe0652008c01f09b2007c0ce80110011021e1b891d511a901ee7c585c110f621f433f826a802312bc1ac8207053a158c382874f0ea209cc1b285e500f601641a5800d0022321c1af808714ae29645288a0b14463424aa88cbd239a3d4c8b588db0d021cac0eb8128810f0d7c139858d053a0d5c49a94251f22204c031871d12b226ac0438a6514c6284c50f9551197a34f46e08507084a11ca043d1cd1ea645ac34082af11b20f0c186407b83aa1d441b2874f04e61c14103829d06ae1dd403d801106be092433a8f5f190e48ec52b87ed0fde1cfc4b88a6312ce21fc1db8087061a0b140c4831b11ae236407782e512a6073c48382ef04c6092a043c119286a14ec40a401183aa1d441b282bb0e9e09cc3828207053a0d5c26f8511058e01148de80cd14c6295c8e68f8912ce258466581cb039e04fc186834d045a083400886750aba28ac2bf40118b1a158c008836f0836021a09fc04512e20cac05fc73f1e45021ea1a925f226d021614e804514c621fc05f83b7286a0c3203dc7750ea20d943a78803053a0d5c392813f0492021452b8a5112ce34240a4807a810b19d414e862706ae04fc26f87ad0f5e1c144018f9110c60a441be84b31d3601ec5318a691d9a021427e808702320c3416282df12c10466b388e99292502161ab8803053a189c33a808507ae236476e86d5034604641e285810619021604281a507ae1b5203dc2910cea189c3d687af239a28ac1eb807b11b227f425544b3940229948e68a2b07ae2364255c17f0da904fe3d687af008a02bc5318291239a3e2447b8eb311b1001e003813e893b001c2a341e3800e078a24bc0070d711256003866a891f001c3fe448d800e55ba0afc00702bd122e00385be890f001c58a447f800e56d2235c0070a6911a6003962088c7001c98e444d800e5912221c0072b4910ee003878a8863001ca364421800e18a2206c0072529101e00392d087ef001c9c243ed800e121a1edc00726650eee00392d6876b001c93c43af800e43021d4c00715710e8e0038c508587001c16142a7800e0a9a1cbc00717810a76003829c871f001c5d34375800e2db21b9c00718290da60038c5686c7001c61f4333800e317a18cc00718050c5e0038c24862b001c1da42ff800e1f4a16ec0071715060e0038bd880f719d4684887f132e1eb43d7862700c60a444dd88d91f16060c16e807a85231ebc2fd40af87060b1c31e80d50961007e0c2874d17ce001c3a68c49052221340598d89015e074c00f8c1d0aae258452b82f722fe0ab4aba42f7800e31247af8c36803f001c148874d173e3124004885117a201144b88a4105ee1a742f18d470b5603b400f87f701d20ab48bf401f803e2bc41db8e2d17710bde61b911d16c90a463a68be7000e1d346248c4b173e2aa417b82ff0522522c6c48c43075203145314291852200248bf95750623543c90d82aa85ff001c17b829111761d346248c4b173e2aa400485e305fe522c6c48c4322fe55d4a878545102a0314531916b1ea60edc33794350a625424a52806504ea0c0e1bd83690b5903160598d73143e3e3c57c82a10f0e18c43f884b50c0e03144e342ff852200248bf80812ae90bde14888bb0e9a312c004864705c630748bf9575055614c45b28c430cde27bc6858f5285c7191c45d85e305621a4c37e86f90a6206bc29e8d2108fa397c2c542918e9a2f9c003874d186e3124625917f0576187c41a829101bf19d406f42918e9a30dc30f8835173e09240038c4b189228fc68491cd148235cc7c88a1f1552522c6218af9016621ec43e808d05421a04148951885bf0b1438287f1102625544ac81cf07750b762ae86270972185a16dc62700f50abe1a683c9055e11dcb4f42cb800e) (q (ReplayFast.packedGroup 6 0xa5c38b815b01122a9c011415b8b9a07fa05dc0d9224d002e001800b095e0d541118359053a056c42a80ba82b70d6414e8637040e004426f8409058e0e0c02282a914ae29642588a630396288c0698f89239a1b241a5800d0e1a3d548b590ad0cc9002e00180110e2e002c60b833318822af42268ba9068624ec86190c717b629046888d73206211fc431826d05c2021c6298a2f0052339a043c8030eea2ab427384930ae1002e0058be50006002c0ad80f917be04b441a80110e2e27645c98a411ae618dc431826d147e34245248ecd0f4e0a5c6888d33143e0d7c81882e102da2fa496e870d0fc63d54043416d948234444018775155a139c859857882b72f9407c8835148235cc5c98101025a18dc9cb410186e601145e440df906a28fc10f8d091a6229046b98c951136056cad68f7b0b51006e688862d1bce2a5a005c003001629946dd82608017002c00188fd0036215461c901f154a0d8c5ce83ad10fa062c07c88351482291c5248d73142a374c64a80a70542210c35b89370356037c5db82c502b625b4287890f0406370206fd67116c632cca05401b8b9a20d451f8d0901be215400d40df8b9a0aec1354089948235cc755863710c609b42e68a3f1a12292476687a7052e34446998a1f20620b84011870d0fc645ac043c96d00f6093c02d855307620a2471540238b9a34cc31b8aad1776139c73a815b0af2036447a400b8006008c0059001106a021c0448b97071e14045cc4089a00220d451f821f1a120b1c1318317081a0dcc8b4887b0e8646c2043cbc9030614045e54023973a0d8c1318bce8017000c00887170046002c5428b97071e2e445d090c30c6e17344ec8a41147e36ec25686db0f4235cc684867f1e9e23dc8b5400b810e098c1d183730b9a20d45208a3f1492226c6848dd3239a3e24b31916b0112222c46b83db0eb2251c48e88eb00160c62043cbc907ee060c33e8a8d17a6430c14b870d1482291c51f816d1a2235cc50a8d090cfe093c431916b134a23541708759051a4a5c4e340238576000c0118b97071e189486180df0491008e3ba808704c60dcc2e6883500460922005c217090a0134163858d042e0c241ba8a2d031a3a941bf81010016076a131c0451482098607c8834810f00445e483f70cfa430c3c18a410872344448b85788007000c1aa80030022081c043811f09be0d64257829d04c202ee00b80ba84c30d94123c7b510e108a606882d0810f021c1aa40bb801a321c0ca4087842e0d642578357053a1c5c401822906be021c11d88550696005c00694c10e1a29945318a131ae6287c7c8808d0542093c3c4871d12a2286469e8dc108da1dca043c22906be0d641ab829d0ac61634155830d10aa0b141a58017001a1c34643808714ca298c74d89611ae6287c7c8808d0542093c3c4878700c625442158d3d127e02ec18d4087990e1c3416291cd1f1645ac04383c31116093c52b8a5912ce258451185610f12091c130838905dd093e7c8808d04e901ee5208a3f1ae634247c8807a84530aec1ac829d09be01144ff8a63045208eca608e5306961f543da88211bca14ac1fc8edd049108a626f829d008a298c7c491cd07061ecc2b1858d03020d2c00b800d0e1a3d548b591bd06560edc1df8a57061a0754462896712c250d4211841b127d06063da886d0302021200dc3a31eaa0652001c00320ce000c08f801b212a478c42a8ac7106a28fc684875b170a53045be41ff861207fa00dc0030a26000c8338003023e006c0a0c75b05b9006e00880d10d76004406881410022478c06882290e2e200c5208a3f149235cc6848ecd003647341ff8f8b02b6235451281951ebe38f476e8f5509c61ec203dc2a1011a01ec35b422986120ecc41a81ff832a049e51f8d090cea189c0938d4c828320d400dc75b0bfd000e0018b9300062fc4001812d00362b1c41a8a3f1a1229046b98003008a0504684885508a505069ca8bcf04f60a0a094c40d1ea60e8a00dc003054e00440ff8f7d0022000c15381ff01fe004400182a703fe4c240088003054e07fc094830302821aec0ff8855032a19d49c783b30035050692e819e8253004400182a703fe0ecc41a8a411ae6098c5e286bb0452117422a81291e1a4bb408382b700ee147c0a04229876620d45208d730e5e04a63ca812883ff116c2f281ff0d8a37cc0c9912b00ee201411494d080070aec0018ba9071e2e741278b99158e3dac41a80df04923952127c0030022092e7be81b588b6179415740038022000c19981b5081a2b1c41a8a3f1a123d4c1d187b51bca03fa0dac0030022034407fc7590631000e001801104964c241d98835049e0aec0ca80df0d75000e008824b042e121422d878301a22b1c0018835148228fc5248c8b043e374c0da8c4116de314c6138bc326421c3407b8679058a0c6c4e396510406156c07f41b58022092c12780d108b61e0c15d8195158e20d406f901f0369093e15d824f28e60c0e0228a41106a1aec2eb8c0505bf04fc5d7427585421ada127cefd08b61e0c1278ac7000620d45208dbb008a2f3c5ed8bab17a60cbc5e5424f8bca07fc362824f1be60e0c0c98bcf17b62d5c03b85db223a037c327424b8576004412582ab10aa2b1c41a8a491ba614bc97882751882314c613817b03290abe5698df30e5d0aae1e4834d2d3e2cec6ec885510da) (ReplayFast.packedGroup 6 0x36c5e585bb0016043a06dc69f0bd21c02016c011066e51ca003c00709be0d540088003002e081c14e8383058e12bc06d82230c5a00b2080c223053a07542918a5c81b700440018017040e036c139829d008a276c2578137000622ec0088017040e036c25780670bc60a741c182c721c2160c8888d710196117423e84cf05e209544b4896312ce0d2c02c800d1446295c386943f0f0e181c43240db853a0e0c16384af066e088c3168355005b006c1a58059001a05bc386860a800f00b400380fe80cf479c15c86591be621b44138f6f0dba11f48c44007805a001c7be4035839600d2003c02d000e000c310801128e6022415481cb006a148a032c75905bd00d632c8ab6805b005c0018011066e00b401a838f04d6006c0964035802e000c0088337005a10cc24280070c421c5c01a8ba917222e645cb86851fc207042dd8a75129e0efc1e0888108de077a01ac02d0006004419b801703b60cdc00d826a805b000c0088337000e188400b802d06662ea45ed8103182e0e0c15487fb03961c343648c52805b000c0088017005a0e3c0c1812d066e0dcc2a882c700360e8c4b68a4100cd00b600180070c42005c0168b9300220cdc5cb85511176006c5d0870d0eb62dc401082bb2a1e036c24a80651c9606bc76a402d8b1a004419b84850d7e00d41638089008a0e0c47282a90962298c52b8a5b039600b408086c9271e1a2c0a18689027f01145319663027e235a0a1c5d517bd04fe4e5891b07060b1c0aa85df21ea1fec38882e48203004419b8383058e17a43ad813f0202017c5bd8a2d16a104061108bb0806b00445e283371792062c52081011ae6273ca87400783f6001c7be815b01fd001e0fd8f7d03f64c240fd80ff006a07ec0be9395002e000c00890e10196001c72593df05e212c44b18d0919ea3cd43028d6d1789001e2f1858308ba444487081430d36001c69084cf04a900d60fd8f7d03f64c240fd80ff000607ec0be88bb0bc643842c18d710196348400e82b328e6011401a8a630f2a207c3ea82a510f642d433782390b6109563da87f50f2609549a141fb84ea098c0018011066e07ea13ac2630006004419b8017003609ac5d48b991cae34745a9426b885a09ac1998bdb16de297460b426b885a10cc13582c701120ea418b837506e6101c1d1868501b21c3491887d112c2399c238838106fe27b415e88f684d72d5c5e594031a39098e0018011049e2e4c0088003049e004419b8bc5025a0114520825fa02a20d2127c5e90a8a22ec84c86f9035e00f46f982b329a5005e0ca801684670b142ec41ff810e0b42033d22d06e9016e0879022802f016c0018011002e2ea45ed8bf1182e12bc1998759180a0e0c043816121c6314c3868ff10fa1005e02d8067002e0d5206fc8bb0576097400d40178446081c14e81d501b21444124801680cf016c03380df01fe3df4189811e81bf019c02d800301be07ee09681db97262f14022818c81bf1afc00880df07520e3c1b9846303060b1c0b0840707461c34a1f895d139a258c511909f0eb60b74a8787950f121e1c11e843109ba19120b0c8bb0a8a1ed400d94d3035a1a6415c816081bf22ec0088545031a34446b980df150a2e5c5c88b99086a043c2dd8fed147e342410f8d312cc616a412f86db03de2e8400d81ad0d321bfa06fc04501bd0636520831c81bf22ec94d8a8d17962f2408785bb01be28fc5d58d09031a500c080887d00420aeca87834d076e110a0c6c8bb0a8a1ed400d8731035a1a641e9948102c307bc37f406780ce04b40b08f7d00b6019c096816102fb51cc0228a4102f905860338b9300b60584080818c82c3092403380030bd215143498011044a11e423b90752b46134432685eb02c21bea0c6c75b16f648b45a8418ba45a2d5a033c0030022021c7be80110006021c07f80110006021c124869300b6019c080817d8a4620d2080ca41008a478a033c0031176004415d81010f2a37cc32681af22b216d4033883482030aec00188bb235e4e8c151852300a220d4119822f14820d340e5889b020201147258ea516ad021e45d8693280e021c3268df281130114692408791761a4ca0394d3057207ba02dc05b06aa065402d80030112004419b852d106a2e4c043812c8113016c001864700220cdc2f190e10d2602240b48f0d0a260fb40cf8bdd0ee217745a841699be605a48ac40898c8e178c888869321c24d842d6405b8006004419b82e3032a022426f829d040e12bc139823b008a25c4443805b061a4cdc0ea40898022000c19b80ff00060b8c0088337011206547be8337010e05b641a8a3d0b8a2c220adc52d023f021c41a408980060b8c008833700b6092404488351482065408f8bdb008a2ea208fca3f1a12021c98b8b9081130cdc296408794820114a394067a332500c44c405b857600843238337069a008c0d78066804722ec0989137082d006e3da829e8017006c52040038006002c08f8023040e12bc1aa822306b20a7431b836501f205f41a58017001a1c3475593eb14ae296452889d11426288c684907d2aa24734a608f5305121a0402d81fb058a42b2011c00b20ce002c84a800b0282000c005811f1272173441a801113b210042898a411ae618dc431826d0b9a3444699871710063e440438a411a2235cc31b886305c23e4413685cd147e34245248ecd0f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c344b68ef312e21d0421d40798006074c42683e100b60524428800280b700b400183e1109a074c43b88511b5e016c03c829d0696016426f8223070618b408f407980b6000c0088079029603fc001805b00f200440a58147004d052e0e98545049e41d466b81af092901f66078b670baa01f20a3c00300f21a74a35805b005a21dc1f08daf10a221340e9801105760ab410c80510a46085411781cb00fa1c34a398ccb12c6257c3ac8e3480fb2f4c607807d0d8101e602d802d000621dc1f08daf109a074c0aa800307c2214402d814f03a5016e016800310ee0f846d78851109a074c02d807906b20a741a5805909be189c1c1811f853a21945288cf514b2288c26f830d06ae1c340a3859f0896157c2ae83b9119209141bb86110f1901e602d801101a200c407f405b8022000c06888a50d3a178c2d580e90fee35c432c8df320a900c6008800301a20f8442883b3023d00b600183e103a62144018805b00f20a7411d82cf09be088c1c1802c80f3000c018805b07aa214445283e1002201e43ad82dd05760d342088133882e0ed40b595a280f3074c428814b034a10b48f1912714ba24e202dc0310006213442883e103a601e407c805b0266053c163815586e60e8c1ba83630e1a532a03cc8a507aa069434e807901b606ea0a7c0f9011204ce1fb8bc916ae154474a40f588ee3e92018c003109a21441f081d3002204cc018829d04760b3c1a5805909be155c386838320c100c6008800307c204cc428814f03060b1c01881a5066e0b743b883188063074c18b8557109a0e8c386896113da271c4ed885103060ea45638363090e19c401890490e7a0dd469f80f4829f0044001814f034a0cdc013414f8022000c1f081330297213442881d302932b1c41a81439482226c0228ceb179e2f4c5e581378ce205ea099c3d5109a214445281d30922050c09b87951be6052c099829d06ae0d64167834b09be189c386804507062844432883714ae2964528836712ce25845118997050a584c665814706ca07340e8814e826722941ea80d1028604cc07f414380f2178c3cd4133914a0f54068813310a2074c09b8795106a4664520923b179d04de06888a507aa214441e849c826716d41d9879b00f1016e14e84df040e075452e8222802f259c6dd82f3102d004e6f98270800f27cc5558c891795000e02d835500b6001c00b80130006088c257820703aa10b406c810190aa019a03fd03510f5000e02d80070006004419b827300fe0cdc1398137110d004e001805b095e081c00380170022002c13980130446075429180d900ce006c03fc133110d019e14e8aa3139a32e42a8835706960164006870d1ca2257c3c3838907160b2403f40138022000c00b8007001622ec03385e304a2040445d8d710b0600741e5845d0566004c9e5814880cb04241ee832480b7019402d95be827f1d645ad406580ca016c5c940658006004402d801700ca04b205dc41d1b810196032862d0aa23a545ac4065866e2f7a02dc007002e000c008805b1752019405d813320cd02ee9848c270aae0ccc45d83370036305c629862d0e1a3fac4e6875b12be2e34162802105762f0c90a83c92071019602d8007002e000c008800b2611016e003801700060044032838f0eb2016c5ca4065800e000c03280bb002204cc01340bb802e0194003813f017603fa09fc065000e000c0088027026f22ec0108855057604fc32c81af287604da09fc0211be601dc0f4886e826f0aec01088bb003a568c29e8f9d28b5040e68887df1545040634f81ad1176178c36c86fd25d253ca05dc523020220d45208d112b6602ec5514101900623f431685510a4620d469a8a4100561f7a032c003000e005c008806502aa004400583170d0a050445d80212a1e0aec90a8df3035e106420a834d076e0eea054c873021d002e06d800a80cb000c0088007002e016e032800301b6004409988bb0152016c5208d73217e1e5425b885527a102a619b893880cb002c00d8337090a22ecad9862d00ca016c5208a3f1ae6342485f8795073a2aac811406591760084a8782bb20be48543ca8df30faa02a49f5400b8016013c12785e9066e151445d84a71eb611e424a801d0566004a005c24f0bd20cdc45d80210576417c24a81af2bc6004a003c00b06aa002c26f829d040e01144ed84af000e005c001801100ca09cc09b829d008a25c416381010d3e06b445d84af0bc61e6c36c86fd061a1964599840a80cb137c14e820707060b1c008833701b6088c11d802d8c5a22440ea400b80162fc4016800b025900b60058b93005a002c0038177002e000c04485b5020601943cd8190820702249ca86bf0022121419b8143020616343554103808a298c04482c72cc626b444589e70bbe18b455984b114ae296c015813e805b2f14005c007002e000c008800b06662ea45ed810307064c24199833701b6305c613862d2951002e00380170006002c542838f172200b45cb803517323df406dc1ad1176151406d40358aa218b42dd8fe1021e07044408a410f8235ba016c5b90021002e0038003002e0044005802d006a03fc0168035035a22ec2a280db04d605563da950f028100d60448523035a22ec2a280db085900b619b80ff066e02242da852d035a22ec34f86fd0c4200d4154400b835a22ec4018183151a00b4a398bc90a8a) (ReplayFast.packedGroup 6 0x22ec11f82bb04ba039201cd43f018900b60178003047e0cb40168ba91016057415d88bb00a2037c01082e90072017c8b583b7082e104422181af062a543c9d8405f80060cb411f815d10160aec45d802100720e3c5318759172a0cdca8782ed0f2a37cc22181e3035e01bc89b4051a01a00b60178003067e2dbc001833f1f2e057445d82bb047e0cb401680df00420ba401c848f14c61d648b58b5b076e110ca874039879204e2017c011000600e410384af06b208ec2e181d501160cec1b2835500a20aec1ac829d005e011426f885500b248ec0ca402f84760d64257829d13fe298ca60834b0f6a00bc1244051840e000c004819d0e9e0674382856306ae0a7402884df10aa0d2c02c94c114c635cc13282d90915014638282c7008a0e0caa089ff14c621fc6a188ff0f8e267c52b81bf1416259c4b0855b1192073c39582f501aa0a4201cc0391efa000c008803917521d345cf815d16a62e645ce8fe3071e2a14563805108b61e0c1748e572982299453483c71d9a017c0309103032901860018b9d022e28140af819480bf000c405845b0f060ba4a608a63143e2994509866900be155c03086530c9e37cc0c9807680c31c34001832d047e0aec0a1911b14ee018423284991e961d22030c45b1bca1e546f9878724a6147a02fd4c114d23b345318a1f14ca0f1c3868881052616742cc91c701720b4c08b83e70c4e2812028cb99173a3f8c1c78a85158e10d41a782ed0c6e12b413783c71d22394a01cc011158e000c19f802d16be2d8c5b7813f0cf6000c19f8a7d06ea00e417494c114ca298c1e38d73091e3e44150808d0fe201442ab819480a30a4c15a85988073121433d8003067e29f41ba871710061ed46f282ed012618dc3578a2b10aa01e4334402f885e189c1604011802201842578355040e000c11f832d1176075419d83650576097402f80df0042050c01c802f00a2148c11194c91eae036401e801d00ee019c29e81ef28b5017e0ce8003047e081c0ea833b06ca002402f884880c30044001823f02ba202c030900d00723df202fc5e30a8a0204a87810b00be127c27b827f05fd0186001801102ba08fc405833f005a04fc01cc5450bd2543c085805f0e5a127a017c33702421d92008c003047e004410384af005e075419d836506aa00e403082ab11fa215407c80d900cd018600884af06b200bc01c8675053a189c103800303aa0d5419d83650cd210241c18a5708d6274400690650302088a01cc003065a08fc10381d506760d941aa82bb02860d6414e81950cd200e411186370142072c1168235041a01441b7810b0b660424083801d098e03d201cc29d008a298c7c491cd07060b1c0ea858d0ac60604068834b00b20144386916b10c234a41db83bf14ae072ca1a88d712ce258417a841b019a24f2017c01106b212bc1038003047e00240ce81d506760d941aa80610cea00bc424810b0bca205466c85ab0a7600e2017d435010a00ba030c207000607541aa833b06ca08fc4248041821617942d58e9906dd0046001823f061200c438b801100822a145d4838f173a2d4c312815f0cea12b43ac89d1172a06d417681c90aa22a8c3098571023a033c26d841f0ed21b4c224871113fa267403082da80830044001803110060cfc5b78b6306ea29f433a862701fe03e417681030eb227fc53186d314560102008c003065a08fc018880b02ba0aec0a1812504960044028822729920dbc2d585ad02124b4a008c003047e05744058195065a0aec0a1810b002204241248107089e03d42639137003a4c3c10695870e5e096c40693ba8287082c24d401180220dbc2d94125800600c40ca833f16de2d8c07f80f905da000c19f83750c6e024c53e8669091e2a2c5318a5714b24734b318f8913a2288c46b88d920fa26dc08f824916cd047e3f1870d215a38ac12288cc821711dc23c9137286903fe001833f036a04fa03cc04514c627fc6b5804182fe010201cc1090d6500c6806802d80060cfc082401182ba08fc4f480391f2e2e42001c02d06aa03fc001803107c22134008810b00f21d6418c8337084220d2085c0ff005a000c1f0810b085a21440cf410b8062000c1f080ff00220cdc428815a81ff00b409680030062228c428869d005a0f8407f83e50216067c0d885228217000c34e8011066e178c07485aa81ff000c45188510d3a0f8407f819f0b6a148c3cd865c81ff000c008833703ad00c600183e1109a074c0188ac7106a01e4428814280f3074c18b83a30aae1c341344031805a04b40168003006203e403c407d8c4e302a03cc83514822144092405b9be63e8c03b402d80060f84008802d00b601e411d830d00fa074c2ab884d06960b3c4b6897103aa0cc41198273055a0d9203ec1d3053a0d64313884d00b20d2c167870d021501e602d802d00060f8403c807d062e0e5c0e98557059621341d1896d12e21d6418c82ad05ba08cc1ba407d80b600b400183e1109a074c08f807d0866570c386902307fe0b143ad912713322dec06c8d1b0c5a467a03ec11f00f2016c016800307c221340e982ad10a203fc03e411f80f2004419b805b005a000c42681d32aee214407fce4b01fe155cacd40ff8a5a25b44b889db0eb22fd45d795c516b501e602d8ac70006074c03c831706c619c400183e1005a0e5c16281d300b60c5c2ab884d0746)) (q (ReplayFast.packedGroup 6 0x14022953113b627fc35e4053805a006401c8359053a074c313804d000608ec17d889304e6170c000820703aa022c6f288510f2a137c91d8d6b13b6045c881404d80720064026822300320d6414e81d30c4e081c0ea906513a2214452b8408809b006400182fb0bce0344016403980320d6400182fb095e13643ee874b0072088c026823b0b8601b4729404d803200e4111800305f612bc3ee820700a601342f3405381560d62026c01906b20a7401c82230c6e000c17d84af0fba000411f832d040e0d5c02684df07f6102416380450706295c52c89ff14c63ac40ea80f913a2288c7a8910b239a0edc47f907d11ae5a7c4db80f5023e13341a5404d800208fc00c800900ce0d9201cc00300320bec25787dd06b20a7401c875504e6116c0268d2f190d013600c829d040e12bc11d8e5314c6011444640398006006403c400f914e1a7444a80031a8e178c2d5852501d21ffc115829b216a08e2000c00110a200040e98019005a0134007823b0aae000c17d8207053a137c1c180390c560d2c38687d1287e1d540658a5104e6219431690d3044500e64268000801f074c001801905f6081c14e8851109a137c315834b07061c3403082230aa218b401c4005a002170c11d82230aa20a741ac862706ae3b8c029953520fa001491d913113b627fc26d81a9083e38a41648768800b1ea43d580631346112400789191a560012026c04d10a20002026c019009a088c14e8359040e137c1c1806f03a901360008851009901e603082fa809b00b400081d300320a741ac8627040e137c02282a913b6072c026823b14363714139404d80320a74001800103a60d64313820709be01e4065802d05f608ac2f3401f876e4faa000c003003212bc17d8207053a020411180010476007c26f804d04a621541a5404d8032081c00182fb095e02041118001003e2232014c6490f7e07ca00fc23b06ae0a7416380450706298c024910b094a172c52b89670a0a0bc4387871101a615fa000c01900060bec10d808500320204111800305f61364000820703aa179c0ca855101b2085c25787dd0d7e0d5c14e848501120c34162816300521a24345808d1116235c46c893711d6007c0d5804d14ae2944492886b01de048a046c20507863a7a044c119079203f4227943480530a74316855102c612bc3ee835710f611ac03f8a6514c60e243d4896712c21fc43b1891f0051021600c80810446000c103829d09be075406c80790a2218b4124862a8103000403dc0190006136417d81a10bcd01b611d829d0c6e000c25782fb040e01b4242827680df036431b88630962295c41689d125ed000600c800305f6000410d401782020652000c019095e000c17d87dd00021c5c1ac8207053a005c11d85c30eaa394c1398a63008a137c036822310aa05ca036c63707e1005e10b801900020d642578207053a01b4111863703aa03e406c807909be005c186806720ca154416d89cc802f006400182fb0eaa0a7410383590c6e000c06c82c509620e240b184af05f61f74000871706ae01bc3d481f91d824fac52b86810cfe0f0c4e88a13002e231497b907d0d0e26ac213896b0e9101be38e87f100de268453289d1064615e42a9844880f30b1c8c1406f9f161f848e688d880db006400182fb0002018606885e680bf0f0405740318bd2042c2d5401980060064008402f8bd2042c112401f851607e464a871c80331d4c001848900062e8cb4e802f00062ac45d18835148201145ea801911fa040c0ca401980062e8c0178835148201145ea801910a2316200cc00316d200bc41a8a3f043e34245d18a41008a007c0188c2100da0064120827d0fde347200cc0030032014632390272ad900c6001801f0032178c018402f906600ba024c68f078221fa017c01f000616d45b486df0bba477c5ff40198032018400186ad0ea600bc0e9830700de414400f800315622ef402f8b69106a290451f8103043e5814610875900a100be00185f900061ab4001833d00de00bc3a9800300de4144024883507562ef403d8855189901be0378307000605e43a9801f00de074c0018c3b00be189c41a8a411ae621449a9406f800617e4001817900060cf43a98309000630ec5b48211223a0224093819517a9019e1e48119286a1a94263847b01ea3f9435440618ea6000cad3405f958e17342eb805197fe03446084049803e000c2da85cd11fa00c68ef956c805f000c018802f002100c60018c70805f000c19e802f20262f3c1958bb6805f000c11f802f011254aa017c003067a08fc00f85b50b9a175c01791df06062f1a017c0490cfa3da4195402d80060612010c1c52759006600180118ea60da2004d3fd0cc2081a001c0030032004400483e1000608fc0d2802c8023000c00c8011000600241f08021005b17c47cb86608043000c11f832d114a0f5442882bb0266411a008c003002200660ae83548023000c11f8009065a22941ea8031033a1d441b282bb208e105c0b581b3031e0c92004c003047e0cb4017802d040e075419d836506aa0aec45d800901be00840fe88bb1be6110c0d79137016a1062004c02f005a0044257819d0e0a21240048207000607541aa88bb06760d9415d823b06ae0a7411f832d0622417ca8785ef00320d2c33482c7070601443b686210c8e1d1c2ab8685076e1102028c003065a) (ReplayFast.packedGroup 6 0xd1c9148b11253e5a6422784a9015a0264397404d80020d1c7dd8df3162211743278de509e500de0448005006e0134ab680d100ce020c1a88a3f01aa342464580bf1911020e0008347232a034c24b4067809a0014ab680d10bfa00dc04480cf0d5a2774532404d800200dc044800508be009c068804f009a17a4127854500363d6c25480cd092a1cb40b892fa809b025c13040378b1a022400280372ada034402680830d7e019c51f835080cf019c8f84083800217f435680f9218618dc5208a3f1492388c14b8d111ae63424766837d1a661e9c84885cb2b4d0136000800501a20d1c02680f9232a0b0c41a80b7147e342405a40378002022400287171006117c0138087006e034407c8835148228fc5248d111ae634246458dd31d9a031c978802d01b203b404190951f12276431b88630f4e02ac05384e7074a2d9c088857881570e1435b8aad0f822092041c0010f6a1e0c83a8731089e02ac0f2967b0106032206cc75b29b900de000808708be00dc05040d5951226bc5de40d380020d1c2f4871f0f36013c63f933b089e03d42d584a10992130c90c86e7226e5032067c2c3019e0edc06983bd270619d45db40d380020d1c05b8b1100ea1a9c6a4810923a6324c0f59664819f21f46a69012819b22ec2f4854529a612dc25382b30b21031e45494688037036c00d40c58002117c1a38327021202be00d8496812f000422f8a491ba628fc6458a411ae634446dd858d018a03e4057910d012d02be51f8d0900be04ac0578bb6818b000422f893915660df48dd80cb01f22a8a05cc00108be1a4c1a38295064e2cfc76d8c7f03da07bca2d8b111a2613042f540b780020d1c03883a1288a541c15f40b580020d1c588824927ee0edc1928107098203d2057ca3f1916342452083bd016e3222055c001206601da050c001068e117c8ca804f167e31fc227847701ea41d439784a3098e48a404cc81b081d025e0048bb723f23c8a004c0030011024e000845f068e3eec5888df300ea1174ac28c7f092e130c2648643226e1a9a00cc5e30d26006432391110b0a16ac04c847c806f00041a38fbb232a2c4463f80370c9e444426085a71fc90236000845f068e3eec6f98b1108ba193c2c4958510b90226002804b80021d6c3a98b7508be2f52002cd8b091a0014025874d18962f4460e8bb916ca02164f78c8d266d02060338bb280db00042f785ce809700143a68c4b17a23074554806d181a043c01a85bb0a9e290451f8d731a1200b4b31804b0db60924621406d800200143a68c4b00da1d645fd80810bde06142e9917e8103000c60e8685155230dc5638627106a36ec256406d80021d340368753188a45fc03dd57500f317bc2e9406d800a30746258c371ed609240fb402d8c823c72007c00106a61a4ca03950f050207ba002c48d001e00142c6806d0d7e1d346258bd115522ee46068079148228fc6848c8b005a019a03cc9f71069019e1de82cd1a12322c57f91931b62019a037c003156606e4551406d8006003c00280f9106a290451f8a491a2235cc6848c8b1d9a1d346258c3717a22aa45dc94a5181a400cb318f8b0ea647341668f23205e1f8c431815712d60e32033c1890d21003e6c5800f00c306148bf95751d32036c377405780020a5445d834704ba014e3ca80b30fea208a026c0010bd21e6c99d8224801f12348bf8d8b000a3a640c29575057603e408588351492374c9788a411ae636ecaba8185000a1d3461b8c0d2006003c4ec8af906de1e542d981090fea563400e4045899614a2002c00522fd00e645d80010bc6593c3cd8039226e0f4434d8d7125aa33c432a81e1253d00e60008295068e178cb2786a71aae01d42868cf1018e00f200cc5e30c8e161400c8582806300040f381dd23ce0faa017c00105760d4c2f194270c1e23742a186550a1a17d40d68d71255a2c4c1164005800200142f1964f2aea08dc03a80951b1500b602f874d135a2ee4a5282cd077a3c8c05b906b05d50066349879b044a05142f582491dee12f40a84005a2fe00146c580190e9a312c30f81b680330004aba8095002f193c21e4005800a45fa007c003189630dc30f80098c4e198a002d5751b1600042f280950216010422b8cd90b5604243598519093d000e16b8001800600041aa40038ea600040018bea80030014001801905f6081c14e802d002e074c42688510c560d2c16784df0e1a1f5c1c180010476155c3aa943f105e25844cc83f304e629444c48a21047a09144328b0700ae188431686331ada088c04b839f0bde116c2c58187019623e2000c019053a081c000823f000a005c42884df0706000c426862b114e0f540e9802d065a1a7444a81d50012003c93683651d9e088c589969f01b211ec3ed8e50802f006400182fb0bce00640ea8207000a00bc03d822301b210b400182fb095e00b438b84850062005c26f40318476153c44087dd06ae0a7416380452a22276c531863f1a6221f42e588ff14ae267c4e8850521163192017c019000200241b2800305f612bc3ee802d0bce000411f8019000a081c14e8089034200bc26f82230c5a0e0c235866f006100b600c800309b1001600c83590006000417d820706ae0a7401c81d30c4e00b438b804d0476170c44980530446400400289cd1a22069c10f89ff2206045c3694005844608ec2ab8359053a))) (q (q (ReplayFast.packedGroup 6 0x294468489972a4235346438675074e0d6ca44406980e21e5413c806880e70004a49875e80e314ec3f9882080d300043ca8dfd1ebe0e8452d8ecd2a42353433a83b70da6068c11840518002179402840418002042c242845f1d320cb4020836f0b66042400e84fd0a76011405980690faa14840388a5115f22184310837d0bd603ac1804071990a3624a908001141e34242c68f8910fa0edc1df969f0d4e01ae46b841b03ea26a407940698002011415d88210a520ebc27684c70e7650e49b040458fe6011202fc8330009014604a854108ae127a025c04b1af100de3198036804318b403e4005800a31dc3a98001000a00843ad8fc1170d011e00088a7068e0f548ec8de3016e030c02391d31622326c12e81eb038611648ae809b0546120c90c8894809f000445380b7162201d411b4049906a03445634021830a0016002812d000a0004010848c806b000422f80430023028c033400580a256fc0288cf3000a014401a804900220cdc2428717109a00640e9842d106a2904688804f086610b45e28be908d22eb45f08b5900d22f7a01ac0512b7e0014028803500d6004402f8cf280d700140cc81d280bf034407c8835148234446b992810f2a017a01ac051006a0042024c69d114601240d8405f8002074cad784391be22f7a028c0010022001442681d308be012c0138051080a0cdc2a2814b085a017c893406981ee0b345208a3f257e271c060906d191602c446684670d05017e219875b170a2dcc5bd8b7d0e1a0b3431694bd01ee10e41f7958280a31d6c000801108be009c002884d03a62e045408b8516a2176c41a8a41026e35cc5be8f5f00861e54000903320ea01dc22f884d03a61cbc398844f03ca084c26a967b04b63ce49f8801d06ce1fdc23c853b0a5100460088d8a809319742f4879a8087000445283d523b2378c365810909222c4a01bc38710c900ce2869108802345fc0028011109a02cc0e995750e9a0ab417b8d750f2100468bf80078ede0002002c033000e2fc4003803727be0044002804300022f145d68bdf059a15443ad923716ee26045f44043800e00dc0028bc5175a2d640428be101a256fa008c0110067001c0194011800e2fc4003803727be00441249203147e001c12f4037800e001401ac75b00021c7c5bb40299b2a000200cc71f000100460028011041e4c2400080070022001410780190a5a20d451f8d09004e1c7c4c093df07d245ac6359403177602145b34011800e2fc4003800500224f7c01480d108b62b1c3c18835240628fa014c0072b7d004600080050e3e001c0088ac7106a28fc684933f0fc6159a008c00501a2009a003c0070022001400380010043117c0a04007800e5a4c0008007000a117c8334013810602340264007800200140448037000e00840098029106a3cb42164029947e035468483bd01e1004e0108013000e00dc0448005005200d40e38834806b2904688804f135e308401a8c10805300041a38fbb162201d411b84028043004c35f8007006e0224002802100a2010c024802906fa55b422c842d00be1e545294049800248a4014404380d6290451f8d111ae634246458081009e031c02496830b962ef40218b8680530014003800121221222010c0010026001c01b8005004200a40d783a12a0e01ac51f8d0904920004038834727ee0edcb00922f0d4d00a60008005006e001c0098b112ada19240108029265a01a43ca84ed00e619bc2fe80a9242d01ce00085eb01d610b48eb91ba80d314fc22c864909f612f426084832afa017ead780008043000410784028027001c01b8ac7106a28fc5248dbb1a12374c009824d202604ac8868008802700dc5638835147e342400382490041001e00080370112001438b880308be02640528013086601a4039816d0626290451f8d111ae63424645804f00be001c063862d005a42fc5598571070a139c55687e9015501ce0008005011200dc04c80a5002601a445d845f085a20d45208a3f1ae634246458007018e1f5485f8795096d01a600080a508be00ec013404f86da2a6201dc001052a0d1c22f804f007601cc1d096991aae113c89b8475094500ee000845f009e0a5445d8df3162212dca6984590566128c3c1859080270004002845f066e05b451f8d0900d2001c3ea8013035e0e840738659229e162422a803b015d004e45d80a708ba004a053c0011be6561439a81ed23ce01dc2c48543012213ec261849680d3000445d8347052a3eec6f98b1108ba1954ac2858909f6024425d8735226e0bf42098411035a01a2052c00108be2b1c41a8a41147e36ec6888d09043e0ff412683bd10f2029405380a3004d029e000845f00ce10ccaca93691a660022052cbb715120022051c001068e3eec6f98de481330004002845f006e022401380a30d7e0cdc0b0818d1ae6021c2168835147e29246848c8b0102374c0638fe125e200b4b4180a50131021e04b808681470004002845f004e2b1c41a8a3f1a12322c053806701461d6c39f8f2316e5029e000845f004e013422d80a30f0602963ad93ae813321f464488f70db62eea04bc00111760d1c03981af0c9a355c0989136810f000422f804f04920a5445d8df31622534c25b864908b20acc05284fb0a3a2002041c001052a0d1c7dd86471be62c4422e958509f60f342c44067869e013c2408001009e) (ReplayFast.packedGroup 6 0x5a2015c05f009a00a4399844f08b201c405195a280530014033805100b5009e00880f900be013400a9569148234446b98bdf004e218c1be807101ba1cca013c015002249fa00ac01100be0014041802709120054007800b085a24e4316855101260d7c41a8d351482449c01580d71a2235cc3668863011e217a00ac05f00220014041893901260d7c84a80f9106a18dc5208a49224e34446b98dd3221a218c42f826d001e1b34273806e8023017c008804900520054ab640298022017c002802919e5012602f8005014a014403e8001003212243c280268023017c00280830912009c19b80d1212a2b1c00881951f6e012452491271ba64434063405f9b160014428917f030a0014027848d010a567c06180b300c25684032805f117602dc1db9521000a05d40ca4065800a013c04483c9016e020445d81b3031e59c2030c0c322fe011c002804f2aea0614030805f1176036c05b83cb2cda47b4036405f891a021402f8af91aea2bf2030d17f008e0014027818501120f24032806103660202042cd8b2aea45fc0c28005014202c40238095018602d40428541012208dc40a885101322bf451f8d09017e04a419940bf800a45fc0c29575008e021405080b1046e214404a8541016a024440a80c301322bf451f821f148235cc05981951ebe030204cc0050162028402783c901023a6466e825906f5024e1968093000a013c041806d1f6e02248d49361017d00a60268029160237cc03e8098811f139c04740c7947e087c6dd8009085e309c7278bc28187215400240c18532306c3428c4080030c2c00040bf864e000205cc981000102de3078000816b07c40004003800612b2058c321000102be1a48000815b5a6400040ab88be0002054c6f30001029e2028000814b0c3c00040a3acf60002048c0910001025604a80008143385c000409f8502000204dd41b000102668d28000812f48a400040939db60002047c00312e502368e98000811335fc00040859f760002041cf15000102064fd800080ff0d1c000407d81ce000203dc003068901e600181d880e30c14000406d86020002033c399000101461cd8000809f0e44000404d83d60002023c3530001003e0ca8005800a003cadd80e30032362c007c001001e00140268fb700a2019c202880f009e011a033c005009a0cb40078fb700a201b400091d9114a4c3c5718025800247647dd8b111be611740124051a2fe0136000800500a2013422f87532a190136026805180021c7c000800f0ede0612007c005001e56ec0008005001e0144071400f800a003c033806d8ea62da41a08b8680cf003c002806700da3f04000406da69a0ce497540678002014638f8185001f001400780e3001e0144add800480a300041ec800f80020014007837506820b7422f848c8047000404a86550ba600e415d88bb04ba008c372806713d2007425e85eb028a0142033c10d013e45749b081670bd5008603c8000801f003c0028fb7001e009c0078021007645fa02ec0010c8e17bc03685830b0a115c953403f8d2a0172007c001000a117c007803e80a70aec45d854520be17bc188803129a21db409786f880630004914942728364c3415283e2803f00042f7950f0a1a0252007c00108be003c010801f2a42000422f82bb00ae00c4aba8f3d0faa1d346068739183900c6000845f00f5007e0008021003e117ca90401f80020014196845f0576015c01895751176417ca8787d500a6188400f874680a7000482f87d51176014c30791370d2a0102029c2bb004622ec1be83f510c22944684887b0cde0104418403180020014196845f009655d2007c005001e3edc0078021007200c4062917e806300e405c917e801f00040108005065a117c033800f2a4e00bc7c695750c5a0aec45d854520be036ca8780530faa01fc9f5866f076e1d1ca03402f80020aec45d85e32c9e00c4017822d261a023c0d686d90129003e010800f0002117caba400f9176003a034c6931176178c32382b1280e35c4690858280cf000422f80610041010600080970576008c02084bd0bd603ac6898051a3760fd46a44041800248a4a3b8076804300840208fb70009010600080210081013601f800480430084026917f0022009a026c00108be548400080030042013422f8ac7000a3214217862700a21ddc25695a1020a27441e3912102262a8cacf405180020254002832d1f760084026845f085e189cad095750aae15040288d8901662be47108c8724762944a018a63132e0e9c1fe40518002189c15d8dfd00e244dc41087d5049a3b14534837d1d9a27ec0d18a04809b01440108069009a019c0134069a2fe0146000845f190a000422f95210002117caba80010042117c002832d00a20d3cad082490cf601a452b8a5114b627441e38d091d9a394ca4486370a6501a657c805f8e9a400a028c001012a193c025826703361142025c001012a193c15d84570b12160c02582fd05f208b424c820b0122130421b404b8002025432784570b120d742608e99086e11d43af913719320072010c00500423edc00080210083001422f803f820a0ce401f4021800200141968021008245fc0498edb18fe125c3da8f4d004d0106010917f0026028401340218002017c025800508be55d40008e9900e6117c15d832d021601040288021190a01a46c480b315f2)) (q (ReplayFast.packedGroup 6 0x5c02c800d190e0d6400180ab06ca004c00582d0802f2154009c00106aa0014000801109be002400184af01560d9400b823b0d0a004c02c800d02de321c173835900760b42009c001000602ac1b282d10002000c0048011002e004c3da84af04761a14111855109be00ec83a8f4d01520c34173809700ee0ef4056832d03aa10b474240138002004c25740178002001400780090022088c2a884df000612bc00b834b00b200343868c8706b20314173859f06f22584528868b144200dc0a640178002000c05583650012004411184df095e005c062801b061a0b9c1398001001e001410083bd0aa2075419a8d3b20e625c43888d111ae6260c8628a60802f0004257800300120044009c001000a003c1ac82230c5a1e0c21c80f900321b32008c00106aa001400080130012000c25780ab00220d9402c8c87027a0d62008c011000500260ca800100120d52008c0010021004e00084af00060034008c7b50172225a004c001001208ec00982230a9e09241a584af001a016426f801106b2005c18682e729dd005e000800301560d9404382d0802700042578249001a000c055836509be004c18682e7077a080474f8001114100561148364801300041aa81950002002400180ab06ca12bc26f824906960164006801103fe0d62008c001001e001438682230c6e3aac9f58a5914a2288c6848789239a09141b588ff125e3882004c00103aa000c00981950002000c0558365061a0cd410084af09be0b9c1de8e9f048e0032001c00106aa00040ce80030012004441d8001009e22ec2578855013602dc00681af03aa0edc1e483cb061a0054111801d002e08ec342821d110900760008848802f1a6c02388bb2a1e59b4a0386c70119005600080a1046e2122008c001033a20ec000800f000a000c00882230aa218b426f80091176067438284af008e0aec00a823b0d0a293c00b827300ae097482f842d0faa1fd441c834b02de256c16a82d3139a2944466805510ca00dc1c287f0802b001400082230aa218b445d819d095e005417380170cde007482f950f280e13e4018401d8002088c139852329a9005e0008551033a1c141bc87d520be212200ac0010576011c45d819d04ba3a643778848802305940008003095e004411d86850aae00240ce8705002a0384029852c802b0004010884880230004004819d107600e4023802e801300140008003033a12bc1ac86270cea005c42a8001000a067400183590c4e12bc33a80170eea137c00882230aa204ec08a8001001e001425783590446154433a8627033a1c1440180f9001205640ea89d112c200546868aa30d9a0b54169843f1032233474c87af137201ccb3084fd097100664e880088023000408a8005001e000426f819d00060d6431384af0cea005c10b8011061a0b9c09d83bd15fe157c2ae8a6514c63a6c6b9923b284a3d3ca0f82910d6e25f446382031f8a0c7c03d8117023627e2008c00109be200c008809509ae005200bc001000a12bc1a5800d1cc500560008005001e12bc1ac86750c4e0674382823b0116155c0048881078e25847c0815323ca0b4c23788c7119226fc47f8537119e37242234011812a1ee403a804705763a6403987f3097e095c3c94003832a00040ce883b000212bc26f8015061a0ef4173801104460674382821704920d2c02c800d000608ec282854f144229942cf83f31cce1e1c503823d048a090c3468a6d128626dc03c809d0e55000e00080150006067442486931176417ca0386490061005600080110006067441d8001033a1d3c13980151d3222ec03f82bb04ba00fc020801c802b543c03f809f03dd00460ca8001000601a411d81d50c8e22ec25784df00220c341738249069600543768a651d3611842ec8273003e0d9200ac001033a19bc2988848802300040ce807f004601746c34003832a0004257880309be000c18682e7002202f40008005001e0d641118637033a1c1424281d501f2005c5328a6314d2274474d89611ae63b340168eab284a507c00a80630e46243c4e18579040604d421440178002001431b83bd033a3e248e6887d0fde1cfc46288d51386005452b8a5b13a23a6c7668f231dca044c08b8579088a10a200ac001000a0674a128001000a003c0ce802d283e1ada008c001033a20ec002800f0002000c173830d09be0d640ce84af042e004411d808b0b86349caa0813b14ca298c2ad8e9b1ae65094a0f8f4f0d6e204c463897f04063c8c77280f700f50046000819d1092005c04a40038002067441d80010022137c0ce88490002003c0028359044618dc0ce8705095e03e40ea80150476170c2a789750006258443f81bd06c23ae200ac001000a121403f8359033a1c14257858d02163a641b7807309fa14ec022834b00b2003457c8e6327d6295c34083b7077e284cb4f806b1c010046000819d107600040ce884900fe012a007c00106ad001614e8001800a214402f800500021d6c16e80830259000600a8c77002a33cc00a801100be003c01385231e661544316801901c655a469a8a41019635ccb2080008033006402f4027801e017c026801500220014057802901c601c406580270056154480a8d34805700540088bde804f017c002804d005201c40578027002a038c00780b9002218843168b5d182e522468e8c070bd200ac7868209007a) (q (ReplayFast.packedGroup 4 0xc00082fa800700041aa800100060014053884f0002001c0558365000a000c053830d001208ec0e9800b109a0d2c1ef80108017000409e40058002001c38b8003109a01641a581d310060024005800d10a20004002800f061a4004111823b0aae170c1ac86270e1a137c173859f26da38cc9b5828f12c213acaa08a5113fa11c427089ed01f600dc43286d1057a0a1a006c0010006001c0558365006a0b42005c00100060024005800701560d94426834b001a0c3442781d3000208ec2ab896d002325c42ec81d4801b01fc012400b8d6a51aa004c001000a000c0e9884d06961c3402c885100860b9c0058001000e02ac00a40078002067441d8001001208ec0018007014e0c340ea80f703a6155c452884d06960ab4139852d032e0b9c02783cf016d001e000819d1076000400485c30006074c11d8557109a0d2c3868851000e022c0704009800a0004001884d06961c3402c81d310a2010c173800900170d6c11140098002067442480010006067445285e510760aec0198094800700041aa8001000602ac1b282d1000a000400484af001608ec342801700b20034643835906961c3400180ab06ca0044111862d0aa21c5c242803b061a08040ea842d2a9a276c4ef8d11138a4afc6708a150ae20af405d87688017000400284af0012) (ReplayFast.packedGroup 0 0x10b6e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h51 h52 h58 h59 h64 h76 h115 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2858 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u51 Z907 51),Z3760,(R u51 Z907 51),(R u51 Z907 51)⟩,⟨Z1624,Z4110,Z1624,Z1624⟩,Z2276⟩,⟨⟨(R u7 Z294 7),(R (R Z3235 u61 61) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1103 70),Z3905,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1797 u115 115),Z2392⟩,⟨⟨Z500,Z3386,Z500,Z500⟩,⟨(R (R Z1318 u89 89) u122 122),Z3973,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2486⟩,⟨⟨(R u7 Z697 7),Z3589,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1487,Z4040,Z1487,Z1487⟩,Z2161,Z2710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2908 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z3805,Z978,Z978⟩,⟨(R u1 Z1649 1),Z4128,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2329⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3297,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1153 71),Z3921,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1847,Z2416⟩,⟨⟨Z543,Z3432,Z543,Z543⟩,⟨Z1365,(R Z3989 u32 32),Z1365,Z1365⟩,(R u71 Z2000 71),Z2551⟩,⟨⟨Z735,Z3635,Z735,Z735⟩,⟨Z1519,Z4058,Z1519,Z1519⟩,(R Z2195 u59 59),Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3103 u116 116) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1017,Z3859,Z1017,Z1017⟩,⟨Z1704,Z4146,Z1704,Z1704⟩,Z2348⟩,⟨⟨Z391,Z3314,Z391,Z391⟩,⟨Z1213,Z3939,Z1213,Z1213⟩,Z1883,Z2436⟩,⟨⟨Z612,Z3488,Z612,Z612⟩,⟨Z1395,Z4007,Z1395,Z1395⟩,Z2049,(R u52 (R u51 Z2604 51) 52)⟩,⟨⟨Z814,Z3690,Z814,Z814⟩,⟨Z1550,Z4075,Z1550,Z1550⟩,Z2229,Z2786⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),Z3881,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1742,Z2374⟩,⟨⟨Z453,Z3337,Z453,Z453⟩,⟨Z1275,Z3955,Z1275,Z1275⟩,(R u6 Z1918 6),Z2465⟩,⟨⟨(R u70 Z661 70),Z3540,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1429,(R Z4023 u76 76),Z1429,Z1429⟩,Z2086,(R u52 Z2659 52)⟩,⟨⟨Z876,Z3722,Z876,Z876⟩,⟨Z1578,(R Z4092 u32 32),Z1578,Z1578⟩,Z2247,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u52 Z2865 52),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z925,Z3776,Z925,Z925⟩,⟨Z1628,Z4114,Z1628,Z1628⟩,Z2283⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 Z3240 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1124 7),Z3909,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u52 Z1802 52),Z2396⟩,⟨⟨Z519,Z3408,Z519,Z519⟩,⟨Z1322,Z3977,Z1322,Z1322⟩,(R u7 Z1973 7),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z704 7),Z3596,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1499,Z4045,Z1499,Z1499⟩,(R (R Z2168 u105 105) u122 122),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z989,Z3817,Z989,Z989⟩,⟨(R u1 Z1656 1),Z4132,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2333⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3301,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1163,Z3925,Z1163,Z1163⟩,(R Z1851 u116 116),Z2421⟩,⟨⟨Z551,Z3439,Z551,Z551⟩,⟨(R Z1373 u123 123),Z3993,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2005,Z2560⟩,⟨⟨(R Z760 u32 32),Z3645,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1525,Z4062,Z1525,Z1525⟩,Z2214,Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1027 u5 5),Z3863,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1716,Z4151,Z1716,Z1716⟩,Z2357⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3319,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1225 57),(R Z3943 u76 76),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1890,Z2444⟩,⟨⟨(R Z631 u69 69),Z3500,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1403,Z4011,Z1403,Z1403⟩,Z2060,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3703,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1561,Z4079,Z1561,Z1561⟩,Z2233,Z2793⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u125 Z3187 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1074 6),Z3885,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2379⟩,⟨⟨(R Z468 u76 76),Z3352,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1283,Z3959,Z1283,Z1283⟩,(R u6 Z1925 6),Z2470⟩,⟨⟨(R u70 Z670 70),Z3568,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1436,(R Z4028 u76 76),Z1436,Z1436⟩,Z2122,(R u52 Z2663 52)⟩,⟨⟨Z884,Z3733,Z884,Z884⟩,⟨Z1583,(R Z4097 u32 32),Z1583,Z1583⟩,Z2254,Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2889,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z947 u115 115),Z3786,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1635,Z4119,Z1635,Z1635⟩,Z2294⟩,⟨⟨(R u71 Z308 71),(R u125 Z3253 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1130 7),(R Z3913 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1821,Z2404⟩,⟨⟨Z528,Z3415,Z528,Z528⟩,⟨Z1334,Z3981,Z1334,Z1334⟩,(R u7 Z1978 7),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z720 71),Z3608,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1508,Z4049,Z1508,Z1508⟩,Z2181,(R u125 Z2734 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1001 u116 116),Z3833,(R Z1001 u116 116),(R Z1001 u116 116)⟩,⟨(R u65 Z1670 65),Z4137,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2337⟩,⟨⟨(R u1 Z373 1),Z3305,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1196,Z3931,Z1196,Z1196⟩,Z1864,Z2427⟩,⟨⟨Z590,Z3446,Z590,Z590⟩,⟨Z1378,Z3997,Z1378,Z1378⟩,Z2022,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z786 u76 76),Z3656,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1530,Z4066,Z1530,Z1530⟩,(R Z2221 u123 123),Z2776⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u125 (R u121 Z3144 121) 125),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1035,Z3873,Z1035,Z1035⟩,⟨Z1724,Z4160,Z1724,Z1724⟩,Z2361⟩,⟨⟨Z428,Z3323,Z428,Z428⟩,⟨(R u57 Z1232 57),Z3947,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1901 u69 69),Z2457⟩,⟨⟨(R u6 Z641 6),Z3517,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1410,(R Z4015 u76 76),Z1410,Z1410⟩,(R u57 Z2070 57),(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨Z856,Z3710,Z856,Z856⟩,⟨Z1565,Z4083,Z1565,Z1565⟩,Z2237,Z2803⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3199,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1084,Z3897,Z1084,Z1084⟩,(R u51 Z1763 51),Z2383⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,⟨(R Z1292 u58 58),Z3963,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1946 70),Z2474⟩,⟨⟨(R u70 Z677 70),Z3574,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1445,Z4032,Z1445,Z1445⟩,(R Z2138 u58 58),(R u52 Z2667 52)⟩,⟨⟨Z894,Z3742,Z894,Z894⟩,⟨Z1614,(R Z4101 u32 32),Z1614,Z1614⟩,Z2261,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2900,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z955 52),Z3794,(R u52 Z955 52),(R u52 Z955 52)⟩,⟨Z1639,Z4123,Z1639,Z1639⟩,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3292,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1144 71),Z3917,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1834,Z2412⟩,⟨⟨Z534,Z3424,Z534,Z534⟩,⟨(R Z1345 u59 59),Z3985,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1993 71),(R u52 Z2544 52)⟩,⟨⟨(R u71 Z727 71),Z3625,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1512,Z4053,Z1512,Z1512⟩,(R Z2191 u59 59),Z2755⟩⟩,⟨⟨⟨Z88,(R (R (R Z3099 u116 116) u122 122) u123 123),Z88,Z88⟩,⟨Z1009,Z3840,Z1009,Z1009⟩,⟨Z1693,Z4142,Z1693,Z1693⟩,Z2342⟩,⟨⟨(R u1 Z382 1),Z3309,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1204,Z3935,Z1204,Z1204⟩,(R Z1875 u5 5),Z2432⟩,⟨⟨(R Z602 u5 5),Z3479,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1385,Z4001,Z1385,Z1385⟩,Z2042,(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨(R u1 Z802 1),Z3665,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1545,Z4070,Z1545,Z1545⟩,Z2225,Z2782⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u125 Z3155 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1053 u69 69),Z3877,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1731,Z4164,Z1731,Z1731⟩,Z2368⟩,⟨⟨Z437,Z3328,Z437,Z437⟩,⟨Z1270,Z3951,Z1270,Z1270⟩,(R u6 Z1909 6),(R Z2461 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3524,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1419,(R (R Z4019 u32 32) u76 76),Z1419,Z1419⟩,(R u57 Z2078 57),(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨Z866,Z3716,Z866,Z866⟩,⟨Z1570,Z4088,Z1570,Z1570⟩,Z2241,Z2808⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3231,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1097 70),Z3901,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,Z2387⟩,⟨⟨Z490,Z3380,Z490,Z490⟩,⟨Z1307,Z3969,Z1307,Z1307⟩,(R u70 Z1951 70),Z2482⟩,⟨⟨(R u7 Z688 7),Z3579,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1454 u61 61),Z4036,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2143 u58 58),Z2703⟩,⟨⟨Z900,Z3756,Z900,Z900⟩,⟨Z1619,Z4105,Z1619,Z1619⟩,(R Z2272 u76 76),Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u51 Z913 51),Z3762,(R u51 Z913 51),(R u51 Z913 51)⟩,⟨Z1625,Z4111,Z1625,Z1625⟩,Z2278⟩,⟨⟨(R u7 Z295 7),(R (R Z3236 u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1105,Z3906,Z1105,Z1105⟩,(R Z1798 u115 115),Z2393⟩,⟨⟨Z512,Z3388,Z512,Z512⟩,⟨(R (R Z1319 u89 89) u122 122),Z3974,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1967 7),Z2487⟩,⟨⟨(R u7 Z700 7),Z3591,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1488,Z4041,Z1488,Z1488⟩,(R (R Z2164 u105 105) u122 122),Z2712⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z979,Z3806,Z979,Z979⟩,⟨(R u1 Z1650 1),Z4129,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2330⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3298,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1155 71),Z3922,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1848 u116 116),Z2418⟩,⟨⟨Z548,Z3433,Z548,Z548⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z3990 u32 32),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2002 71),(R u52 Z2553 52)⟩,⟨⟨Z739,Z3641,Z739,Z739⟩,⟨Z1520,Z4059,Z1520,Z1520⟩,(R Z2196 u59 59),Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3104 u116 116) u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1019,Z3860,Z1019,Z1019⟩,⟨Z1707,Z4148,Z1707,Z1707⟩,Z2351⟩,⟨⟨(R u65 Z396 65),Z3315,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1215,Z3940,Z1215,Z1215⟩,Z1884,Z2437⟩,⟨⟨Z613,Z3489,Z613,Z613⟩,⟨(R Z1400 u32 32),Z4008,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2051,(R u51 Z2606 51)⟩,⟨⟨(R u65 Z821 65),Z3696,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1552,Z4076,Z1552,Z1552⟩,Z2230,Z2790⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1065 6),Z3882,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1744,Z2376⟩,⟨⟨Z454,Z3339,Z454,Z454⟩,⟨Z1277,Z3956,Z1277,Z1277⟩,(R u6 Z1921 6),Z2466⟩,⟨⟨(R u70 Z664 70),Z3563,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1431,(R Z4024 u76 76),Z1431,Z1431⟩,Z2117,(R u52 Z2660 52)⟩,⟨⟨Z878,Z3724,Z878,Z878⟩,⟨Z1579,(R Z4093 u32 32),Z1579,Z1579⟩,Z2250,(R u51 Z2817 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2883 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z3778,Z926,Z926⟩,⟨Z1629,Z4115,Z1629,Z1629⟩,Z2287⟩,⟨⟨(R u71 Z301 71),(R u125 Z3241 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1126 7),Z3910,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,Z2398⟩,⟨⟨(R Z521 u76 76),Z3410,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1328,Z3978,Z1328,Z1328⟩,(R u7 Z1974 7),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z706 7),Z3598,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1500,Z4046,Z1500,Z1500⟩,(R Z2169 u122 122),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z994,Z3823,Z994,Z994⟩,⟨(R u1 Z1658 1),Z4133,(R u1 Z1658 1),(R u1 Z1658 1)⟩,Z2334⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3302,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1164,Z3926,Z1164,Z1164⟩,Z1852,Z2422⟩,⟨⟨Z552,Z3441,Z552,Z552⟩,⟨(R (R Z1374 u89 89) u123 123),Z3994,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2011,(R Z2566 u58 58)⟩,⟨⟨(R Z763 u32 32),Z3651,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1526,Z4063,Z1526,Z1526⟩,(R (R Z2217 u105 105) u123 123),Z2768⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3138 121) 125),Z161,Z161⟩,⟨(R Z1028 u5 5),Z3864,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1718,Z4152,Z1718,Z1718⟩,Z2358⟩,⟨⟨Z421,Z3320,Z421,Z421⟩,⟨(R u57 Z1226 57),(R Z3944 u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1892,Z2448⟩,⟨⟨Z633,Z3503,Z633,Z633⟩,⟨Z1405,Z4012,Z1405,Z1405⟩,Z2061,(R u52 (R u51 Z2648 51) 52)⟩,⟨⟨Z845,Z3706,Z845,Z845⟩,⟨Z1562,Z4080,Z1562,Z1562⟩,Z2234,Z2794⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u125 Z3193 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1076 6),Z3886,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1751,Z2380⟩,⟨⟨(R Z469 u76 76),Z3353,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1286,Z3960,Z1286,Z1286⟩,(R u70 Z1938 70),Z2471⟩,⟨⟨(R u70 Z673 70),Z3569,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1439,(R Z4029 u76 76),Z1439,Z1439⟩,Z2124,(R u52 Z2664 52)⟩,⟨⟨Z886,Z3735,Z886,Z886⟩,⟨Z1584,(R Z4098 u32 32),Z1584,Z1584⟩,Z2255,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2893,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z948 u115 115),Z3787,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1636,Z4120,Z1636,Z1636⟩,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3257,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1132,(R Z3914 u32 32),Z1132,Z1132⟩,Z1826,Z2409⟩,⟨⟨Z530,Z3417,Z530,Z530⟩,⟨Z1336,Z3982,Z1336,Z1336⟩,Z1979,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z721 71),Z3610,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1509,(R Z4050 u32 32),Z1509,Z1509⟩,Z2183,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u52 Z3072 52),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1002 u116 116),Z3835,(R Z1002 u116 116),(R Z1002 u116 116)⟩,⟨(R u65 Z1673 65),Z4138,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2339⟩,⟨⟨(R u1 Z376 1),Z3306,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1198,Z3932,Z1198,Z1198⟩,Z1866,Z2429⟩,⟨⟨Z596,Z3469,Z596,Z596⟩,⟨Z1379,Z3998,Z1379,Z1379⟩,Z2025,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z787 u76 76),Z3660,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1531,Z4067,Z1531,Z1531⟩,(R (R Z2222 u105 105) u123 123),Z2779⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 (R u121 Z3148 121) 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1041,Z3874,Z1041,Z1041⟩,⟨Z1725,Z4161,Z1725,Z1725⟩,Z2362⟩,⟨⟨Z431,Z3324,Z431,Z431⟩,⟨(R u57 Z1234 57),Z3948,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1902 u69 69),(R Z2458 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3519,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1412,(R Z4016 u76 76),Z1412,Z1412⟩,(R u57 Z2072 57),(R u52 (R u51 Z2652 51) 52)⟩,⟨⟨Z858,Z3712,Z858,Z858⟩,⟨Z1566,Z4085,Z1566,Z1566⟩,Z2238,Z2804⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3204,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1089 70),Z3898,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1768,Z2384⟩,⟨⟨Z480,Z3375,Z480,Z480⟩,⟨(R Z1293 u58 58),Z3964,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1947 70),Z2475⟩,⟨⟨(R u70 Z679 70),Z3575,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1450 u61 61),Z4033,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2140 u58 58),(R u52 Z2673 52)⟩,⟨⟨Z896,Z3743,Z896,Z896⟩,⟨Z1615,Z4102,Z1615,Z1615⟩,Z2263,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2901,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z966 52),Z3795,(R u52 Z966 52),(R u52 Z966 52)⟩,⟨Z1640,Z4124,Z1640,Z1640⟩,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3294,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1146 71),Z3918,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1836,Z2413⟩,⟨⟨Z537,Z3425,Z537,Z537⟩,⟨(R Z1346 u59 59),Z3986,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1994 71),(R u52 Z2545 52)⟩,⟨⟨(R u71 Z729 71),Z3629,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1513,Z4054,Z1513,Z1513⟩,Z2192,Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1011,Z3841,Z1011,Z1011⟩,⟨Z1695,Z4143,Z1695,Z1695⟩,Z2343⟩,⟨⟨(R u1 Z383 1),Z3310,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1207,Z3936,Z1207,Z1207⟩,Z1879,Z2433⟩,⟨⟨Z607,Z3481,Z607,Z607⟩,⟨Z1389,Z4002,Z1389,Z1389⟩,Z2043,(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨(R u1 Z804 1),Z3670,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1546,Z4072,Z1546,Z1546⟩,Z2226,Z2783⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3158,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1055 u69 69),Z3878,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1733,Z4165,Z1733,Z1733⟩,Z2369⟩,⟨⟨Z440,Z3331,Z440,Z440⟩,⟨Z1271,Z3952,Z1271,Z1271⟩,(R u6 Z1912 6),Z2462⟩,⟨⟨(R u6 Z650 6),Z3531,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1422 u76 76),(R Z4020 u76 76),(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u57 Z2080 57),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨Z868,Z3718,Z868,Z868⟩,⟨Z1571,Z4089,Z1571,Z1571⟩,Z2242,Z2810⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1099 70),Z3902,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,Z2388⟩,⟨⟨Z493,Z3382,Z493,Z493⟩,⟨Z1309,Z3970,Z1309,Z1309⟩,Z1952,Z2483⟩,⟨⟨(R u7 Z691 7),Z3581,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1475 u89 89),Z4037,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2154,Z2704⟩,⟨⟨(R u51 Z902 51),Z3757,(R u51 Z902 51),(R u51 Z902 51)⟩,⟨Z1620,Z4106,Z1620,Z1620⟩,(R Z2273 u76 76),(R Z2853 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u52 Z2860 52),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u51 Z916 51),Z3763,(R u51 Z916 51),(R u51 Z916 51)⟩,⟨Z1626,Z4112,Z1626,Z1626⟩,Z2280⟩,⟨⟨(R u7 Z296 7),(R (R Z3237 u59 59) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1110,Z3907,Z1110,Z1110⟩,Z1799,Z2394⟩,⟨⟨Z513,Z3390,Z513,Z513⟩,⟨(R (R Z1320 u89 89) u122 122),Z3975,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1968 7),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z701 7),Z3593,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1490,Z4043,Z1490,Z1490⟩,(R (R Z2166 u105 105) u122 122),Z2713⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2910 u116 116),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z980,Z3810,Z980,Z980⟩,⟨(R u1 Z1653 1),Z4130,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2331⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3299,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1156 71),Z3923,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1849 u116 116),Z2419⟩,⟨⟨Z549,Z3434,Z549,Z549⟩,⟨(R (R Z1371 u89 89) u123 123),Z3991,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2003 71),(R u52 Z2554 52)⟩,⟨⟨Z746,Z3642,Z746,Z746⟩,⟨Z1522,Z4060,Z1522,Z1522⟩,Z2203,Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,Z3861,Z1022,Z1022⟩,⟨Z1710,Z4149,Z1710,Z1710⟩,Z2353⟩,⟨⟨(R u65 Z399 65),Z3317,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1220 57),Z3941,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1886,Z2439⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1401 u32 32),Z4009,(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2054,(R u51 Z2610 51)⟩,⟨⟨(R u65 Z824 65),Z3697,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1553,(R Z4077 u32 32),Z1553,Z1553⟩,Z2231,Z2791⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3183 u58 58) u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),Z3883,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2377⟩,⟨⟨Z457,Z3341,Z457,Z457⟩,⟨Z1280,Z3957,Z1280,Z1280⟩,(R u6 Z1923 6),Z2468⟩,⟨⟨(R u70 Z667 70),Z3564,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1433,(R Z4025 u76 76),Z1433,Z1433⟩,Z2118,(R u52 Z2661 52)⟩,⟨⟨Z880,Z3727,Z880,Z880⟩,⟨Z1581,(R Z4094 u32 32),Z1581,Z1581⟩,Z2251,(R u51 Z2818 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2887,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z3780,Z929,Z929⟩,⟨Z1630,Z4116,Z1630,Z1630⟩,Z2289⟩,⟨⟨(R u71 Z302 71),Z3247,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1127 7),Z3911,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u52 Z1811 52),Z2399⟩,⟨⟨(R Z522 u76 76),Z3412,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1330,(R Z3979 u76 76),Z1330,Z1330⟩,(R u7 Z1976 7),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z714 71),Z3602,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1502 u32 32),Z4047,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2170,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z999 u116 116),Z3829,(R Z999 u116 116),(R Z999 u116 116)⟩,⟨(R u1 Z1659 1),Z4135,(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2335⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3303,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1176,Z3929,Z1176,Z1176⟩,Z1858,Z2424⟩,⟨⟨Z553,Z3443,Z553,Z553⟩,⟨Z1375,Z3995,Z1375,Z1375⟩,Z2016,Z2586⟩,⟨⟨Z775,Z3653,Z775,Z775⟩,⟨Z1528,(R Z4064 u32 32),Z1528,Z1528⟩,(R (R Z2219 u105 105) u123 123),Z2770⟩⟩,⟨⟨⟨Z164,(R u125 (R u121 Z3142 121) 125),Z164,Z164⟩,⟨Z1031,Z3866,Z1031,Z1031⟩,⟨Z1721,Z4158,Z1721,Z1721⟩,Z2359⟩,⟨⟨Z424,Z3321,Z424,Z424⟩,⟨(R u57 Z1229 57),Z3945,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1895,Z2450⟩,⟨⟨(R u6 Z635 6),Z3505,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1406,Z4013,Z1406,Z1406⟩,Z2063,(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨Z847,Z3707,Z847,Z847⟩,⟨Z1563,Z4081,Z1563,Z1563⟩,Z2235,Z2796⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 Z3194 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1077 6),Z3895,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u51 Z1754 51),Z2381⟩,⟨⟨Z474,Z3359,Z474,Z474⟩,⟨Z1290,Z3961,Z1290,Z1290⟩,(R u70 Z1941 70),Z2472⟩,⟨⟨(R u70 Z674 70),Z3570,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1440,(R Z4030 u76 76),Z1440,Z1440⟩,Z2130,(R u52 Z2665 52)⟩,⟨⟨Z889,Z3737,Z889,Z889⟩,⟨Z1585,(R Z4099 u32 32),Z1585,Z1585⟩,Z2257,(R u51 Z2823 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2895,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z950 u115 115),Z3789,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1637,Z4121,Z1637,Z1637⟩,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z310 71),(R Z3262 u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1139 71),Z3915,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1829,Z2410⟩,⟨⟨Z531,Z3420,Z531,Z531⟩,⟨Z1339,Z3983,Z1339,Z1339⟩,(R u71 Z1988 71),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z723 71),Z3613,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1510,Z4051,Z1510,Z1510⟩,Z2185,Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1003 u116 116),Z3837,(R Z1003 u116 116),(R Z1003 u116 116)⟩,⟨(R u65 Z1679 65),Z4139,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2340⟩,⟨⟨(R u1 Z377 1),Z3307,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1200,Z3933,Z1200,Z1200⟩,Z1869,Z2430⟩,⟨⟨Z599,Z3470,Z599,Z599⟩,⟨Z1383,Z3999,Z1383,Z1383⟩,Z2028,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3661,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1532,Z4068,Z1532,Z1532⟩,Z2223,Z2780⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 (R u121 Z3149 121) 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1043,Z3875,Z1043,Z1043⟩,⟨Z1727,Z4162,Z1727,Z1727⟩,Z2366⟩,⟨⟨Z433,Z3325,Z433,Z433⟩,⟨(R u57 Z1235 57),Z3949,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1903 u69 69),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z644 6),Z3521,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1414,(R Z4017 u76 76),Z1414,Z1414⟩,(R u57 Z2074 57),(R u52 (R u51 Z2653 51) 52)⟩,⟨⟨Z860,Z3713,Z860,Z860⟩,⟨Z1567,Z4086,Z1567,Z1567⟩,Z2239,Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3210 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1093 70),Z3899,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1773,Z2385⟩,⟨⟨Z481,Z3376,Z481,Z481⟩,⟨(R Z1294 u58 58),Z3965,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1949 70),Z2476⟩,⟨⟨Z682,Z3577,Z682,Z682⟩,⟨(R Z1451 u61 61),Z4034,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2141 u58 58),Z2700⟩,⟨⟨Z898,Z3746,Z898,Z898⟩,⟨Z1616,Z4103,Z1616,Z1616⟩,Z2266,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2906 u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z967 52),Z3801,(R u52 Z967 52),(R u52 Z967 52)⟩,⟨(R u1 Z1644 1),Z4125,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R u125 Z2305 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3295,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1148 71),Z3919,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1838,Z2414⟩,⟨⟨Z539,Z3427,Z539,Z539⟩,⟨(R Z1347 u59 59),Z3987,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1997 71),Z2547⟩,⟨⟨(R u71 Z730 71),Z3632,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1514,Z4055,Z1514,Z1514⟩,(R Z2193 u59 59),Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,Z3854,Z1013,Z1013⟩,⟨Z1698,Z4144,Z1698,Z1698⟩,Z2345⟩,⟨⟨(R u1 Z385 1),Z3311,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1210,Z3937,Z1210,Z1210⟩,Z1880,Z2434⟩,⟨⟨Z609,Z3483,Z609,Z609⟩,⟨Z1390,Z4005,Z1390,Z1390⟩,Z2045,(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨(R u1 Z809 1),Z3684,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1547,Z4073,Z1547,Z1547⟩,Z2227,Z2784⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3178,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1056 u69 69),Z3879,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1736,Z4166,Z1736,Z1736⟩,Z2371⟩,⟨⟨Z442,Z3333,Z442,Z442⟩,⟨Z1272,(R Z3953 u32 32),Z1272,Z1272⟩,(R u6 Z1914 6),Z2463⟩,⟨⟨(R u6 Z651 6),Z3534,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1426 u76 76),(R Z4021 u76 76),(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u57 Z2081 57),(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨Z873,Z3719,Z873,Z873⟩,⟨Z1572,(R Z4090 u32 32),Z1572,Z1572⟩,Z2243,(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1100 70),(R Z3903 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1795 u115 115),Z2389⟩,⟨⟨Z495,Z3384,Z495,Z495⟩,⟨Z1312,Z3971,Z1312,Z1312⟩,Z1958,Z2484⟩,⟨⟨(R u7 Z694 7),Z3582,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1481,Z4038,Z1481,Z1481⟩,Z2156,Z2706⟩,⟨⟨Z903,Z3758,Z903,Z903⟩,⟨Z1621,Z4108,Z1621,Z1621⟩,(R Z2274 u76 76),(R Z2854 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,Z3775,Z919,Z919⟩,⟨Z1627,Z4113,Z1627,Z1627⟩,Z2281⟩,⟨⟨(R u7 Z297 7),(R u125 Z3239 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1122 7),Z3908,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1800,Z2395⟩,⟨⟨Z516,Z3403,Z516,Z516⟩,⟨(R Z1321 u122 122),Z3976,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1971 7),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z703 7),Z3595,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1491,Z4044,Z1491,Z1491⟩,(R (R Z2167 u105 105) u122 122),(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z35,(R Z2911 u116 116),Z35,Z35⟩,⟨Z988,Z3816,Z988,Z988⟩,⟨(R u1 Z1655 1),Z4131,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2332⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3300,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1158,Z3924,Z1158,Z1158⟩,(R Z1850 u116 116),Z2420⟩,⟨⟨Z550,Z3437,Z550,Z550⟩,⟨(R (R Z1372 u89 89) u123 123),Z3992,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z2004 71),(R u52 Z2557 52)⟩,⟨⟨Z752,Z3644,Z752,Z752⟩,⟨Z1523,Z4061,Z1523,Z1523⟩,Z2205,Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),Z3862,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1715,Z4150,Z1715,Z1715⟩,Z2356⟩,⟨⟨(R u65 Z405 65),Z3318,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1223 57),Z3942,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1889,Z2440⟩,⟨⟨(R Z628 u69 69),Z3495,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1402,Z4010,Z1402,Z1402⟩,Z2059,(R u51 Z2613 51)⟩,⟨⟨(R u65 Z830 65),Z3701,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1555 u32 32),Z4078,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2232,Z2792⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 Z3186 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z3884,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1747,Z2378⟩,⟨⟨Z466,Z3351,Z466,Z466⟩,⟨Z1281,Z3958,Z1281,Z1281⟩,(R u6 Z1924 6),Z2469⟩,⟨⟨(R u70 Z668 70),Z3566,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1434,(R Z4027 u76 76),Z1434,Z1434⟩,Z2121,(R u52 Z2662 52)⟩,⟨⟨Z882,Z3729,Z882,Z882⟩,⟨Z1582,(R Z4095 u32 32),Z1582,Z1582⟩,Z2252,(R u51 Z2819 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2888,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z3784,Z935,Z935⟩,⟨Z1634,Z4118,Z1634,Z1634⟩,Z2291⟩,⟨⟨(R u71 Z303 71),(R u125 Z3251 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1129 7),Z3912,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1812,Z2401⟩,⟨⟨(R Z524 u76 76),Z3413,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1333,(R Z3980 u76 76),Z1333,Z1333⟩,(R u7 Z1977 7),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z717 71),Z3603,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1505 u32 32),Z4048,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2177,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1000 u116 116),Z3830,(R Z1000 u116 116),(R Z1000 u116 116)⟩,⟨Z1661,Z4136,Z1661,Z1661⟩,Z2336⟩,⟨⟨(R u1 Z370 1),Z3304,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1194,Z3930,Z1194,Z1194⟩,Z1860,Z2425⟩,⟨⟨Z580,Z3445,Z580,Z580⟩,⟨Z1377,Z3996,Z1377,Z1377⟩,Z2019,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z781,Z3654,Z781,Z781⟩,⟨Z1529,Z4065,Z1529,Z1529⟩,(R (R Z2220 u105 105) u123 123),Z2771⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u125 (R u121 Z3143 121) 125),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1032,Z3868,Z1032,Z1032⟩,⟨Z1722,Z4159,Z1722,Z1722⟩,Z2360⟩,⟨⟨Z425,Z3322,Z425,Z425⟩,⟨(R u57 Z1231 57),Z3946,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),(R Z2456 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3512,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1408,Z4014,Z1408,Z1408⟩,(R u57 Z2067 57),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨Z854,Z3708,Z854,Z854⟩,⟨Z1564,Z4082,Z1564,Z1564⟩,Z2236,Z2797⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3198,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1079,Z3896,Z1079,Z1079⟩,(R u51 Z1760 51),Z2382⟩,⟨⟨Z477,Z3372,Z477,Z477⟩,⟨(R Z1291 u58 58),Z3962,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1944 70),Z2473⟩,⟨⟨(R u70 Z676 70),Z3572,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1442,(R Z4031 u76 76),Z1442,Z1442⟩,Z2135,(R u52 Z2666 52)⟩,⟨⟨Z892,Z3739,Z892,Z892⟩,⟨Z1586,(R Z4100 u32 32),Z1586,Z1586⟩,Z2260,(R u51 Z2824 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2899,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z3792,Z951,Z951⟩,⟨Z1638,Z4122,Z1638,Z1638⟩,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3291,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1142 71),Z3916,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1830,Z2411⟩,⟨⟨Z533,Z3422,Z533,Z533⟩,⟨(R Z1344 u59 59),Z3984,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1991 71),Z2541⟩,⟨⟨(R u71 Z726 71),Z3620,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1511,Z4052,Z1511,Z1511⟩,Z2188,Z2754⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3097,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,Z3839,Z1004,Z1004⟩,⟨(R (R Z1687 u105 105) u113 113),Z4140,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2341⟩,⟨⟨(R u1 Z379 1),Z3308,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1202,Z3934,Z1202,Z1202⟩,(R Z1874 u5 5),Z2431⟩,⟨⟨(R Z601 u5 5),Z3472,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1384,Z4000,Z1384,Z1384⟩,Z2034,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u1 Z798 1),Z3663,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1534,Z4069,Z1534,Z1534⟩,Z2224,Z2781⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z3876,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1730,Z4163,Z1730,Z1730⟩,Z2367⟩,⟨⟨Z434,Z3327,Z434,Z434⟩,⟨Z1269,Z3950,Z1269,Z1269⟩,Z1905,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z647 6),Z3522,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1416,(R Z4018 u76 76),Z1416,Z1416⟩,(R u57 Z2076 57),(R u52 (R u51 Z2654 51) 52)⟩,⟨⟨Z863,Z3715,Z863,Z863⟩,⟨Z1569,Z4087,Z1569,Z1569⟩,Z2240,(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3211,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1095 70),Z3900,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1774,Z2386⟩,⟨⟨Z484,Z3378,Z484,Z484⟩,⟨(R Z1295 u58 58),Z3966,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1950 70),Z2479⟩,⟨⟨Z686,Z3578,Z686,Z686⟩,⟨(R Z1453 u61 61),(R Z4035 u32 32),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2142 u58 58),Z2701⟩,⟨⟨Z899,Z3749,Z899,Z899⟩,⟨Z1617,Z4104,Z1617,Z1617⟩,(R Z2271 u76 76),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2907 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,Z3803,Z972,Z972⟩,⟨(R u1 Z1647 1),Z4127,(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R Z2324 u105 105)⟩,⟨⟨Z315,Z3296,Z315,Z315⟩,⟨(R u71 Z1152 71),Z3920,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1846 u116 116),Z2415⟩,⟨⟨Z540,Z3430,Z540,Z540⟩,⟨(R Z1348 u59 59),Z3988,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1999 71),Z2548⟩,⟨⟨(R u71 Z732 71),Z3633,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1518,Z4056,Z1518,Z1518⟩,(R Z2194 u59 59),Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1015,Z3858,Z1015,Z1015⟩,⟨Z1701,Z4145,Z1701,Z1701⟩,Z2346⟩,⟨⟨(R u1 Z386 1),Z3313,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1212,Z3938,Z1212,Z1212⟩,Z1881,Z2435⟩,⟨⟨Z610,Z3486,Z610,Z610⟩,⟨Z1391,Z4006,Z1391,Z1391⟩,Z2048,(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨(R u1 Z811 1),Z3689,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1549,Z4074,Z1549,Z1549⟩,Z2228,Z2785⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1057,Z3880,Z1057,Z1057⟩,⟨Z1741,Z4167,Z1741,Z1741⟩,Z2372⟩,⟨⟨Z443,Z3335,Z443,Z443⟩,⟨Z1274,(R Z3954 u32 32),Z1274,Z1274⟩,(R u6 Z1915 6),Z2464⟩,⟨⟨(R u6 Z653 6),Z3539,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1428,(R Z4022 u76 76),Z1428,Z1428⟩,(R u57 Z2083 57),(R u52 Z2658 52)⟩,⟨⟨Z875,Z3721,Z875,Z875⟩,⟨Z1573,(R Z4091 u32 32),Z1573,Z1573⟩,Z2245,Z2814⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1102 70),(R Z3904 u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1796 u115 115),Z2390⟩,⟨⟨Z496,Z3385,Z496,Z496⟩,⟨(R (R Z1317 u89 89) u122 122),Z3972,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1962 7),Z2485⟩,⟨⟨(R u7 Z695 7),Z3586,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1486,Z4039,Z1486,Z1486⟩,Z2158,Z2707⟩,⟨⟨(R u51 Z905 51),Z3759,(R u51 Z905 51),(R u51 Z905 51)⟩,⟨Z1622,Z4109,Z1622,Z1622⟩,(R Z2275 u76 76),(R Z2855 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
