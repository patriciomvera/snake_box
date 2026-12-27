import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2179086 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 106115288719513) (lf 17114587351) (lf 3408231)) (node (lf 12550643867) (lf 1564735) (lf 62129454227497) (lf 105565330604086)) (node (lf 100616656707747) (lf 118211393151171) (lf 140203907735783) (lf 138554169589866)) (node (lf 132503030849705) (lf 972894631594852500) (lf 17114710206) (lf 132503030849705))) (node (node (lf 1695919) (lf 33539064487979) (lf 122060556337312) (lf 3187075)) (node (lf 8117414157133615939732) (lf 140200686117023) (lf 109412288176133265261609002) (lf 128655343566906)) (node (lf 6789194545579406164104) (lf 6241755205) (lf 9372026984762097385646) (lf 6789194545579406164104)) (node (lf 12148170899) (lf 66526426882073) (lf 3219847) (lf 12148170899))) (node (node (lf 10182981046451145187346) (lf 68723839311931) (lf 8634112179769926238370) (lf 117657945423896)) (node (lf 12953329817) (lf 106115691389089) (lf 68726792429645) (lf 1867876)) (node (lf 1053937981860438178) (lf 14966989007) (lf 1085497268139327664) (lf 1053937981860438178)) (node (lf 846777897163571348) (lf 122060556353690) (lf 3391797) (lf 846777897163571348))) (node (node (lf 819742003801809042) (lf 139100906021045) (lf 13208364209916567371846) (lf 131952670539816)) (node (lf 99517413499043) (lf 14161633475) (lf 139104127590573) (lf 126458199326806)) (node (lf 4228243495) (lf 14430150867) (lf 8389615723) (lf 4228243495)) (node (lf 855784546461073558) (lf 14832803997) (lf 3375445) (lf 855784546461073558)))) (node (node (node (lf 13020446866) (lf 106115288703145) (lf 14967087321) (lf 3441003)) (node (lf 1286173) (lf 34638576148527) (lf 132506789404841) (lf 125356540198966)) (node (lf 127005338427555) (lf 117661570228418) (lf 140203907735727) (lf 139654083887216)) (node (lf 132504104607913) (lf 12617996333166656897046) (lf 8523849849) (lf 132504104607913))) (node (node (lf 12013707411) (lf 103916399648923) (lf 6913040483) (lf 3473789)) (node (lf 12819112095) (lf 140200551866527) (lf 131407411962027) (lf 1572928)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 132507192107217) (lf 8560118009301034107016)) (node (lf 12550824099) (lf 136903762043033) (lf 3547567) (lf 12550824099))) (node (node (lf 117110136316053) (lf 35738221977645) (lf 13134550210374361710628) (lf 131951596797976)) (node (lf 11476967587) (lf 7121298999747529801888) (lf 132507057873069) (lf 2031736)) (node (lf 11879686315) (lf 16040714443) (lf 1859763) (lf 11879686315)) (node (lf 1499191) (lf 1810525) (lf 3522869) (lf 1499191))) (node (node (lf 963870386419851410) (lf 106115557138589) (lf 131407277777063) (lf 102266661453876)) (node (lf 125906229469349) (lf 55531042086981) (lf 9298240007368015970476) (lf 138552827412566)) (node (lf 12819243183) (lf 1728707) (lf 8255266875) (lf 12819243183)) (node (lf 31339772813337) (lf 139103053717661) (lf 3359063) (lf 31339772813337)))) (node (node (node (lf 147339658756124) (lf 136901614280857) (lf 14967054497) (lf 3359091)) (node (lf 12684861595) (lf 106115691405495) (lf 136904835899561) (lf 138550679928886)) (node (lf 1035923583082487970) (lf 1663051) (lf 140203773485263) (lf 1035923583082487970)) (node (lf 3959857203) (lf 999917878962176198) (lf 8523817025) (lf 3959857203))) (node (node (lf 12013756563) (lf 102816351084699) (lf 15772459235) (lf 3441023)) (node (lf 14966579355) (lf 9371810785588751548590) (lf 1071986469458493610) (lf 126456722931776)) (node (lf 129204361732267) (lf 15906480325) (lf 132507191877809) (lf 129204361732267)) (node (lf 11363464596172608782372) (lf 16711884953) (lf 3260685) (lf 11363464596172608782372))) (node (node (lf 954862087250813074) (lf 68723570810909) (lf 130307766132933) (lf 98967321215016)) (node (lf 12013854883) (lf 869299194036617376) (lf 139104127639757) (lf 125358553464916)) (node (lf 11879686309) (lf 8781650092566125297862) (lf 1693419987324829752) (lf 11879686309)) (node (lf 11437233557518980268054) (lf 2072797) (lf 3473719) (lf 11437233557518980268054))) (node (node (lf 101715631349909) (lf 139100905971885) (lf 1044962122311188646) (lf 117659824472116)) (node (lf 1026919682362613922) (lf 125908377247941) (lf 62129856929895) (lf 131956697071716)) (node (lf 16040452267) (lf 12544200349672429731908) (lf 16980476124) (lf 16040452267)) (node (lf 31339772715033) (lf 1827031) (lf 3277149) (lf 31339772715033)))) (node (node (node (lf 13691617436) (lf 136901614182553) (lf 14564335777) (lf 3506547)) (node (lf 14832378013) (lf 106115691372719) (lf 1117020816129425576) (lf 116560715481146)) (node (lf 89464347826477860678582308) (lf 13893198019) (lf 9372026984762366017742) (lf 89464347826477860678582308)) (node (lf 3959840787) (lf 999917328870719638) (lf 8389533761) (lf 3959840787))) (node (node (lf 29138736029715) (lf 846779546229620890) (lf 15504007363) (lf 102264782405656)) (node (lf 8191210140627843104918) (lf 9371806279240076607646) (lf 62129722712165) (lf 138551351017536)) (node (lf 129204361715875) (lf 7449731143) (lf 1085498367919587536) (lf 129204361715875)) (node (lf 101716973740197) (lf 14967005339) (lf 3408153) (lf 101716973740197))) (node (node (lf 47830836387863) (lf 106115557187741) (lf 1044961022799544484) (lf 116559507521576)) (node (lf 29140078370853) (lf 15235326147) (lf 132507057823917) (lf 136353669906516)) (node (lf 15906218149) (lf 1728595) (lf 16711876792) (lf 15906218149)) (node (lf 105015777091735) (lf 14832803997) (lf 3440955) (lf 105015777091735))) (node (node (lf 7969822190145161560200) (lf 9298023808194401697948) (lf 62129454243941) (lf 131953475846196)) (node (lf 56627600613411) (lf 1026937276964839618) (lf 132507192090855) (lf 131956831289446)) (node (lf 8781505959783715651750) (lf 119311307415701) (lf 139104060407996) (lf 8781505959783715651750)) (node (lf 35737953542169) (lf 17114587351) (lf 3424613) (lf 35737953542169))))) (node (node (node (node (lf 1335443) (lf 136902151184567) (lf 17114587343) (lf 3424615)) (node (lf 12550660251) (lf 35738356244535) (lf 132506789404901) (lf 1490998)) (node (lf 127004935774371) (lf 127007486173379) (lf 132507192058063) (lf 139653681234026)) (node (lf 132504104607919) (lf 990909030104334484) (lf 17114579134) (lf 132504104607919))) (node (node (lf 13825851550) (lf 94905178124558541550665770) (lf 122060287901856) (lf 3219847)) (node (lf 4228112407) (lf 105015911309487) (lf 131407546245323) (lf 131953878499386)) (node (lf 8560081976655523119240) (lf 13758980293) (lf 9372022478413690945710) (lf 8560081976655523119240)) (node (lf 12550856883) (lf 66526426865689) (lf 3260675) (lf 12550856883))) (node (node (lf 117108525670547) (lf 33539064504365) (lf 1876069) (lf 125354526933016)) (node (lf 864779649745649816) (lf 106115691323553) (lf 132507057873125) (lf 1884262)) (node (lf 1053944579064430763) (lf 16040730831) (lf 811091) (lf 1053944579064430763)) (node (lf 828761849185206420) (lf 122060556288154) (lf 3424565) (lf 828761849185206420))) (node (node (lf 963857191877664914) (lf 139100906021037) (lf 13208364209916567371814) (lf 138549740404776)) (node (lf 125906229436579) (lf 8338874188302428700867) (lf 9298240007368016167116) (lf 128657222615126)) (node (lf 7449468967) (lf 1745107) (lf 8389615675) (lf 7449468967)) (node (lf 1515577) (lf 16980353229) (lf 3391829) (lf 1515577)))) (node (node (node (lf 17717067785) (lf 106115288703129) (lf 14967087313) (lf 3457387)) (node (lf 4093878293) (lf 34638576148511) (lf 136904835915945) (lf 126456051843126)) (node (lf 127005875298467) (lf 126457663250626) (lf 140203773485287) (lf 138555109113976)) (node (lf 864788446912544936) (lf 12617969311018801217558) (lf 8523849841) (lf 864788446912544936))) (node (node (lf 14161191059) (lf 103916399583387) (lf 7181475939) (lf 3359103)) (node (lf 14966595743) (lf 140200551833775) (lf 129207851638955) (lf 116561118134336)) (node (lf 1400875) (lf 14832771277) (lf 132507192107185) (lf 1400875)) (node (lf 12550824083) (lf 16711885013) (lf 3178761) (lf 12550824083))) (node (node (lf 117110136348821) (lf 35738221977629) (lf 128108474425541) (lf 136349643374616)) (node (lf 12013838499) (lf 869299194305118384) (lf 139104127639781) (lf 2064508)) (node (lf 11611234469) (lf 14966972615) (lf 1728691) (lf 11611234469)) (node (lf 34638307680279) (lf 1567320846287601692) (lf 3359031) (lf 34638307680279))) (node (node (lf 84628054252200188107210772) (lf 139101174472885) (lf 128108608413863) (lf 105565196386356)) (node (lf 125906229502117) (lf 117111747289283) (lf 9298226494919463764140) (lf 139652339056726)) (node (lf 16040468655) (lf 1728659) (lf 2072701) (lf 16040468655)) (node (lf 66524279136309) (lf 1826911) (lf 3408215) (lf 66524279136309)))) (node (node (node (lf 1417373) (lf 106115288604825) (lf 14966988961) (lf 3391859)) (node (lf 14832345243) (lf 106115691405487) (lf 136905372803241) (lf 139650191573046)) (node (lf 1035927981128999074) (lf 13893214411) (lf 140203773485231) (lf 1035927981128999074)) (node (lf 3557187619) (lf 999917878962176150) (lf 8523751489) (lf 3557187619))) (node (node (lf 14161240211) (lf 855787295844221098) (lf 15369789635) (lf 92369177608216)) (node (lf 12819095703) (lf 9371810785588751548574) (lf 1062978719843958954) (lf 128655746220096)) (node (lf 102815948431523) (lf 15906611405) (lf 132507057856721) (lf 102815948431523)) (node (lf 11363464596172608782356) (lf 1117012018962530456) (lf 3162383) (lf 11363464596172608782356))) (node (node (lf 954862087519248530) (lf 95509714830349899919622172) (lf 128108474179749) (lf 100066832859176)) (node (lf 8338730055520019054755) (lf 869298094524989600) (lf 139104127639725) (lf 126458065109076)) (node (lf 12685025453) (lf 16174948559) (lf 136904835801273) (lf 12685025453)) (node (lf 11437260579666835849238) (lf 1810589) (lf 3506487) (lf 11437260579666835849238))) (node (node (lf 119307280490633) (lf 139100905971869) (lf 1071984270166769830) (lf 125356405981236)) (node (lf 1026919682631049378) (lf 116561924366530) (lf 69826572574827) (lf 138553766936676)) (node (lf 12819226791) (lf 12544200349672429731860) (lf 16980476092) (lf 12819226791)) (node (lf 66524279136297) (lf 1827023) (lf 3514795) (lf 66524279136297)))) (node (node (node (lf 148439304618014) (lf 7084382990303170461848) (lf 122060556402896) (lf 3539315)) (node (lf 12684861589) (lf 106115691372703) (lf 1117024664621465768) (lf 117660227125306)) (node (lf 101716168335525) (lf 15772278987) (lf 9372026984762366017710) (lf 101716168335525)) (node (lf 12282405043) (lf 1777753) (lf 8121098305) (lf 12282405043))) (node (node (lf 46732801122323) (lf 855786745484361882) (lf 15504007331) (lf 105563317338136)) (node (lf 1318945) (lf 1581121) (lf 68727060930667) (lf 139650862661696)) (node (lf 129205167055019) (lf 7449862223) (lf 1085498367919587504) (lf 129205167055019)) (node (lf 103916265447573) (lf 14966939803) (lf 3490073) (lf 103916265447573))) (node (node (lf 47832447000599) (lf 139101174472891) (lf 1062975421309026468) (lf 117659019165736)) (node (lf 55528894308389) (lf 13624729795) (lf 139104396091597) (lf 138552693194836)) (node (lf 15906349229) (lf 5839167571) (lf 136904768684216) (lf 15906349229)) (node (lf 855785096552530086) (lf 16980353229) (lf 3522875) (lf 855785096552530086))) (node (node (lf 1269787) (lf 9298023808194401632412) (lf 57731273498665) (lf 138550545711156)) (node (lf 56628003282983) (lf 125358554316997) (lf 140203907735787) (lf 138553901154406)) (node (lf 106114751783085) (lf 121510330671253) (lf 2089087) (lf 106114751783085)) (node (lf 31339638497305) (lf 17114587343) (lf 3457381) (lf 31339638497305))))) (node (node (node (node (lf 1597587) (lf 136901614297257) (lf 17114587295) (lf 3457383)) (node (lf 12550627475) (lf 69823350956091) (lf 136904835916005) (lf 116560447045686)) (node (lf 127005875314855) (lf 127008023044291) (lf 132507192058031) (lf 136355548954736)) (node (lf 106114751766697) (lf 1761367) (lf 140203706269886) (lf 106114751766697))) (node (node (lf 10134659219) (lf 94905178124558541550665754) (lf 120960776274080) (lf 3416479)) (node (lf 10805829787) (lf 140200551866551) (lf 131407546245291) (lf 138550948364346)) (node (lf 8560118005452542083208) (lf 14832738507) (lf 1974385) (lf 8560118005452542083208)) (node (lf 12282388643) (lf 136903762043093) (lf 3416479) (lf 12282388643))) (node (node (lf 117110136283283) (lf 33539064504349) (lf 13134568226422340206660) (lf 126454038577176)) (node (lf 2885984291) (lf 106115557171377) (lf 139104396091627) (lf 1917034)) (node (lf 1053944579064422562) (lf 13893198023) (lf 1666398938913718322) (lf 1053944579064422562)) (node (lf 846776247694688404) (lf 120960373571738) (lf 3473717) (lf 846776247694688404))) (node (node (lf 963870386017198226) (lf 139100906021021) (lf 13208337187768711561254) (lf 139649252048936)) (node (lf 99517413531813) (lf 1613893) (lf 9298240007368016167084) (lf 131955757547606)) (node (lf 11879702699) (lf 14295916739) (lf 8523833451) (lf 11879702699)) (node (lf 35737953558581) (lf 16980353181) (lf 3424597) (lf 35737953558581)))) (node (node (node (lf 1245321) (lf 136902151184565) (lf 14967087265) (lf 3285391)) (node (lf 10805813403) (lf 69823216705591) (lf 136905372803301) (lf 128655075131446)) (node (lf 127005875364007) (lf 126458200121538) (lf 131407411994831) (lf 139654620758136)) (node (lf 1466419) (lf 122610110881991) (lf 8523849793) (lf 1466419))) (node (node (lf 10403111059) (lf 105015911276699) (lf 7181492323) (lf 3383707)) (node (lf 10671579287) (lf 140200551833759) (lf 1071986469458690250) (lf 117660629778496)) (node (lf 58827831894059) (lf 15906513101) (lf 132507192074449) (lf 58827831894059)) (node (lf 6863008549520194945170) (lf 14564368537) (lf 3178765) (lf 6863008549520194945170))) (node (node (lf 810733705035423890) (lf 68723839311925) (lf 128108474425509) (lf 138548666662936)) (node (lf 15235063971) (lf 869299194305118368) (lf 130307900350669) (lf 2080894)) (node (lf 12684992683) (lf 16040714439) (lf 15168323762) (lf 12684992683)) (node (lf 11437260579666835947558) (lf 1810645) (lf 3408183) (lf 11437260579666835947558))) (node (node (lf 84628054252196339615170568) (lf 139101174472877) (lf 1071984270166999238) (lf 1474612)) (node (lf 810742502202319010) (lf 125907840311491) (lf 9298240007367613317292) (lf 126459138850916)) (node (lf 11745452199) (lf 1744981) (lf 8389369917) (lf 11745452199)) (node (lf 35737953558569) (lf 69825364418639) (lf 3424599) (lf 35737953558569)))) (node (node (node (lf 1679517) (lf 136902151184553) (lf 14832836817) (lf 3424627)) (node (lf 10805813397) (lf 106115691405471) (lf 1117024664621465828) (lf 105565599039546)) (node (lf 1035927981531660455) (lf 13758980291) (lf 140203773452495) (lf 1035927981531660455)) (node (lf 3557187603) (lf 972895731106496662) (lf 8389599345) (lf 3557187603))) (node (node (lf 7748434236364146507923) (lf 855787295844221082) (lf 15369789603) (lf 98966247473176)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 1071985919098699946) (lf 131954281152576)) (node (lf 129205167038635) (lf 8707854109071898132676) (lf 132507057660081) (lf 129205167038635)) (node (lf 11363446580124630417428) (lf 14967087307) (lf 3211535) (lf 11363446580124630417428))) (node (node (lf 954862087519273109) (lf 106115557187765) (lf 1062977070778040516) (lf 105564391079976)) (node (lf 1351717) (lf 13356277955) (lf 139104396091621) (lf 128657088397396)) (node (lf 15906250925) (lf 16174948557) (lf 16712007896) (lf 15906250925)) (node (lf 11437260579116744491030) (lf 14832804045) (lf 3522871) (lf 11437260579116744491030))) (node (node (lf 119309428007061) (lf 7084401006900703232156) (lf 1071983720075411622) (lf 126455917625396)) (node (lf 1026919682631073957) (lf 125358017388738) (lf 69826572574823) (lf 139653278580836)) (node (lf 16040452263) (lf 12544182333624451366932) (lf 16980345020) (lf 16040452263)) (node (lf 66524279136281) (lf 2089183) (lf 3375461) (lf 66524279136281)))) (node (node (node (lf 1433759) (lf 9150418326558640242840) (lf 999920078052524192) (lf 3408249)) (node (lf 14832345237) (lf 140200686117047) (lf 1925227) (lf 125356808634426)) (node (lf 101716705222823) (lf 15772246211) (lf 8855513644349823500462) (lf 101716705222823)) (node (lf 12550840499) (lf 66526426882133) (lf 3162371) (lf 12550840499))) (node (node (lf 29139004497941) (lf 1548349) (lf 15772442819) (lf 1245208)) (node (lf 12953329823) (lf 35738356260913) (lf 68726792478821) (lf 1736788)) (node (lf 129205167022243) (lf 14027448523) (lf 1085498367919390896) (lf 129205167022243)) (node (lf 101716973625493) (lf 14161633435) (lf 3522857) (lf 101716973625493))) (node (node (lf 100615582834835) (lf 103916399665325) (lf 1062977070777794724) (lf 125355600674856)) (node (lf 99517145063587) (lf 14161600707) (lf 139104396091565) (lf 139652204838996)) (node (lf 8707709976289488486564) (lf 5839151171) (lf 136904768684216) (lf 8707709976289488486564)) (node (lf 855785096552530070) (lf 16980353181) (lf 3178813) (lf 855785096552530070))) (node (node (lf 10671595675) (lf 9298010295745849426076) (lf 66528037642343) (lf 139650057355316)) (node (lf 56628540153895) (lf 1630279) (lf 132507192090831) (lf 139653412798566)) (node (lf 132503030849709) (lf 990910679573217476) (lf 14093884496544365527102) (lf 132503030849709)) (node (lf 106115288719541) (lf 17114587295) (lf 3539301) (lf 106115288719541))))) (node (node (node (node (lf 1597603) (lf 136901614297241) (lf 140202699579599) (lf 3359083)) (node (lf 837756402579759250) (lf 69823350956087) (lf 136905372803303) (lf 117659958689846)) (node (lf 100617059360931) (lf 127008023109831) (lf 140203907735759) (lf 138554572243056)) (node (lf 132504104607917) (lf 12617996333166656897094) (lf 140203706269886) (lf 132504104607917))) (node (node (lf 10403094675) (lf 105016045559963) (lf 1859683) (lf 3441021)) (node (lf 10805829783) (lf 140200551866543) (lf 130307900137643) (lf 139650460008506)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 132507192107241) (lf 8560118009301034123400)) (node (lf 12282388627) (lf 16711885015) (lf 3482023) (lf 12282388627))) (node (node (lf 117108525703317) (lf 68723570860085) (lf 13134568226422340206628) (lf 128653061865496)) (node (lf 11208532131) (lf 106115288670369) (lf 132507057873101) (lf 1966192)) (node (lf 4094042157) (lf 14966972619) (lf 1859795) (lf 4094042157)) (node (lf 846777897163456660) (lf 122059885199514) (lf 3506485) (lf 846777897163456660))) (node (node (lf 963870386419859607) (lf 106115557138605) (lf 128108608643239) (lf 100067638165556)) (node (lf 125905692598437) (lf 55531042021443) (lf 8855504637150434525356) (lf 136353804124246)) (node (lf 11879702695) (lf 1761491) (lf 8523833403) (lf 11879702695)) (node (lf 31339772813353) (lf 139103053717709) (lf 3490133) (lf 31339772813353)))) (node (node (node (lf 1376393) (lf 136901614280873) (lf 14967054545) (lf 3482023)) (node (lf 10537361557) (lf 69823216672799) (lf 132506789388457) (lf 131953610063926)) (node (lf 819750800968704162) (lf 126458200178887) (lf 131407411994799) (lf 139654889193596)) (node (lf 3691421747) (lf 122609976631447) (lf 8523817073) (lf 3691421747))) (node (node (lf 14161207443) (lf 105015911211163) (lf 15504023779) (lf 3408255)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 1071986469458690218) (lf 125357211287616)) (node (lf 102816082665643) (lf 14832738501) (lf 132507192074417) (lf 102816082665643)) (node (lf 1482805) (lf 136903762026649) (lf 3195149) (lf 1482805))) (node (node (lf 954848893111279762) (lf 68723570810925) (lf 130307497681093) (lf 139648178307096)) (node (lf 11476983971) (lf 869299194305052832) (lf 130307900350637) (lf 117661971955796)) (node (lf 15906218155) (lf 16040845519) (lf 2039929) (lf 15906218155)) (node (lf 11437260579666835947542) (lf 1810637) (lf 3424567) (lf 11437260579666835947542))) (node (node (lf 101715631349911) (lf 139101174472861) (lf 1071984270166999206) (lf 116560312827956)) (node (lf 1026915284316102818) (lf 125908377182403) (lf 1957999) (lf 128658162139236)) (node (lf 12819226795) (lf 46734814781461) (lf 14020088513050138345532) (lf 12819226795)) (node (lf 35737953558553) (lf 69825364418591) (lf 3490135) (lf 35737953558553)))) (node (node (node (lf 1679533) (lf 136902151184537) (lf 14832836769) (lf 3473779)) (node (lf 12684894365) (lf 140200686117051) (lf 1080992019110461608) (lf 1523770)) (node (lf 1035927981531652258) (lf 15772262603) (lf 140203773452463) (lf 1035927981531652258)) (node (lf 3959873587) (lf 999917878962077846) (lf 8389599297) (lf 3959873587))) (node (node (lf 1220629) (lf 855787295844155546) (lf 15772475619) (lf 100065759117336)) (node (lf 14966841503) (lf 9371810785588483047582) (lf 1941613) (lf 136352327729216)) (node (lf 102816082649251) (lf 6375989319) (lf 132506789224625) (lf 102816082649251)) (node (lf 11363464596172608667668) (lf 14967005387) (lf 3277077) (lf 11363464596172608667668))) (node (node (lf 30238650343447) (lf 106115557187757) (lf 1062977070778040484) (lf 1376296)) (node (lf 55528894275619) (lf 13624713411) (lf 132507057823949) (lf 131955623329876)) (node (lf 12684992677) (lf 131955422773452) (lf 16712007864) (lf 12684992677)) (node (lf 105015777091751) (lf 16980353237) (lf 3391803) (lf 105015777091751))) (node (node (lf 7969822190145161576584) (lf 9298023808194401697964) (lf 1908841) (lf 128654940913716)) (node (lf 1368103) (lf 125358554259650) (lf 69826438324327) (lf 128658296356966)) (node (lf 16040583343) (lf 12544200348022960848916) (lf 139104060407996) (lf 16040583343)) (node (lf 35737953542185) (lf 1826975) (lf 3391845) (lf 35737953542185)))) (node (node (node (lf 1695903) (lf 1531963) (lf 122060556402848) (lf 3449251)) (node (lf 14832607389) (lf 140200686117039) (lf 109412288176133265261609034) (lf 126456320278586)) (node (lf 101716705222821) (lf 1053955576194228418) (lf 9372026984762365821102) (lf 101716705222821)) (node (lf 12148170915) (lf 48934106603545) (lf 3195139) (lf 12148170915))) (node (node (lf 46732801155093) (lf 35738222026805) (lf 15772442787) (lf 116558433779736)) (node (lf 12953329821) (lf 106115691421881) (lf 68727060930661) (lf 1753174)) (node (lf 837765199746654370) (lf 14027448519) (lf 1085498367650955440) (lf 837765199746654370)) (node (lf 846777897163571364) (lf 122060556353738) (lf 3375413) (lf 846777897163571364))) (node (node (lf 118209782161559) (lf 103916399665309) (lf 1892455) (lf 128654135607336)) (node (lf 125905424130211) (lf 15235342531) (lf 139104127590605) (lf 125358687682646)) (node (lf 7449485359) (lf 5839151123) (lf 8523849851) (lf 7449485359)) (node (lf 828762948696850582) (lf 14832804045) (lf 3547567) (lf 828762948696850582))) (node (node (lf 10537361555) (lf 9298023808193998979228) (lf 62129454243881) (lf 102266795671606)) (node (lf 96218610196643) (lf 56630687948871) (lf 132507192090799) (lf 131957099724906)) (node (lf 106114751783081) (lf 990910679573217428) (lf 17114710238) (lf 106114751783081)) (node (lf 136901614297269) (lf 14967038159) (lf 3359079) (lf 136901614297269))))))
set_option maxRecDepth 524288 in
private def p2179086 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a823e2c42d0f8920e6142828d0d0120d641a8703097a1bd241bc0b1010d20d638188310de920ce3fb84bd088920c62158444897712ec37f84bd0de11f0637a86650dfa1f04349482f887e067c2a6482d8ac6157c353436586ca10f42a6482b816a018a414c43908d912ee25d84bf0ddd18b634486190ccd18961c0809d06f90f661ea83d882930524257461f802a021a30dc4ad029e13b2306c0c90c19186606d87468c2f1a24103864287b30ed41ec814f0031184e0e181c102ae03ba308c363063a0c5c1da82f506f90b8e18e82e2829f12b40a784b48c1b052c07645c588f61712008c60d0021000630680008be7187c30845df8c4a184a2ebc6250bad16c631685b08bb7177c2ed45ef8be617ba2a2c61b0a89185630c85448c2318542a245b18c2215122d1c6170a8900462d880108003168c0004033806200ca3e3c36b0f8d1d1623d87448f5b10ec3d64735886e1cd2081c43b02051cce2b08732904f08343c147f586461fd2412c31b077d0ece210841b01820eca404c2151011208e29d83430a8120860aa82d28fbb07a438f460f842a1f72305c60f0c15170e30f85c2903f023416645b3898e132400c401b8b66006a40ec14f0281206e20c8540903314ec196853e902f0fd42c140998132006240ac0bf059d204e06880cf0465204602d863e901f052c119480d827a08ca405c3670a9902f605e80830171202624985568fbb12442ab477d8b161b6a2e5c23b046602442e544e589b21df2271c4e3002e1392019c0330fb9201e0cb828d0449201600a801309cd200e1b183d70aea1ecc159c3bf02b60244395801885630acc00e82b08f9710ec3e543e787d20f9c00c4801802a005c13a47ff838606fc04d804e83db07b40cb828303991ff60c6854c8ff7124c3b146138c261512396c5090e591176246845c87f30fe42bf47f98322063c33f45c581b617143a242e187820f0c170831e8fef10a421586f68c4302441e245b38c4216ca2e2c5c503611fd616b831e8fe7026c3b847f1848e189c2b747ef834607822f2c61f0bc91fb60d1854c8bf3187c2fc47db885a13dc3ed45d58bbe1752255c4ab04751fae01880868fd306b42a64723889a15322f3c1a10a990d861b083908b8f179c2e381b28bc71c8c2f147e589721f923f3c7d7039d1f9621584468f8f001404287c68fc70eac2ac47c188521f023f0c19d04691f7e0c781b08fbb11042a6474581b61d12254c4a904751f6e07e84628b4b03f42a284630b4a184a3ecc6310b9f187c2e746038c3e180a3ebc5ef0be6174a220c003000a11023eac05b07111f463e881b28fa70f24210437186b60dc23e8c5e90b7d1f3e1b580868c5718ac22347cd840a077a3e5c10b08e11f261e885748f8f0c7c1e347c589ee118a3e1c05b0506073a3e0c0fd08c91efe24385568f7b0f442b847bb807a06ca1bac03f06e91ee61f584208f6f0d6c01f83728f6b00fc0d9427985ae0c8c17c427784f2004c13b47b386c60f023d8c5750ae60fa43b8477b86aa1dea3d7c105024d1d6e137875a8f5b1414084846e8f570f8c26f85708f530ccc00c83e509d51e9e19782f28f4b11b43d1c4710a0a043a3d0c3a70d7d1e7e363865709021b023cec5050a7d1e5e13684df09c21e5a3cdc42f08b11e6613684dd09b61e5e38c80190f2b09bc2ba426d8ae215cc13687188f271b0c23d8656814f029c05982ce8e330f7438c429d853a160a391c7230aa11cde28287368f23060429f478f82ae00623c6c2110aad1e2e27d857e8bdb187c2f645e98c5a17a23c4c2110ab11e1e1d485588f0b10c42a64783833a09540df477386ce1dca3c0c2610aed1dfe042823a8efb135c00c45bd84d615d22d4c5a90b7918ae31585f48ef7135c2a0477189b61dc223cc42909ea11e4231476d85221db23bcc34d0a7d1dde0b980228bbb07fc2ac42538bba094a3bac20d0ab1170631285c08ee70fc41c945f78c4a17da3b8c4dd003116ee2f985ba8edf0fe42c1476d834607721bac35b06e91dae0cd81ff03b91da627080188eb3122c3ac47678afa18ac2df476589161d8e10785568b4b16943004761840a155a3afc363079a0f022e4c5a90b911d76280857e8eb709b400c45c78be6171a3acc2150aad1d5e31285e28b8b169c2e2462b8c5a18aa3aac40107311d4e1d5855488c3080c2ab43878406156219dc4850aa90bfe17f8387067611823a8c20d0aad1d3e1d385548e9b066c0ff81de8e970e9c3a4c4870aa91d1e0c88247036117fe31685fe8e8b10a4223474387621562134c26904ce0062395c3250e551d061b083a507251cfe22c84570662136400c473d88b2115c19882f28e770d343984739885612e425041038206122c23847378a06008a39ac4f909691cce21584bd093d181e31686068e6305dc011472f864e053c00c472d854e1602395c3270ae11ca628a857e8e4f10d42a647258a0e15fa391c6250c3917462e886058c1e18122cfc59f00011c861a4857e8bf702141e045a78b4e17ea38fc05b039d1c762d285c103651c6e21b854c8e330f6c00c471784ca13422e5c4af096a056c2d7c3270031168600885a10b5d16b621e831d0965167600080110b3a18842d644d38c5a172a268c4d309a20062311c31b08060efa2dac19d04aa08d22cfc01b0b3e188c2da47158b6a006a389c2d905ae12b2388c0dd0385) (q (ReplayFast.packedGroup 6 0x4640d881b50672028c0a382bd0116006c12943e182ea043a1efc3df07c200624a7c5930d7104fe25984ad02e204fa4a6c2710e31252e25684b1087e05bc09f427384e615c246cc8d90e15252610a8558919708544654947862e00641e9807d078100b6056802c928b0ab4155802292870a8414f8022928302cc01a47e7851a065c3f341d5851a065c0ea493f8b1a19f249ec413017e16cc29e493b874e0e4249cc5df0c5e15f249bc6790b1619f249ac31b063a0c22499c2c1084524c633481970ccd24be192831e8c5b18b4329402d805a021a47fc58311fe15fa496c09b04fd044611d80cf022116ee15585ba880f101c2e9c5110afd16ee289858086e705dc28e406b831e0d6c02d803f073e07a438f85cd0ba61d5c2dd85ef06e60f24035471d8e3a1c7a47fc0b30e7523ae0ba8022906707bc47f47d1831e1f4224ec49d1065146e04780188a331464010851a8fa307a43e8425183ee094241ec34f107920fe21d883e900f159c40348cf887e23aa0afc50b02bd21960b6886486170d14185444f889e233a1c5c0c90715225e0168896919300b4464425b84b615d2495c00301c61ffa3efc1e50fbd24a60638470924f066c3ff88fb00062202492c005010d248e01f81e9036524862468750923f12441d782190ab52476068810e92370324077475586ce1d5248cc1ff0aad245e0c781d0922b001c18447dd831e1f72489c37f1223211c3ba804c921f0014026490d8852118a485c3670fd9242606380ee86170b6c1854907898a15c2482c2b7019e08ea481c3690a990e260f7803f049a063c38e88fe80b301641f783888bf70dac2fd4901809e071247fc2870e3d23f618e83be91f7070c01287fe85bf0b7c18548f9810a08e247bc4bd088d23d603a805491e70b6417c48f1810a0f12477c2d905e9233e16c88ce90d7065c43548ed8bbe173438f406980f201dc0128068809301241bf476189261d8243dc71310f522060ef888103b923ae09e84b284bf070c0df809b11d5097612e825f003123ae0ad801891d306a4473c1ab001123961b588e386d20022470c333013e00621f2c8dd07ca1c643b888df84c615ca46ec5750ae209943b8427389a209cc2ba48db830e0b2a46cc8d70d72164438748d78b12165c35d48af86c622bc3d9402f805e20aa46ac54b03b6077c0598062805700ac02848d38136013243fc6e110fe1a6a468c09f012608da467c33105e9233604880868717052c09f4337812a0b3a0afc43708e903ee1c58337071102ee07d815f08c501ae1c480bb00d5064e06b8193036921261d888489197124c2ae48b7886e143c45b48c9815a018a294c5290841094611f81910b8900f6128803d036d231e0b382d0824b122c09248c5877e0d3c256488182e60442164c20101820b223dcc7d7071502ee05d87b88f6f158444045f1891a1552244c48908dd171e09d823a879705dc15b4011802217c41e5428f807e0e7c2e387b6839f043c23a4057851e015c0e748c386c60e0a460c2c1083d22fe10b8742917b0a843b4c3fd0b05120624087688b4b0a842c1447f88fe13c421685a4917705fc0bc48b9852e205a45bc13b095d1c9614381cc87f70fec39248b5874e1dd2459c2190ab11f461ad839f007e1f443ea48b1852e160a2cec2e905ce1672457c347078922b605782ae9157133c26680189153005400984ea914f09c413980188f1f15cc2b88457013e1e3a450c26304ca2282452c1cf114717542a248a187ce00641988570913f18841eb85750ae2098c13283310031227604083c491370e7c3db471d8e3a173244cc235029a08ea3f2c0e908ad1da621587690fc918461b18883079a21c41e08611078902ae05580c290b71da42224783886e216a105c20b0f05225e0568060912b10e4449c43b001105860e7816103a104960828205024900e601c81950365224627c846e911f0eac1c3488d830e0b3a445c1870a7922260fc87b4910f0d6c32c488582b609d2441c363079a0dfa3f2c0db0fc91da62d385a289bf137c3b44881885a177a43fc0fd108521f616b887b86460bd23ddc2f308b516860fd87b481b307ec3dd80d90b4121ce43983be90f3183425941a786d6069c2a64877834a21d621f854c90e702c41e24871811e009c02647bb832209143dd484f832e213a437c48d08c121b6177837c90af0d9c1d4885690d718142d14869885619da433c67709e619e2270c5750ae6138438c4865819e04fa431c79509a209b2141c35b0dd5058e35d82830d25057e0af81630231218621586e28f2b0f743ca4787842e1e1a42fc35b07110ace2ba857105660f02401c4d10ae518861eb85750ae2056c1b188030c42132c26f80190122026c1e2838310bb0d1c3fa462187ae15d42b8815b06c6200c310809b00321cac1e28027106d18860ad836307ae0e0c19882f500320b5c310485b89f211b206cc19101b10dbe0da854306de112242cc03f0c65215e02f839281f303ec07c859e90ab116422a815901d9036612180d90361214e00380c70e79214610b855c909f0a340e7484d869a0c222dbc42f090a11b2020c42f08a9000602080010b6d212e2ac8203040e18ea424c2070ab1211e1d782170ab1211610385569087065c0e64131826212c22e5c13d0b9521060b8817501a520fe0848474907b00841a384b5029e04fa41dc5630ac2) (ReplayFast.packedGroup 6 0x272636589c78d9a27162c586c693071a9c38186dd0e12199433e86fd0dd61a4c0c88982930f19c433c86690cce19dc3378651130e19d24dac9b50d91270e39389c18d9226fe36585890d9926f6241895a90cf219c33e49bb86460b5c179491393520efa393c2b5054a1c9c1b182b508960a9448947279366112c393891290ff1a1c43f865a8e4f0da41b589a907ea1c9a4dcc15d003126de0cd88fb03bd244e1fa89129367007c3fa8980933b008415749138a9a0f041df803113511c2e1d58912856b267415a82a512d60214116800905b21c2a4d4c2d700110ad62b8899d132a0d8c4d482b512b60eac4d949b18336070a4d7c36313620f0a15ac99d132a26a415a89af057126d62c486ca8fb31c04348867b0dd21bec32684f70fba1f642be49b191b20dfa15ac2b5133a265414c89a113490ad64d4894f133a26544d482b5135f26bc0b4817706c626c44d9c37f11b225aa4d8c40f0a7926be4ce8363004226b63fa83be93570b5418449a987ea26924d3c5990cd526964ce89a386c621f41df41cf8916073a4cec99d04f2260417b836912e6008a4cec99d04f20a940bb8293054e05a447283c5044e15e44b8853d129d2676152899d04f2260401188e512e526861f98022933f267c2b385650d41267e35385690e05267600e8279054a239430fc61f0789266e1ad848091b3009c46c45db8bb615124c8c97d132226662cc86aa932325f41ad898f8b321ab241dc83b0d4a15a43804987832e260e1ad847e8c3f0bdc17d80050c3d25c619482fa92df0ca429e44bb802a005c13d42a5854a25bc4ca80230976260c4c88970930710d4229898e92e312ec152896f132a008c153896b044e15dc149816902ee001c4b8894f9306253c387498392ee261a4b8c53d06520bd225dc2a512de2654011816f02ee0d8c4c1843508a612bc25d87f512d60efc4b880910aee0eac011817702d20fd420789978a7a256e36489970b12256a4cbc70f0b1e1c1a1c6c38d0611265605b80af0f6512ee1b1800306fe23644b544b9897612e4379499382d205dc29e49839306264621f8988930700744b78007000625ac043801505e925be1528007130625bc21a8453131e008c04180b707861fd418b82f2931f06a40b9898d826e034a4c2c2a70552008a4a7c94f0e0d25de2c5897689731c0425c87068ac315844c24983854a260a4c5c82d0ace1a924c4c17702de12ba4c3c6bb0b321c224c2c46b0e1d260e00382f705e610d42298015064625c64b88981816e02bc1e149718006008c3bb808702de0f142a580d291b3023c04342a5854a25c446c89831301050e009814293070d8c00f8021057210d40d2854c9303007c15288d9000e000c17a8015010e22ba4b8c8d906c6100c4b8497f88ea03442a648d9800e236418982f288c710b4231497d8dae0d6c372497986ce0e4246cc2a507e623620fec26903fa06fa4bac69b06b61a6246cc01f000e000c393c3c3010e0054179455f88060f0a152c1a9054a0d8c39382a5000e0bd41918974893b17e436086ed0893112424e867701b6197a235c55f0aca1c02232c88b11ad0a96152800708ca123417b446587e60a944b7846b000e0bcc1918483091e114c21a81a9004211941e1822f01a6045414888d791ae2362235c4030a0e25e4235408b8de61bec33186910cf6063c04547f788761532377c11501a51bb63fb86ef085a1bb24bbc7090b1a1ad22b0c55f0ac21c0a152c1a912ee10d438583f3054a25da4bdc8cf0a320d42152c97908a610d415281a9000e0bcc2358323119e0f0c28c822f08d2034a4bcc4350352202a4bbc00712ee0c4c17a497792de25d61b1897387e60efa152c1a90042001c152840308ca0a5c4b9843508a61214248854d022a0d8c06982f3045e0c8c1e14973880625bc1b189718e420efa4b7c00705ed11964b7831308c925be1e182270aed1c2e1b1854c852f0a5c2cdc0a30e0e1ae42cd870a8147028c364446b88a610d40d4800705e60c8c19483c306a208bc186846b01a525b61b182f691fb0ca4179485b8856216a38ac1ab04750a2e1b488fc85130a24145871492d70d8c45787f5078925a61eb836309c215c426584df0122026c45783c50fea0e0a4b3c59b0b2a1aec3cb870e91af235c35b858d0e192596285858692c70684004496181be1cf2312c2ad00450e061c08625009912262808488860b0c14004495f852208d24aec3570849256e2ca870892b30d3c05b873085370a6c14c802292af1aec2cd87088b5714fc29c81550315002e2d5800a92ab0064178837c867f0cfc184494787ee251a4a9c1a1033e002204cc21505960b340c28098921b24341e0495186c61ecc486c3bf01020c5c00c48f78a8e12d40a78864909b0dac00443a5892e1e321b0c3a506c102ae21280ab0835040646a810100111f9610687e28eab15d42b884db114d17f6237884d08e104e609c802281c3152c0708271038916a6184847488f7145c2c0425984b2095c00c44658aee0ce6132826300310af62a385150b0e0d2c23a425f885623da129c15701e50736202802281d303a43f284590662097a0d8c41f08460cac1ab414782b605640e3411986920d9c1e38755077e02ee049802c814716542cb86b480c30094030408b83ce03f423d842901b611242fa85fd0bfe134c2d485c9121a11940e681d10176))) (q (q (ReplayFast.packedGroup 6 0x21f417a840b10e60ca41f98009033a008c09b823304aa02aa0e1c19d01bb112c2a6404984160d8c02482f906f20bc420582f5065221f4439878101ba0fd44ad83f5045d0376098820b05f201241bc82f1033a21f447887810932205c00480dd0386235a178c45305e221ea0c0c19d0a990126105836306fe011417c81310e4e012443e840b10e600241f989ee80930d8c1bf8727008a01243d3887d09320034205887307e600240ce80dd004604dc07f8181046606ec09047a7892a1c9e0258363033a0bc412e801904661f84097813301061c9a105c7a712020bdc22982f902621f64478819d0416154c1d887fe841704c417c87d911e20bdc179801508a6082c3c0881711ad27b61f989ec93e3008c07f898c9203240417b43a3810610141d149ef833a10ec011813704760ee42a649ed8046263442081670a79041e0118107131927ae04183f70785240617c813108a6240424689ea839b08ac09b83a30abe07324f5c8270f02205c4a749a9902e256a4c6c98d0045240617c81310fb21e0422982f3002a26a447888d70417067412a820b120127a646780088a4312b44eb852093530bcc194896987ea106a3ecc19d064609e412e845304661f8443d80850a3604cc4d440ad815a018a17cc7d912d20eac441827705f20d8c4d7c87d126125a617b827784ee25a413b87a70ae109de3ec848d04ee27221a0c357003e0d044d749e7848e16824f2c9c50d9526c61d88774819b066c0ff89b10a9a03343094211838a06fc108804e8fd7152c1e288730fd51f663ec86f683db03f40f646f78ae21bda4f1c36707e20efa4f0c05b109d277e29b82d083c30eb4024416386d6078205ac1630d4d02b605a80ad07850a0e14186dc92e70fdc1e180a50841231618d88c48dcf05ec0ae427d82a609f236cc0910fd5192e18d897283c3008c0f080088747161c4ca83c287430e8437386d9073e192a1d0c3a30d9e0e8431f49dd8262160a4eac3f513a913ee27d8584903f024440f41e18a96041c0f049db8a962104472433781360cda4ecc023107e00220e1c2090385275e256817109650dd637486db0cf60dd432649d58b0e26541df49b38b161a3a058c9a312d602c41bf499586921fd24c4c695050e19fa4c1c87d10e5009601280088087010c0044931877e02c41e247f98ff224c2412c28d0d0902c605888d88def09dc4e0422f91ae2684282822e8bc71a941468690883b0f0c20e80a5135d102e43e82f5065e0efa13bc131102d08be0c1853c826304c41978277045e178c1b482d705b220944cb899508a6123420589d11306008c1f989b289e7262427a84f30ded262637c84f70dfd260e149894b04c6253a4b8c3f306a10be619783cd05f1258e0ce8982852f123417a422f84ee04c414b89630bc609dc1b48825132e0b6416b822f0816256a4a5c16f02d20572205c36913aa26ca117c29708a609dc2f18369104a265c16a82d702620cbc1e9801908160da41e3822f044e057429b8970904b0b6416b836909662624389822f078e02dc4124297826209dc46f827712960a5c4ad49d5854e100c011494b82620f344a549cf826a12ca4a5c94b04ee04c446fc8df0e31252e13b85e305ae0b641b4894b136726cc1e349938dba1bac1d1837092e305744c9852f06a2008a4a5c2770bc60b5c16a8971139e02dc1f9894b0045273e15382a90046100c2838350932f02dc4cb49a591d21532430c8610dbd260e0d480f090f7067443d49638e3220f613184e084ef04c44ca844b04ee26242f18007107a0a923ecc3cd0f4d071e0df81c70342013a152c369054917762a6882f12c50a96002831d054909de4ca845302620cbc14089a507d602dc2f182ef139e267c4ea848d090a124400783f107e60f4c20683d10812008c00c816f02d205742ee827705320afc4c186c700d2162c3ec45dd8bba09a415849d5939e269409883d112b602dc205c3f30816264c01149d38b22163c35a49d187a600624e7c3f51349273636d835b0dd1269609885e3000a0da44d242b9803e0ae22f1c131079a178a4e5c69b00b618e22f1c7a7026107f60cd81fc87470e8c1ce864086e3178c1b847218e421fd24e1c6db04821aaa4dcc247048219aa15ac32f056a0bea4cac131079a265215ac36310fa0ad417a42b980420ae24d2c2d70549110622082a4932f007c05787f5078d265609884b1865e0bea15ac005054b0f1c04980af010d04c615a81310962112c4c482a5132a26841b187b3045a1e12152c2a5016e0ad4258844b13122682152c131056a26ec152487b84ba0712258c131134a0ad443e8959096120961a78022896312b42588547045e0f12152c3bf0786151c11784b2826304c443d82ef054a265415a844b131226844c48825001121ee15a813108962624152887b107b02dc41e802290f70ad4098844b054a0a2c43d482586d6209401148f3815e00241b583c090f726ec4dc82f282630a9415a88f3134604c415282b511e626544d04131856a05dc43d8130929705a40bb899691e709e44c08131004623941df883d069e23cc00b894a9373005c09f413182ee04c44a549b3845a1532393c02307e6244a15ac2a5056a114c39389b9136626842fd88e3122717ec48949b9804205bc0b488e50fea23c41e28009044e020417689b891e30dac47847278ae21c9c15a89c3091a) (ReplayFast.packedGroup 6 0x5120e1c839016905761e98417111a00620a2c0ff13ba05120a6c65b0dc21b8c34380fd08c505164ad807104ee0b5c1b480ff078e00140228093010e029406e832f00320b540038453089604c423b81450e2616b4297814d059e235a0a2c3c70126021c052801d003e0cbc00c82e5028a148c0e188d7030e0b440ae81e304d21b3436487e904020e842a8861d0eae16241ba41c3865e024c00c802d072e1054232407181fe04c42c1807108a6112c06e80ff008a0cbc0e184910f7626ec002836905aa1fb41e380930032273c10e83d10ac224ec36386cb0b1608bc381867d05060af210ec25d033a08420e1c04507a2256c038c0ff026212342c180dd01fe011419789bb05e60da41e380930032070c41e80dd008a0cbc4dd80ff05e60da41e380930896006424783c902620b9423b88d7030e096410e82cb12160b240f183a100e21b242c486db06e21ba21dac58d0d6508760c38259059e0b2c060821c82270d4c4b840ff808a0cbc07f80dd02260bde24282fa822704c440b8045065e037417d80ff008a0cbc06e82ed0262112c22984910f76001c1da83d108120f4c1f9840d02fe253c00c85210a32044a176c48d05f505e612c8236822705ec1c382cf022605340bc41ed8d2e195c361868303da1aa20e6c17102da11d207fc04507a2073206ec3cd008901c64c9870c808b01141b482d70ae201c41df408b8756107a038c131102e037404580450dee04c4038817f05ae0da407f801d0c3d03fe0bf802105ae0da400282ed06ae253c1e2883701fe02342a9842480e305fc01082eb06ae00741d58071084905fe1f9810787ee008a06ec04505ae0da41e2808110e6022c16c80dd0dee04c440b83f307e2008c4a78107042a05fc16884111291041e4a782f7020e0b64172847708d20a0c2244469929e0ecc17b894f0ac211a21d9c19d04aa08341d94469820e12e416c82e508ee15340c684690b161c0436d86630dd21bcc4cd867a88d31bfc4be885b0de1112638788350b4e1bd4381842b0ac21ff42d143b384660594165410788a60bb412c810700310bde002870a81ff207c41b40b18452258c0ae408b8ae2011416b82d907ee0fcc01189d70dee12341b4808b0c3e12341b483ab016101c61b4800506fe156404a891100e2030a045c04505ae0b641fb83f30046275c1f881310dee205c2438493091a0da4003800505ca11dc1e2808105ee104407f82fb002e03bc04581cb8d9a0be4365408b8826087c2b083eb03060304413853d105613bc47586cd0fde1bb4045849d0c6215f41d986c108921af42fa85ff0bd2072c35f81e1873e18f20e5c6c5039607821ddc35b0d7d0ece37686c1089217d42ff85b10d8a1af41ad81e18cb61b843ed868681ff03fc10f82d9000e001417282eb06fe1fb400c891102fa030c0f080f101161b340ae858d047a1abc35986810d62195433584bd03ce063c2e242f785ae0da41e2821f07ee205c2438493091a0b6417287ed0a9a1b340ce822901160bdc17cc58d0d51072e42f81cb0d050bde1f982cf0306008a14bc7050b261ada13fc9d312ad09e62c886a8845719bc06d8658839b0fd44e0413d84ae041e09786e681ff0594097817112de006206ec36910e623144eb8022808b04c417c8107027a15c402285fb077e0ecc2c180dd12261fd443e81a90fee04cc010845304f1037617c8323052e04c44a7800904ae11a2022c131102e0be40838571039a217443988f1026200240d487f7008a253c28c83f3004604dc06e849702fe03fa022c2f9020e04f40228571039a2174478800903520f1404088730262123414b82f7002e0eec119822b04fd0eee09b89a084f3112c248827887471a3437187d10c8d09e63f686ee8457211c02683ab06fd073609882f909360dec43e813105f2126c08388e70f0904f608382f902620e8c1158279027a24340e682570b3509e62bc89a884570e8c08382f902620eec115890d039a095c27d88d6845704c417c83a30776126c115837b064609e4450825907ea235a115c13105f2041c1d183bb089615c41fa822b11ae0c8c12c43bb88d20eec2fd8008877711a41bd84690776239c11a449b919e0eec02444998a920eec255446983522032115c3c5045612ca024c1a900910e8e2b883a3138103fe07f817887670efc1e08323010200621d1c107026227521bdc8f100110de6041823a865306ac2a641cd820e0be40e6890c85eb06a43fb42f186960d3c23a420b835210ec4c68109004507361318576827b0fd42b8895a820f0d8c17b836306d60be44dd89e90ae2151c09e836308a61eec1948367039a0c344dd8491091a152c1ac82f9008a04c4426820b0a3225cc4b881070d960bc437f858b0e050bc649b822f0ac2279415ec7090cca1a4c0c7847e845f1be42c586fc84171234229854b0a8e160c2c08403108214720e6c48505ed04f64b6836b001207341b5800905f2114c1b188fd13760d9c2b889eb0a96151c098813d102e27b41d988d6827b0d8c4dd82f906ce0c34098849b027a0fcc2c1897a839b15c41b189bb0906114c17c8131119e256c2a585470746073440982bd131907362a58547039a08ec06983b908d2161a09ec54b0a8e27c2024c13d0475011617c8131033a082c022832f06f60f7c12e880f10f5011610580490756220c022804b02620d8c0f082f90386)) (q (ReplayFast.packedGroup 6 0x124c05981d48b4f163435540b38926003c10b80c1076201dc21180690166277a20fc2030926003c06083b100ee01e420f805d07a6014a0eac63d0cae1af435f868300b60d6c0cb80fd114607520fec0c1076201dc03480b305990096106802503fa26c41b5836911aa12860638008870b221c32d402583fe20bc0cd80cd0a9a220421e802483db1bf437d858d0d61016602c81ed03950be6356858d0dd50ae636d86ab056b163436e425f85f21b320eec58d0d5d01660f684950926123423b80bb00b2022c35f81dd0d85022e1b183cd0ebe0eac04585e906fd077641d84f70d96080c37686570d8a1b3435e86970d820d6c12f818d032207740ed866d136223ec484826711b5097e25e82030b621edc2fa860104be1d143e280d50cda03dc4d889b68443209434c4059892a02ec35f86c308ee1254246849303da02ec15a85c5070a13bc1fc83530572007c41d86cb092a1234376849308ee1b0432b86c50d9a1af434b84bd06b601641e485e10bea169c30385b10c521284110856e8bc312f412f874501aa07f433645c58b8a1afa05dc3a706ce1dcc1c8830b0175171614d84f70d850ad624683cd056a171227bc6ed10761b3432b86c50d7a1a5c341835b10d61f6a1c2c495070a1afc1d383670ee625e41a280ba88971bac27b86e2870b1b0c0f6883b0d96125415c8353003e1234376849308ee14b436083850406223c32b86c50d9a1af434b805904ee061c445815b05a6030420b863d0eea19b407c85e10792226a02cc4bd0d2e106c210839b076202fc31e849d00b20c44225452d8d8a13dc36644c18daa13dc36e43f9803e00541e78313093907b62bf8527008a14b424a83fb07f2160c4a184c1091a1bb441d84930d7e07b434b84fb832e1a0a0f6c1ed06b61af20f6c5450baa07b224ac27909f61e043c583d1092a1ef626585708f7714444a147a78ba61e9a3c0c27909f61e042e987b18b361e9e4a188168f0313ec3c582788efb165c35645ed86c60f5c15944fb8bda09e4385827909f617b2373c6e70b0917b636586c90b2e1aa42f682790a430fec29045ed8bda1b223b7c6a30b2a1a92399c6ff0b2a1c02171c6ef05c51c9e37c85950df517b636385950d9514b62bf852d0bd91bde37b857e81770efc05d83c68e270d2418f470d800e10cc3f4470b87a215fc377870d06d61f242c188cd0e160dca386c3d105651c2e1a483c28633007c4ce4087803e001418c8087078d1c162518570847f1ad411f86788def04641b9876e8ddf007c00e851c8dcf0f342e246b79156128c1e9807d078504661a68118889b152422681be8c4b038c004414f8636053a046c08d0939187e2c181770c4914be4be852f0d1d18264d184ac86670054199849c8c071b6c374889b0cf517fe284829f0b0917de1e08421014b029401145ed879a1d7c46184210bd3029446c45cb864a0f1a111c563044517163d988c3015e236215ac2b5134504ce2d981328acb0ab4155853d87f6008a297c1970bbd14862c1857f0542148227dc3d109f503e635e86bf0cda0d6c07c45218a12008a27dc57f0a4e15c21fcc36708020fe41fd85830a12087401144c187f61302112c197044913062bf85830a12189210ec401016602bc10e83c689630fd41e980bf084112b61b183c111b20e0a1eec4af0a9208ea171c2a1080a161213fc36905c509e613f8279092909861eb83630aea15c413088a706620c9c49888c287b721c44b542cb826a0b92104c0850011048618e8008808f011c44140e5841209ac1ed871901ca061409081fd037e067c08b81730595071e104826b07ae1c641ee80e5038d04061b4836b0201118e3be86d686df1b942c586e884f309e436643518a66118c3b842e7831e159421480db03ce1f6c0ccc36f0c0105be0b7823481f306442d8405986b610a42fc85ed0c0617cc41882ff00b21f140cc82e701f10cd61898351066912ae0c8828e894f060c27f893c893b0efc3e783c286a3149c1a8427984f21b2224dc3d70f62241c2b887710fe602444b588c284f326d43cc8278891f0d6c342446984b20a4c167436f8bee17041b785de82430824072812088cb0d8c1be43a184b20e8218bc355062d084e10980c105a50c0604082770602118e04b8420859306ac16489410045114e04083c688971824399443f887e06a42e5444983560b22222c3df12a110264538576874308d4119808107410c5e2638045062d0b8e21e82e2874304d400c4317898e0c5c1e783348297052c48d42e985d21304222439987a21d521b8c0a5052f0234061427f938209fc386896706e21c2213fc9c10f2e0dc413f8296872f007c1fb82e086e313543de4223848e0644111407188a201c217bc25905ed0c0648683c30a96129c11c42f78346257a172c1ab11f10b5e1b483c1077e020418a8018859302142fd889904ed0af62fd828b001109de1e789d0843b0c2c1cc4133863613f425641318632008a07fc58d0e0103761b383c7010a04cc097800906020802022c07101ba011419783cd05ed037607f81310b060372100c3690046020c1e340dd808a0f4406e820109620112100c9bd00e30374022832f00e20bea0a2c5090b0901c602283d10262205c022832f01fe0374038827706d20b5c0a282ed000a04c41e38093010e006400f80a5129e06c42a982cd02a60b420a2c04507a2) (ReplayFast.packedGroup 6 0x1e9c307883b0e0211fc33140df87f6250a045c08b0d95034e06f81ee811701c404580d304bd03962c686cc81a7009440b857f123205dc07380d3055d022e072894f0d5201c4012855701ca039c1028555102e0ec40f180ff0116087207fc5990d45022e156857f011626e41b98343069218940e480ff0792071c25589a681ff108414b83c281cf009440b857f02ee13c415784310d6e115422b89bb05d10396038802501ca039c422876103de0be419e86a9074a03fc15a41ef8862130c22a8457137621e207fc35b137220b4198893f032222242df85b1085a03fc38140e7804a039417c80e7067904fe14781ef0c69039e2ab85550762086c06f86a90ff2039c34c86a70cd219fc1c4863881cf26e415a80e70b1a1a4a073c35b06620a242e685c10f6e222433b40e5804a205c3c5857f0aaa155c1fd850907622514157821b015e03942a3836b06d2258400440df8862130c22a84571376039c06f813e85ff275c174c38b0965050e10c8556822b0c642c340d38b0600942ab857f0a0e14243c587fb022a0ba42a3854b06d60da400480e30e7e050c06942e9815e265c1e083c7064a0c7c219854d03721162072c3c1078e0c9418f80e50e1901c603886ca83ab0d9c1d3839311fe24ea038c6c10d2e01c4361412987622142038c2e9004a11841748129004a01c42ae86c703aa205c2bf829f12660d0c2e24071804a1b1c2c584bf0d9a205c2bf829f0b8a0d241a184b100e20f243a887f90d7a1c8c3d042e9825217a2144c19703de1f0a10ec98f0dc907262cc86488253009410e81e30d7a04a4101820d042a085c3a786c10ff21b0c34b80d98d7e10a42b1879306b607842d885df0c7a17d42df85eb0c02107c174862d05fe0a2432b80d90cd904a6012874f0d2e1b0c10e812903fe26e42b1820503921af419986af0c2e1b7c339865d06b606442d085bf092a16c2199c21d025207fc10386bd03c61274199893f0cd512762b2881682531a5c36181290d8112562c686ed0f161bd2094c41d043a1af43d08563076218f40f184950d9a20e420f87f9041e04a224ac1e3102e0a0427d841f86b610a42ef85cd0e3e1a0a20ec0250aa90e962c686a686a3091c0c885630d7a18f43d0842906b616c4129c5bf0b42195a0c4c55d076200341a086c302531b042b184290d9a1af43d0863d0d06195c1ad8197051a016c0f888a4824f06240938129018e094c07982d302b2206a1a0c189024e04a4063811702ea05cc29f841905a10cf6358858d0df90cce4dc86a9085206442b18331007e06cc2df85b10b1a0a0a198c58d0c9d0a3e0f281e90c7509ae0cb85df0b9a20ca11fc19b06d60da446a84a10ffd009e013808f009d0876012855683ef064414741c78cc21a8c33c86b5047e07dc0c885dc81cb00141b58713078d009601280e507a21f243d585710996137c0dfc091012e0b841e1833d0841053627087ab114d039601280e507a21f242b8835102b60404400827509ce051e04880970786108418d835682031f241e887950eb61cac19689730939039601280bb87a21f242b888a7064e0cb44b9833280e7083c13685bd038e039438c878900e6051a038c981093901ae1cc826d041a1e5413585bd0e320e940ac81470ba206fa012c49500d6009403880ea804b12540358025079a0eac075887d008a0cc41a0841c80d7040437d80250df21254369841f017619d410e86e1102e0a042bf8177029a0dcc1a185990d620a7445f868b00d619120a6c511004616940a645d18052013a0a6c5990d61040624a860900e203ac3658025092a182420f821d0202124437187f9102e15fc0bb84ef050211dc303883b09e214743778657117e0d241a184b1093a0f244c385bb029a1bdc1238696829b05342e8887e8def16ec35e828f851e18f22ddc1e703f618da045c5bb055a022a0d8c3b10182085c0d8801f00d1182637b849506c60f3407589830c111bde012841f0dee08761b3821c8def1b2c36080250bd21a5c0128101083e15fc36384bf0b060a8414f86f70ff217141a48343096212741e486bd0d7e1c8e2b1842906b617cc3f8866c8def107c01286e3853a196e2f486ca8c4b266436b44f58e0e13d438746038c0619322eec6e50dae0a3c3244101820202ec03880eb092913c62c1857f06320dca226c4f309e21c0a075c363079a0eac1be40bb883e12540808071004a196c05d88170afe0dcc377834306920c641fc84b1041a1dd41348019093a113407584171042116a05dc65b083e12540808071086202ec40b857f0a261444187827f0b8a0abc35b85dd08b60dac312465b892a040424881ff03361d0c493892b11ca1c8a314c36b06d2189220fc41f0d95101e0338034820304043148367004a08762c186f70afe087420387308c5304040128495116a253a220c15102a60712080c6cb004a18a420f8495102e15fc377837307f20d0c1a48497041e1d0c2ac8101063209a42588019093a061420b82d28203066c080854d08820efa314c025083e181e2bf85130a2217142f4c6c70bc3166435445c58b4a008a20fc025138d07562c586cc81f30164353408b8a22008a02cc58b0d45009636180590f161b343658495011601643c5898b0b1a1aa424a848d0d82125405d869708520c5c249848d03aa009420f86570d7a03e4336863d0b7e06444f341d58852)))) (q (q (ReplayFast.packedGroup 6 0x14e40b5818a853306a443a426b86ce0e441c9830b04d50a163a687770ed509d61e3892f078109ce04d805484d7225c1e340f582ae03d2129c36707220c2c1df405f87520d9c42b805f12160ffc16f839484a30c6c47283c4847f052c077815705c908be00a801309d103a6248820f01d1088e22d804508ad050644c814083db068c0ed41e5880a0aa42c141e189c21eac19c41dd8e5a0fec4c287690045071e0d187cc8337237c2b84189863a0802099c31d096901e621e890280e70c6c229813280d3002c1fb83f300e601ac1fa83eb00d201e411786fa80f301ac366836f03120a340cb807901a60d6c4e386f309ea10a449c418993661a4203cc4630db901a6361800b07ee0fcc0348073841a0e1c0cd829b03b61044463802280d31afc035820d00160fd41f983f70d96008c0c4818308ee124c27b84a7062e09a4169405d876201a2019c0330cd21a5400583f50d4e01741cc81c680bb017435340338cda00cc0a68078806719b400583f507d601cc03c839907a209cc376899f0d9a13cc01981dd03c100ce1e88575114e1cac139800b07ee07fc4248223006507761ad81bf0afa18bc29781bf0afa18c42f981970b261a02069c5630ace1c3a03cc00b07ea072a039c00b07ea1aac36e8073073201e2039c00b07ea0ae2035c79700e601aa036c6430d1201663ea87d70511000611f81af07ea0004036869f0d4e10a4216869d0d42034c352825100b1035e35286a70b1a1a52069c3d10f7901b61fa83f307ee0fac03680d701a61bec123822f00461b8436983eb035e014c0c186450fa21a2c101886f05321bb425382d081a7035c214842d0d7a1b344f281af00a61b04437848d01a609aa036c3f503ba0f442b8806d03ca1be437e85930d610796214842d03ca094c21481ec80db01b448386ec84a7132c37f85930d6507b635785930de1079637a84cb0e0507761fa81ed07ea06bc214842d129e094c0ee848d01a60792129c6f50e06094624680d283cb0ed438041dd83ba1bca000c6c300021a5a0e3c5930d4504ae34a805d8b1a1a92000c23f07ea0fcc1fb83eb03220174000879710c61e644cf85190d7a1afc1ad86c70b46177c0e386050c1618bc36286cd00461b0424087390afa11e432b812b050203dc45d4001800203620f0c6ad0b261b9206cc6c70d5202262c986cc80f3164c36b400187a215d40d7857102b609d4044823d096e064403684c5133e000435f835b0bbe18bc35486cd0a5a0a142be400183221aac36786dd0da2130412882850cb215f43b086310d0a170c2e785f303ca1c7c1ae835f0001017611f86cb07ee0fcc1fa83eb138e06bc0e586bd00a601742498563048e064435f835b00ef16c4129863c80bb158c1238191035e017403b86eb0c821b7c43780d30d0e112c1468767124501de1ad81e10c2a17bc360885f0c7a21bc02d868280bb00340c881af0886049c1a8855d03c6080c06c40538252030410b83b10926003c034807900ee0174011805303060a6419b4127842a049c46542978d5a1634374426b8e02091c1d140d78f2e218c3764033878a00cc466400183ca1f7c0d980d7000101b6246806c848b124c0a142438c16168a080c10104d908fe00586c88453159c13540c5831e0312111c367047d071e29281c68443142c0a3421f810a0b2210ec013060102ce059812882bb0f3c0ae41f7887625fa0eac2930765072605b88f282c70da40b14047875a011a0e3c45f0899070e152828a837f087c0e1413f857604fa0b0c3f103a9051e1fa857e825b0f5c23240ff8a8e276a07ec57b12ed03ee1a5838c812f08a436c402f871e00ba038c15b11c1002e0058071012e218c1e880bb0f9215c4400814709a103e62a383690e79039e36786ab0c7e0a2434240df864e139a04bc00b01170f4405d87c90ae2056c0808801037e09d2038c00b00e20f44483407180161e641cc83d10f9215c44008771012e0244210835305c101b627084d500da15c4219871902ae054c22e88fd0a8101b63d584d50f1d00e640886ce801700943a7800a80370c9c22a400b804a022c3a8808b004a11840458071004a1fe4094800b0d4a1bec36d86e90cf61a44326835b073e07a402d801b0e1e178c42780c50b9a090c1228757113600461ba83210021006e29080e70e0d002e01281290ff2002c00d86cf0d361b9434386710c82091c01f81e9036616fc26980390b161baa01cc8170c1e0a0443f401b8016006c07c8937004a04a403687f9048e00e4366406d8dba015e2c586d68073162c347812d0c91006e00580250252205c2bf85570c1e0b040f187bb0d2e158c1b9898706861f4c12381f70d79002e01281290ff2037c069800b0d9e1a6c34386710dd619041468247007e07a40d985bf09a6183c43f400b804a037c09487f90d9a00e434f869912ea19a433f86a10c721edc1cf803f03d2016c2dc85cd0bd601b402b8161122e03ec00d80fd001500e6012812901be1b343fc803901fe19d43458645048e04b614680c481ff009409480df0d9a00e441687f90cda0d6c0128129048e03fc31b868d085a15142e485a10c1e194a07fc247004a04a4146863d018b00fc0f4871c807320b43fc86d30cde1a1411086d5098218fc12387dd03d217342e785c10bae1edc31880390e8e088c1ae857d018a04b41f683ef0b3d037e06f881681cf) (q (ReplayFast.packedGroup 6 0x11c43e580cf047208ec15f80a9043610841e7825c802300040098033090e23940ba800902260b4c1e7801104b2061c02f8023052a029c05e40118002004c243803311ca05d400482d30226017c10082db0021017e243817d06321e72008c0010026121c472803302ea044c00482d30132030c0c0856108da02cc2388505010603dc10087f504ca15340c681a3123a155c2aa824503c6105c008806501720a0403482970b1a1aac35786b30d0210ac0e84033890e13e43c18033054a0b4c1b38308806704d426484ae802700040098033000e017c1b382a90eb2031c24283090192008c10581d501ea0302064c1a9000e000c00e82950a3e02fa063c309020503060d480c7019211d40a1823280bf00cc0d487f7000100ce47280c300260004019848509c6122c0c0817501e2002415482d3002e04f412b802301060bdc02f4099860a24ea02fc1750012122c242818101e2030c27183c707820b6c13b80c1025e252c11b40338026030c00088e5020606040ba800902260b5416d83cf04ee080400e814b04ca138c154813d04b2026407840118e1e1a4435c82870021004e00080130006001c17a8367061200cc011850f13b100ce0008013018600cc0cd80dc80670a544a7401391ca000408884850186017c1528357002600cc2fd82cb004601c445b403381b2002418e861a80270a940098181003a06240198009043e02a402a83b108450446061800111ca017c152811100660a541544111829611240888009099e0c74011850f0c3505d604285fb0b961f1a0a5c0b30eee1cec237414382ee147a093c36b0651044e1df83c1010602cc16d80088223066c45b8022820711c423681750a3d037621f80d98a1e008a060c51f039d02fe23a89d9019e0de2059c47111d611b2058c3090206002200dc42f0612006c39e40a186920d14236406f88de0d34238401b894211c2005c3c305c20c8c00d400180020fd400581dd00020fd400580c31162196a02fc017079e2432000c00107e20e9c02f8787070e09aa02fc00107e2002c061894f07e20d9c1d38393127615542ac8253061612342498277078e037402f826b00de108c1a985330a6e0b7c058854c80bf0fc41b3893b06160f1c1d3890b00be0b7c1b88353084501ae1e5817b056d01a636e86eb0d761a4c33e864f049a0312008c6e90db61c3c35c86910cf6193403487dd073e092c12485cd0eae004430140698d720a1c12d406384e605ba019c3f7033500ae0d5877e8003153c035802b000200cc336892100d21a5a015c06b039600ac0ce882704aa08340e0806305222484050800d004e08e40a5849305d9028609481fd0926003a031c2550b6a0b3406080268057072c035802b052a0a44149806300c2008c0bf86bd06a6036427e821d024e014a031c48d00460d4c1f9805300e6208c26c84e504ee02fc294405386a60fcc29f8187058609dc210402b80d6072c0158021003a014c059806100c61af405084ff01b1028603581cb005602cc0308021003a014c03186bd061e044423b827f0141018e10181ed0eda112403141118306206429f846908321552059c183091a1dec23480bf09ca206c2aa40a181661b32015c06b0056072c0508061022205fc174802309fa1af406cc6cd0d821e4c059c1430cd90286437848d0252003417681ef0a460d4c1f980730ef6208c12c881509c901ce0c3827708420b1c2ab402b80d60f940e5802b00c2003c0508477022201cc3768561016605fc2248065017a008c09388a90602036412c82330352002409881130cda0bf435e818f02871b0c34186c50d820b9c32b40d9802e0f3c06c412786a6222c022827705ae108418680bf066a0062059c0b307ee0172039c317074215242a5817f00e6066c01141118346080c424876d03b6232408840a180560f94094846102fe11240508065017a008c1a9853f0a72061c13b84eb01b30b5c18982f8814305fc0cd802306a6087429c40618926049c0a1800c805721bc2468129001a0bb40f7802b06aa0964050853b00c2061c30680ed035208ca050c35504b21364272853504ee02fc040833701410186246845d01b2115a015c53f0a72061c26b84e504ee096405f80810142108421282cd072e0144030802b07e60662176c2150682232a13fc13b062e0bec17683dd010a09fa17dc4c70b660bec040871504fd0c6620a855484ff10fc13f800886032074397800700460be61868112843b08742d941cb80d60f940e542e9803e066c29142e58a7e0b66207855485a709dc16b41d186b6177c2e6872503a2016c31d42c986aa10541cb425b8dd21b6c33d80c50c9905ee0b4853e82c7001c42a402f805e058a06cc2d905e501ae2a780d9000200cc336817b00d201ac35386a30b161a920bdc54f000200cc3cb89c881b30ad41f983f701b2096c20683cf04ee008c0bd846884b7036412d89c880bb085c060805c83fb085c0fe41ed870e0a44101841105a207b40b38022858309942d784548577123c34342b581862722156c2950526008a154c0c3129d0a9613b890c84cb11640ac8454833706240418449009200220c4c01d003e0622061c3d10f92066c12d826506720cb43958421083627ac1d880c2833306ac0428023006a05bc04d88f4831f199434986f50f82079c06d818f03310a6e1e8825a82df05bc11c418b8a82) (ReplayFast.packedGroup 6 0x1a04357863b032e031a005c42f008a002c1e383cf04ee0da41798264803f007c1fa85d3003e00941fa80310219009600f83f5004a1e2c2cd408d8992052429d402587ea03742c1802307a2051c3828980803f1b241fa81070216007c08c857e803f041c1fa810b012e0094057801f011a028c2b58732811b007c08880ae803f041c1fa810b012e009404680a3003e02bc2ca86e4811b007c3be80ae803f041c1fa810b012e0094046801f0147141c0298584803f0fd4046829d020e042c04b83f9015e15ac41d80290b2a1c9c3b7868f085a14bc30e80a303d607cc0fa86790cc219241348213003e061413b40a380521b5c1ce80bf0aa1007e1fa801f0afd023608580a3015d007e1a18349003e0fd42af808d084104462cb86b28217037408586a9021b22f401140a387f6028a085c597015f02bc3654107815e03740f2802307f60fd4458859a815f02bc06e83f50216041c29e870a820f0f440a3810711ba1472085c0af012e008a083c3f50b060f440a383490abe089c3e440af87ea160c1e880af13021cac1cb40dd87ea051c0bb8582819725f435186ff0de215a42158243093d031e35686b30e3e10ac45140398d9e1a6434280390f72039a05bc42f090611b2058c43b0c25029621785a8809b15d4026857080bb1c0421586f280630a7c289858480530fd4018878b07ea17b4018802906c60f3431187b080630fd401880a501620d8c1e683bf0ebe17fc45c802500b902c61fa83cd014a0d8c1df803105c622e406340a586c60fd41e683bf0ebe17b4014859b016202dc1aa8353063e1fd43738509026202bc2c1405d8196141c4ca80a50bee12b41aa853100fa0a8400c82cf04ce0172065c363079a0efc373858500a61fd2063c721095902fe23e86c6816f1d7c0418363079a0efc058835506a60c7c09882a7028902c63af83cd12d210841d6837080eb0034091405d89360d8c1e085850a0e029425688c306fa01f4438807500b9024e26f80190aee055c22b405d859a09f4168404d900a2212022c42f01421fd422a822f058100d6228804480630f341b183f50782036404b8583015e008a014c02908021d0447f8360805302dc049836300ba00c421b850b018e00d420184050052008c4d581cd0b6e02fc25740358a1610dc4b280dd03860c240af846d03ee05cc0e740298062031c05b83630e36142c21b8403080a0f6401a8383126200a4090403180ba02dc04983630fc6041c21784850a9a013406582ef0216037413a89ab010e00c4238801d01622472085c403080a021a065c36304ca11641ef81b901960e0c01481ac809b0d8c05b842f0a9a121417a81e1030206ac00482ef04ca116422a885507be046c48f8383091208bc0264107816e0eac3a480eb0ea6040e022889f09c503c616d882881db0c2423640dd8a2a045206cc5170afd033e21c854c8153122c2ab405d86c602dc06787e3040e08140ff805d085e069c054800880bb02dc1b180eb01ba0174201840501b2008a02ec87d081601744a2858281bb21f41b180b7019e1fb421c88ef07aa0dea06cc2ab08f5033e0d287f68193119c0ef40c3808a156a05bc0b70186031e40b81470a222612061c3ab07ea1072060c3af043502fe43e844f096902de05b840306c615fc1a483cd077d02f62278044816f0d8c1e680eb07ea26b2059c89f025902a617788550aa60e0204cc36307ae09842ba889f11a60e0a04bc4030e51024e1e683ab07ea205c46087e2810f0c2405940858e7a2154076801705e501ae144864c80d31a5435185990d49019e05082db0165018e28784b480bb0f1c1df8093010d00d600380230612145c41f402b801e00041fa88170e522612007c0010022025c21c843b086e003c04180b700d1003e0158001001e121c04b843900220fc41f9817f061214140868472805700040078487002200ac04c817e80570004008800f090e0b641f9806b006a008c01581650f3900d60008895012d003e0548001012e10bc21d85490a8e00441f883f303da1d64007805d00ce2254042823f004600d44138062815300441f98001012e152444a8085004605bc4a783d10672029e39588f080d3007400481ab00d1025e0008011012e121c0098049020e026628281830f3a20642098468812f004c14d89c880270004008801307ee121c02480230a0a017c172404986960d3c2364013802200040098127012e001c0d487f710160ee404c801d016e012428f8309017d025e09388e3129e00441fb81270a9a00241e887c90672025c18a83c48133008c09b823b02ee01ce184883e80d3050411d405f82d6059c237405582da05c423740138022000401082f106960d3c236848b002615343f6891c8027008400f854b11ca0ee40858904802300040088547087210ec21b8013090e017c02a80090a06014c224405f890e155c21b843b0872151c02a8487003e0084004850306a611242d582b703ae07640e340138002004421b842f087610e42a4854705521d64009805582ea0022009c001003e004c0048085089217ec11f829107a6209c00781b100aa101a008c00100220ad4243850306a6028429f853902aa09dc210841b07860ec40398370806719cc36f86890fba190a009c307127500460008013090e00cc0088003000e06a43d68023010609d41b385570aaa0ec416480b10612))) (q (q (ReplayFast.packedGroup 6 0x1940168593004200d2016c7090d461b94324868f12fa08a200dc01506d600bc03580010016003c3cb826d096e20142ba85bd056608f43ad872b078a1fac03d802d0a9a278c1f586cd00661fe400d86968067080c06484608037109c3ac8099006611843cf801a8067109c04c847708ce006c10181de8037006c15d8385051a201c2ec85d70bf2173c31780330afa111c06d8866803717cc2ec88070d050056017806b0002002c0078067112a00543cb826d0eb220142ba85bd0fd603d42a68369001215341b4880b020205fc1f9884100e500560358001112a019c005800f002a121400d84df0fd6024c2bb84570a9a18a4400401b80d6000400a8485112a002c007801b0092022a00dc06b00ce00540278007000212144f1801a806301ac0008031009f23941e2809109c100c62428007013d0056017806b0016003c0268067005e01ac000800b001e005402787eb0062029c02d4015802a2014204403180ce01ac000800b001e1fac018805b80120da4067403180d6013c00080670016003c3f587f701c2006421d880b015a0d640038099016611dc01880bb096e0cb41f583f307ee02ac1848285004627641cd80b5006a03fc277806d01aa15f402d862a816701ac000800b001e1fac21d880b000e15c419680bb12e60fcc04340a7841e1c42033c571005e01ac000800b064e019c24284e702b615d2033c06701e2224c03440678692147c389801d112a019a035c06b0c4102660058561133e01ae005806b005602cc2ba83af0672029c04c40cb843202a204fc43512c1021609f828f0cd500be01784870936000202dc54310c210ac34686a10cbe016c323402f8aaa0ec43a980cb010a1d542ab809f0ee215d4137821b11ba13140458001005e05fc16c81690f3900be4228753013e1dc404285750122237426d84c501160fdc000817f05b20fcc01780af078a10e418f40cb8aaa021446e809f098a0eac04583f700020fcc16c87370f22008a042c09f09ba131404287a8818f21a4339409f8ae215cc04f855507c600640a984150a81021624684d5010a155c2b88573013e054c1628019065e0cac22e811f0315021626a848d0a82155420a857080b7016c0f887e70fa900e621788550072021418189aa817f0b5401c40b986120cfc3bc40b7800e10ec2fe40a580de11c42fe89ab02c501d610c807481470a8c2e340438756028c1bf886d0085028e1ef895481430ec43a4409d886e2242036c6df0d5e01b434e406b87ae003a032c20d0d5101663088102807310bc2db83e108e100d634986eb0dba193c35d86a7073e0162013c03501d500961d58882802f03c444980a101d900461cc848712321d8c008800708721e9416d801709f211bc08780550969005e24389190ec600440038439004a005c3664025890e1404237810f02e602bc16c85848043002c1414017814a121c2aa83ab0aae078c48c874f0f1a1d44235802b004227342d389750af602d400b4021890e15541d5875112321d8c008800708721e9417e802b0f1a0e6c3a78039014a1b2c235855703c615ec05a8697002f1634012401386b608a2008c4870ec61d3c3a880130022005c21d8928802f121c05289190ec61d443a78555002600440108557037a06e43c180ef0f4a005c22081590a8e1c4c2a082d9082a0efa010c46d08e610ec087890902ce056429d401386120cfc01080b68023121c2aa83ab0056121c48c83990ea20044280857f0b0211cc1fe8173055d004624389190ec600443d284270f06155c0f1855507561d3c3c680a50ea2004c34b89c3016a267c01282410d221c3c374835b004d0096356835b0049004e243874f0ec615541d5878312321d443c6855703c6004c03d87a50a8e0194239810f0042059c3ce82d904e90196281850500460fdc13a4027816a267c05181970a8a17540138296802702fc05a80c701ee11c421386cd133e004c2e682970256039c403819706b6176a013c58d00d5004e2eb880701ad004624387830aae078c2aa83ab0ec624643a7878d0ea2000c0cf843b00ca11b423885010a0623ac07b8013013a0fdc00882b1004e071411e84bb00d202e403d80cb016b02d40df89888197031c05fc681017e1a4a063c561018e17342eb822501ad02e61fb83c3082e02e2063c8431396074a013c027009e025405c409d813a071413888a706aa062a04ec1bb009e02742bc40138a02121c2aa83ab014a1d441cc843b033e000c454821102b6004c13d40a5890e10bc052800701c615541d5873c816f140c2d540a5885e02dc24387631232029416e855705aa1e6c0dc854c817f163434840b7885e121c00481a101d21d2c48c80a5067e0c24057810f00dd02be02f879c814b10bc3d180b6812f2264496823480d3028418f4045801609e2018c573129a15c2014c42f090a01bc052401f81a2152c2a4806f08de143c25188730045002e01483f5003e000404b857f0c3e00c4014801f0002025c1fa80d90eba00ac110808b102e22b402284850015011601483f5003e00043ae8031008a05844c88817005603641578221011601a42bf84ef107612e405786ff0d6a1a3c3788241032e10ac06585f30622189c4c083c90add02be01885e10089028e34086550c7607c401240458052007c01583f50002088404586ca8063007c1fa80290002025c06c810c804b) (ReplayFast.packedGroup 6 0x1c14c8010800f0094003800506ca08c400688d1033a13442d9890f108e196a006c365033a0014006838306fa023c019400d85de004c2d983ab06fe0d940ce890f001a155445984970a1a143c026802280270034251889c800b0a640068007000a004c1b2819d002a1294251823702b601c438b801705d60bbc00c817909da03cc04d873509fe14ac293837f022e155c03a80c0802f0e0c1be809b0065005614c8007001a004c008c0110b59004e47484a913490036003843f001a004609d8135009a11141ef8023068e22bc1bd823100f10036003843f001a152409988e8801b0d94104823a800f001c116800d06ca0822006c3630531001e1b18299000e0d8c156825106360f541ef83c704b204d44ac82390a92053a003c02d00521b2a002c02b000a0f3400b4005802a068c01580050406081c0ff800700920092003c00503fe081c015804d0546008c00388710049001e1e688ae800b00ac0d183630a9a0eac07580bd0ab5000e0148003000e0db4006803100161b342c5836d002600141ad897d0ce2004401c4005802600f41d880310006001c00586cd0b1615ac1b6800506da000400e820300b500761b6802b0d2e000400586cd0d7e007400886c6803b031c32886350cce1fe4022828d11d9004e01e83b10062000c003800b0d9a162c2b5836d000a1b1c1dd86bf003a15b4000802b090e1efc34b846103c6004c00f85cd0c862784344401d86da00c401e83b1000e0eec0058003007615ac002801d0c4e010c2b7401f8322007c03b401d8bca1afc00e889b0c8500f600586cd0b161b1c1b68749000100c600586cd0b160db41d380010e921b1a00fc42b0d89001e00586cd0b1a1aa41b68001090a007c010400386da000c003401f80161b34008804a800f002c366858b06da1b1c00087bf00161b342c586c70052007c1b6856b09f210dc101802b000d00a6005825e803f002c3668039086e122c05487590aaa03f41d384f90f0600c416c841505160cfa00ec5e50b86195c06d863d007e07ec1bb8193036e007c01e824f0b39001e2438749074e00a43df846d08de011c4548041000e0b6c087801d015e249416c8415078501061d380fb06120cfc05c8053058a0b1c0ae8420805310dc27c809d0f06023443289350e69008621784850e9e11840104003800210bc0158003005226ec020400980120144365802f0d8d002636580090d51008630784850ea60082014c0030051017635485910d9901460058088809f002c366858900261b22023c5390a7611bc236835300be2454087403787560002009c047138a013c2c68051002601543574013809e163402883ab0b82091c0c880130caa18640fd81e710961a02009c3ab035e09143b08013006d014602783ab0b82091c0c8888f1196211c0288037836600dc4414055875617c2028c1af008a194c0f48632809f015400081af00a2013c3688759090a10bc230874f0041013e0288055000217040d784430b161b5c243812900c218fc02781fb0cb1014602a80010b161704028805b8aae121c3634051848e06440f18215042e080c3a381b3009e035401f8643090a10bc028879a80ab163435580010b82091c0c885e90f7e02840f187b50c75014639e8007017d013e123819103661d1c0d7861910b208aa026c3cd01060fdc3d9400580560012021c2470085012e3a880fc802f068c03c83630fda21dc15e8209002e0f14457802303921262020c485008101264388096808f002c36640458b7618d40f88666808700ac34b403b8d8a12f4360403986da000201ac4870ea500ce1d7890e804f0eac013855480530bfc111401f832a00ec0da401b8036011200bc1a3014500264318014800b034c41686a48007132c261800b12b6133c13b88ab08620024001800506d601fc1e0864b00860fc41fb8001090a021a004c4cf04ee10c400b800906d20a2c18e817f00860004242805500c5005e455801f002e00a4000804b004900a6071819f08621534242836301f1007e2678277006622ac26684310a3601f40128001090a007c2a683bd006a143447b806e802f133c13b843100520d8c1b38001090a00e41e184a3002d00e61fb83f3076e00d6011813900c500a6267827711560f141e0864b128e128c1f88023005200040238035004900a60038109005100d64558095099e09dc32584cd098601441d5895c806700d4019802a806b002c26584c312b500ce4558081099e0d8c1ef83c5063a23a43c2402d805a098c38b83e70ae100b62ba83e91005008601c88530149006e24b800d002a138c005894f075603ac10a80c28027021431b866703f21a02007c0eb079a0f6a006c00d01960002006c02110120004006848b0e9d003600d80010916002c0078015001a004c1028105024a1ebc05b815101e5004e15c802d0cd619f43348635018e19c40098666805b02d4366802d02560a5c2c682470d5618ec0628680805b00b4326403188de047429f402d80ba1a944e686e90d7208a434840218002002c00a8759129d006e3b28000802b0f44017806b0002002c007801507620cec2ac8789042e013200ac01b002a001403580010ae20084242842f029a1eac26f8557034e01a4018821a804300bc035800100160054002801b001e01344a9876506d615c42ba815b01be24c42f380b1019a109c15983eb13c6)) (q (ReplayFast.packedGroup 3 0x2c366858f0d8d000e005805d00031b2400380050fca00240018005000e002c366820d00021efc02b40058012003c001800b0d9a015c0038809001e00bc3658003000e003424381290c7e002c36680050d2e19bc02785cd0cb207ec00886cf13c2118434140118e960032007c00d006a001c423800f0ea60eac02c80ea801f001c010800d8002003402a8001006e0f340008363000a0dfc4d7837c801b00340008007004e211c1d58610801b0004013801b0ea50016008800d035e001401583ab001e220a008c0090052211c015400d800e19b43f2802a800f1aa400580e50011001601583630532001c1048004800f) (ReplayFast.packedGroup 0 0x2c00089bf000a1e6400140058002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2179086 : (runProg 6 (evenMask 217) (s2179086,get4 s2179086 0) p2179086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h45 h58 h59 h64 h100 h112 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u109 := (R (R (R Z4104 u36 36) u45 45) u100 100)
  have good : Claims4 f s2179086 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1407,(R u109 Z2420 109),Z3786⟩,⟨(R u109 Z616 109),Z1534,Z2660,Z4064⟩,⟨Z926,Z1783,Z2837,Z4160⟩,⟨Z1196,(R Z2167 u122 122),(R (R (R Z3259 u123 123) u125 125) u128 128),Z1196⟩⟩,⟨⟨(R u71 Z313 71),Z1433,(R (R u112 Z2485 112) u128 128),Z3866⟩,⟨Z682,Z1570,Z2722,Z4085⟩,⟨Z998,(R u6 Z1923 6),Z2857,Z998⟩,⟨(R u121 Z1252 121),Z2233,Z3320,(R u121 Z1252 121)⟩⟩,⟨⟨(R Z443 u2 2),Z1485,Z2537,Z4022⟩,⟨(R u112 Z784 112),Z1619,Z2770,(R (R Z4106 u36 36) u100 100)⟩,⟨(R Z1053 u69 69),(R u71 Z1993 71),(R Z2911 u128 128),(R Z1053 u69 69)⟩,⟨(R Z1318 u122 122),(R (R u109 Z2325 109) u125 125),Z3564,(R Z1318 u122 122)⟩⟩,⟨⟨(R Z521 u67 67),Z1514,(R Z2615 u59 59),Z4044⟩,⟨Z876,(R u65 Z1684 65),Z2797,Z4126⟩,⟨(R u7 Z1127 7),(R u121 Z2093 121),(R u57 Z3110 57),(R u7 Z1127 7)⟩,⟨(R Z1374 u123 123),(R u112 Z2368 112),Z3707,(R Z1374 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1412,(R u112 Z2462 112),Z3805⟩,⟨Z633,Z1545,Z2680,Z4070⟩,⟨Z937,(R (R Z1794 u67 67) u100 100),Z2841,Z4164⟩,⟨Z1207,(R Z2193 u59 59),(R u64 Z3265 64),Z1207⟩⟩,⟨⟨(R u65 Z402 65),Z1460,(R u57 Z2490 57),Z3877⟩,⟨(R u71 Z720 71),Z1576,Z2739,(R (R Z4090 u36 36) u100 100)⟩,⟨Z1003,(R u70 Z1944 70),Z2888,Z1003⟩,⟨(R u121 Z1260 121),Z2259,Z3339,(R u121 Z1260 121)⟩⟩,⟨⟨Z463,Z1492,(R Z2565 u58 58),Z4028⟩,⟨(R u65 Z824 65),Z1634,Z2783,(R (R Z4110 u36 36) u100 100)⟩,⟨(R u70 Z1086 70),(R u71 Z2000 71),(R u121 Z2943 121),(R u70 Z1086 70)⟩,⟨Z1322,Z2329,Z3570,Z1322⟩⟩,⟨⟨(R Z526 u67 67),Z1519,Z2627,Z4049⟩,⟨Z886,Z1710,Z2803,Z4130⟩,⟨(R u71 Z1144 71),(R u121 (R u109 Z2107 109) 121),(R u57 Z3123 57),(R u71 Z1144 71)⟩,⟨Z1378,Z2374,Z3716,Z1378⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1417,(R u112 Z2468 112),Z3833⟩,⟨(R u70 Z667 70),Z1561,Z2688,Z4075⟩,⟨(R Z947 u67 67),Z1852,Z2846,(R Z947 u67 67)⟩,⟨(R u57 Z1223 57),(R Z2217 u123 123),(R u64 Z3271 64),(R u57 Z1223 57)⟩⟩,⟨⟨(R u65 Z411 65),Z1471,(R u121 Z2519 121),Z3883⟩,⟨(R u71 Z727 71),Z1582,(R Z2750 u125 125),Z4096⟩,⟨Z1034,(R u70 Z1950 70),Z2895,Z1034⟩,⟨(R Z1291 u58 58),(R u112 Z2268 112),Z3376,(R Z1291 u58 58)⟩⟩,⟨⟨(R Z471 u66 66),Z1500,Z2579,Z4032⟩,⟨(R u65 Z832 65),(R Z1638 u128 128),Z2787,Z4116⟩,⟨(R u70 Z1095 70),Z2005,(R (R Z3076 u58 58) u59 59),(R u70 Z1095 70)⟩,⟨(R Z1346 u59 59),(R u112 (R u109 Z2358 109) 112),Z3577,(R Z1346 u59 59)⟩⟩,⟨⟨Z565,Z1525,(R Z2644 u123 123),Z4053⟩,⟨(R Z895 u66 66),Z1736,Z2807,Z4149⟩,⟨(R u71 Z1152 71),(R Z2138 u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 Z1152 71)⟩,⟨Z1383,(R u112 (R u109 Z2409 109) 112),Z3746,Z1383⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1421,(R u112 Z2479 112),Z3840⟩,⟨(R u70 Z674 70),Z1565,(R Z2697 u100 100),Z4079⟩,⟨Z973,(R u109 Z1889 109),Z2853,Z973⟩,⟨(R u57 Z1235 57),(R Z2222 u123 123),(R u64 Z3279 64),(R u57 Z1235 57)⟩⟩,⟨⟨Z424,(R Z1479 u125 125),(R u121 Z2528 121),Z4018⟩,⟨Z735,Z1586,Z2754,Z4100⟩,⟨Z1043,(R u7 Z1977 7),(R Z2906 u128 128),Z1043⟩,⟨Z1297,(R u109 Z2315 109),Z3433,Z1297⟩⟩,⟨⟨Z481,Z1510,(R Z2591 u122 122),Z4037⟩,⟨Z856,(R u65 Z1676 65),Z2792,Z4120⟩,⟨(R u70 Z1102 70),Z2064,(R (R (R Z3101 u122 122) u123 123) u128 128),(R u70 Z1102 70)⟩,⟨Z1354,(R u109 Z2362 109),Z3593,Z1354⟩⟩,⟨⟨Z579,Z1530,Z2648,Z4059⟩,⟨Z902,(R Z1744 u66 66),Z2833,Z4154⟩,⟨Z1158,Z2158,(R (R Z3210 u122 122) u128 128),Z1158⟩,⟨Z1387,(R u112 Z2414 112),Z3778,Z1387⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1408,(R u109 Z2422 109),Z3787⟩,⟨(R u109 Z622 109),Z1535,Z2674,(R (R Z4065 u36 36) u100 100)⟩,⟨Z928,Z1784,Z2838,Z4161⟩,⟨Z1198,(R Z2168 u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128),Z1198⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1450,(R (R u112 Z2486 112) u128 128),Z3868⟩,⟨(R u7 Z703 7),Z1571,Z2729,Z4086⟩,⟨Z1000,(R u70 Z1938 70),Z2858,Z1000⟩,⟨(R u121 Z1255 121),Z2239,Z3323,(R u121 Z1255 121)⟩⟩,⟨⟨Z454,Z1486,Z2541,Z4025⟩,⟨(R Z786 u72 72),Z1621,Z2780,(R (R Z4107 u36 36) u100 100)⟩,⟨(R Z1054 u69 69),(R u71 Z1994 71),(R u57 Z2926 57),(R Z1054 u69 69)⟩,⟨(R Z1319 u122 122),(R (R u109 Z2326 109) u125 125),Z3566,(R Z1319 u122 122)⟩⟩,⟨⟨(R Z522 u67 67),Z1516,(R Z2616 u59 59),Z4046⟩,⟨Z880,Z1687,Z2800,Z4127⟩,⟨(R u7 Z1129 7),(R u121 (R u109 Z2096 109) 121),(R u57 Z3112 57),(R u7 Z1129 7)⟩,⟨Z1375,(R u112 Z2369 112),Z3708,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z1413,(R u112 Z2463 112),Z3806⟩,⟨(R u6 Z650 6),Z1546,Z2682,Z4071⟩,⟨Z939,(R (R Z1795 u67 67) u100 100),Z2843,Z4165⟩,⟨(R Z1210 u72 72),(R Z2194 u59 59),(R u64 Z3266 64),(R Z1210 u72 72)⟩⟩,⟨⟨(R u65 Z403 65),Z1462,(R u57 Z2493 57),Z3880⟩,⟨(R u71 Z721 71),Z1578,Z2745,Z4091⟩,⟨Z1004,(R u70 Z1946 70),Z2889,Z1004⟩,⟨(R u121 Z1261 121),(R u112 Z2261 112),Z3351,(R u121 Z1261 121)⟩⟩,⟨⟨Z466,Z1493,Z2570,Z4029⟩,⟨(R u65 Z826 65),(R Z1635 u128 128),Z2784,(R (R Z4111 u36 36) u100 100)⟩,⟨(R u70 Z1089 70),(R u71 Z2002 71),(R u121 Z2944 121),(R u70 Z1089 70)⟩,⟨Z1334,(R (R Z2353 u45 45) u48 48),Z3572,Z1334⟩⟩,⟨⟨Z550,Z1520,Z2630,Z4050⟩,⟨Z889,Z1724,Z2804,Z4131⟩,⟨(R u71 Z1146 71),(R u121 (R u109 Z2109 109) 121),Z3158,(R u71 Z1146 71)⟩,⟨Z1379,Z2382,Z3718,Z1379⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1418,(R u112 Z2470 112),Z3835⟩,⟨(R u70 Z668 70),Z1562,Z2691,Z4076⟩,⟨(R Z948 u67 67),(R u109 Z1880 109),Z2847,(R Z948 u67 67)⟩,⟨(R u57 Z1225 57),(R Z2219 u123 123),(R u64 Z3273 64),(R u57 Z1225 57)⟩⟩,⟨⟨(R u65 Z412 65),(R Z1476 u125 125),(R u121 Z2522 121),Z4015⟩,⟨(R u71 Z729 71),Z1583,(R Z2751 u125 125),Z4097⟩,⟨Z1035,(R u70 Z1951 70),Z2897,Z1035⟩,⟨(R Z1292 u58 58),(R Z2273 u100 100),Z3382,(R Z1292 u58 58)⟩⟩,⟨⟨(R Z472 u66 66),Z1505,Z2583,Z4033⟩,⟨Z840,(R Z1639 u128 128),Z2788,Z4117⟩,⟨(R u70 Z1097 70),(R u112 Z2045 112),Z3098,(R u70 Z1097 70)⟩,⟨(R Z1347 u59 59),(R u112 (R u109 Z2359 109) 112),Z3578,(R Z1347 u59 59)⟩⟩,⟨⟨Z568,Z1526,(R Z2645 u123 123),Z4056⟩,⟨(R Z896 u66 66),(R (R Z1741 u66 66) u100 100),Z2808,Z4151⟩,⟨(R u71 Z1153 71),(R Z2140 u58 58),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z1153 71)⟩,⟨Z1384,(R u112 (R u109 Z2410 109) 112),Z3763,Z1384⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1422,(R (R u112 Z2482 112) u128 128),Z3841⟩,⟨(R u70 Z676 70),Z1566,(R Z2698 u100 100),Z4080⟩,⟨Z979,(R u109 Z1892 109),Z2854,Z979⟩,⟨(R u121 Z1246 121),Z2223,(R u64 Z3282 64),(R u121 Z1246 121)⟩⟩,⟨⟨Z431,(R Z1480 u125 125),(R u121 Z2529 121),Z4019⟩,⟨Z739,Z1587,Z2755,Z4101⟩,⟨Z1045,(R u7 Z1978 7),(R Z2907 u128 128),Z1045⟩,⟨Z1307,(R u109 Z2317 109),Z3437,Z1307⟩⟩,⟨⟨Z484,Z1511,(R Z2592 u122 122),Z4038⟩,⟨Z860,(R u65 Z1679 65),Z2793,Z4121⟩,⟨(R u70 Z1103 70),(R u57 Z2067 57),(R (R Z3102 u122 122) u123 123),(R u70 Z1103 70)⟩,⟨(R Z1370 u123 123),(R u109 Z2363 109),Z3596,(R Z1370 u123 123)⟩⟩,⟨⟨Z580,Z1531,Z2651,Z4061⟩,⟨Z905,(R (R Z1745 u66 66) u100 100),Z2834,Z4156⟩,⟨Z1191,Z2161,Z3211,Z1191⟩,⟨Z1389,(R u112 Z2416 112),Z3780,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1410,(R u109 Z2424 109),Z3789⟩,⟨(R u109 Z625 109),Z1538,Z2675,Z4066⟩,⟨Z933,Z1786,Z2839,Z4162⟩,⟨Z1200,Z2170,(R (R Z3262 u123 123) u128 128),Z1200⟩⟩,⟨⟨(R u65 Z396 65),Z1451,(R (R u112 Z2487 112) u128 128),Z3875⟩,⟨(R u71 Z714 71),Z1573,Z2730,Z4088⟩,⟨Z1001,(R u70 Z1940 70),Z2859,Z1001⟩,⟨(R u121 Z1257 121),Z2252,Z3331,(R u121 Z1257 121)⟩⟩,⟨⟨Z457,Z1487,(R Z2562 u58 58),Z4026⟩,⟨(R u1 Z798 1),Z1624,Z2781,(R (R Z4108 u36 36) u100 100)⟩,⟨(R Z1056 u69 69),(R u71 Z1997 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z1056 u69 69)⟩,⟨(R Z1320 u122 122),(R (R u109 Z2327 109) u125 125),Z3568,(R Z1320 u122 122)⟩⟩,⟨⟨(R Z524 u67 67),Z1517,(R Z2618 u59 59),Z4047⟩,⟨Z882,Z1693,Z2801,Z4128⟩,⟨(R u71 Z1139 71),(R u121 Z2098 121),(R u57 Z3116 57),(R u71 Z1139 71)⟩,⟨Z1376,(R u112 Z2371 112),Z3710,Z1376⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1414,(R u112 Z2465 112),Z3823⟩,⟨(R u70 Z661 70),Z1547,Z2684,Z4072⟩,⟨Z942,(R (R Z1796 u67 67) u100 100),Z2844,Z4166⟩,⟨Z1216,Z2201,(R u64 Z3268 64),Z1216⟩⟩,⟨⟨(R u65 Z405 65),Z1466,(R u57 Z2499 57),Z3881⟩,⟨(R u71 Z723 71),Z1579,(R Z2747 u125 125),Z4092⟩,⟨Z1019,(R u70 Z1947 70),Z2891,Z1019⟩,⟨Z1263,(R u112 Z2262 112),Z3372,Z1263⟩⟩,⟨⟨(R Z468 u66 66),Z1494,Z2571,Z4030⟩,⟨(R u65 Z828 65),(R Z1636 u128 128),Z2785,(R (R Z4112 u36 36) u100 100)⟩,⟨(R u70 Z1091 70),(R u71 Z2003 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 Z1091 70)⟩,⟨(R Z1344 u59 59),(R u112 (R u109 Z2356 109) 112),Z3574,(R Z1344 u59 59)⟩⟩,⟨⟨Z551,Z1522,(R Z2641 u123 123),(R (R Z4051 u36 36) u100 100)⟩,⟨(R Z892 u66 66),Z1725,Z2805,Z4147⟩,⟨(R u71 Z1148 71),Z2117,(R u64 Z3174 64),(R u71 Z1148 71)⟩,⟨Z1380,Z2399,Z3719,Z1380⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1419,(R u112 Z2472 112),Z3837⟩,⟨(R u70 Z670 70),Z1563,(R Z2694 u100 100),Z4077⟩,⟨(R Z949 u67 67),(R u109 Z1883 109),Z2849,(R Z949 u67 67)⟩,⟨(R u57 Z1226 57),(R Z2220 u123 123),(R u64 Z3275 64),(R u57 Z1226 57)⟩⟩,⟨⟨Z417,(R Z1477 u125 125),(R u121 Z2523 121),Z4016⟩,⟨(R u71 Z730 71),Z1584,(R Z2752 u125 125),Z4098⟩,⟨Z1039,Z1952,Z2901,Z1039⟩,⟨(R Z1293 u58 58),(R u109 Z2304 109),Z3384,(R Z1293 u58 58)⟩⟩,⟨⟨(R Z473 u66 66),Z1508,(R Z2588 u122 122),Z4035⟩,⟨Z845,(R u65 Z1670 65),Z2790,Z4118⟩,⟨(R u70 Z1099 70),(R u112 Z2051 112),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u70 Z1099 70)⟩,⟨(R Z1348 u59 59),(R u109 Z2360 109),Z3579,(R Z1348 u59 59)⟩⟩,⟨⟨Z569,Z1528,(R Z2646 u123 123),Z4057⟩,⟨(R Z897 u66 66),(R (R Z1742 u66 66) u100 100),Z2811,Z4152⟩,⟨(R u71 Z1155 71),(R Z2141 u58 58),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z1155 71)⟩,⟨Z1385,(R u112 (R u109 Z2411 109) 112),Z3775,Z1385⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1425,(R u112 Z2483 112),Z3859⟩,⟨(R u70 Z677 70),Z1567,Z2700,Z4083⟩,⟨Z982,(R u109 Z1895 109),Z2855,Z982⟩,⟨(R u121 Z1249 121),Z2226,Z3317,(R u121 Z1249 121)⟩⟩,⟨⟨Z433,Z1481,(R u121 Z2531 121),(R (R Z4020 u36 36) u100 100)⟩,⟨(R u112 Z775 112),Z1589,Z2758,(R (R Z4102 u36 36) u100 100)⟩,⟨Z1048,(R u71 Z1988 71),(R Z2909 u128 128),Z1048⟩,⟨Z1309,(R u109 Z2320 109),Z3515,Z1309⟩⟩,⟨⟨Z503,Z1512,(R Z2593 u122 122),Z4041⟩,⟨Z873,(R u65 Z1681 65),Z2794,Z4122⟩,⟨Z1105,(R u57 Z2078 57),(R (R Z3104 u122 122) u128 128),Z1105⟩,⟨(R Z1371 u123 123),(R u109 Z2365 109),Z3598,(R Z1371 u123 123)⟩⟩,⟨⟨(R u109 Z610 109),Z1532,Z2652,Z4062⟩,⟨Z907,Z1746,Z2835,Z4157⟩,⟨Z1193,(R Z2164 u122 122),(R Z3237 u59 59),Z1193⟩,⟨Z1402,(R u112 Z2418 112),Z3783,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1411,Z2425,Z3801⟩,⟨(R Z627 u69 69),Z1541,Z2678,Z4067⟩,⟨Z935,Z1789,Z2840,Z4163⟩,⟨Z1204,(R Z2191 u59 59),(R (R Z3263 u123 123) u125 125),Z1204⟩⟩,⟨⟨(R u65 Z399 65),Z1457,Z2488,Z3876⟩,⟨(R u71 Z717 71),Z1575,Z2736,Z4089⟩,⟨Z1002,(R u70 Z1941 70),Z2886,Z1002⟩,⟨(R u121 Z1258 121),(R u112 Z2255 112),Z3335,(R u121 Z1258 121)⟩⟩,⟨⟨Z460,Z1488,(R Z2563 u58 58),Z4027⟩,⟨(R u65 Z821 65),Z1630,Z2782,(R (R Z4109 u36 36) u100 100)⟩,⟨(R u6 Z1071 6),(R u71 Z1999 71),(R u121 Z2942 121),(R u6 Z1071 6)⟩,⟨(R Z1321 u122 122),(R (R u109 Z2328 109) u125 125),Z3569,(R Z1321 u122 122)⟩⟩,⟨⟨(R Z525 u67 67),Z1518,Z2624,Z4048⟩,⟨Z884,Z1701,Z2802,Z4129⟩,⟨(R u71 Z1142 71),(R u121 (R u109 Z2102 109) 121),(R u57 Z3118 57),(R u71 Z1142 71)⟩,⟨Z1377,Z2372,Z3713,Z1377⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1416,(R u112 Z2466 112),Z3830⟩,⟨(R u70 Z664 70),Z1553,Z2686,Z4073⟩,⟨(R Z945 u67 67),(R (R Z1797 u67 67) u100 100),Z2845,Z4167⟩,⟨(R u57 Z1220 57),Z2209,(R u64 Z3269 64),(R u57 Z1220 57)⟩⟩,⟨⟨(R u65 Z409 65),Z1468,(R u121 Z2516 121),Z3882⟩,⟨(R u71 Z726 71),Z1581,(R Z2748 u125 125),Z4095⟩,⟨Z1032,(R u70 Z1949 70),Z2892,Z1032⟩,⟨Z1269,Z2265,Z3373,Z1269⟩⟩,⟨⟨(R Z469 u66 66),Z1499,Z2573,Z4031⟩,⟨(R u65 Z830 65),(R Z1637 u128 128),Z2786,Z4113⟩,⟨(R u70 Z1093 70),(R u71 Z2004 71),Z3052,(R u70 Z1093 70)⟩,⟨(R Z1345 u59 59),(R u112 (R u109 Z2357 109) 112),Z3575,(R Z1345 u59 59)⟩⟩,⟨⟨Z559,Z1523,(R Z2642 u123 123),Z4052⟩,⟨(R Z894 u66 66),Z1727,Z2806,Z4148⟩,⟨(R u71 Z1150 71),Z2126,(R Z3183 u58 58),(R u71 Z1150 71)⟩,⟨Z1381,Z2401,Z3722,Z1381⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1420,(R u112 Z2474 112),Z3839⟩,⟨(R u70 Z673 70),Z1564,(R Z2696 u100 100),(R (R Z4078 u36 36) u100 100)⟩,⟨(R Z950 u67 67),(R u109 Z1886 109),Z2850,(R Z950 u67 67)⟩,⟨(R u57 Z1229 57),(R Z2221 u123 123),(R u64 Z3277 64),(R u57 Z1229 57)⟩⟩,⟨⟨Z421,(R Z1478 u125 125),(R u121 Z2525 121),Z4017⟩,⟨(R u71 Z732 71),Z1585,Z2753,Z4099⟩,⟨Z1041,(R u7 Z1976 7),Z2904,Z1041⟩,⟨(R Z1295 u58 58),(R u109 Z2313 109),Z3417,(R Z1295 u58 58)⟩⟩,⟨⟨Z480,Z1509,(R Z2589 u122 122),(R (R Z4036 u36 36) u100 100)⟩,⟨Z854,(R u65 Z1673 65),Z2791,Z4119⟩,⟨(R u70 Z1100 70),(R (R Z2060 u72 72) u100 100),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u70 Z1100 70)⟩,⟨Z1353,(R u109 Z2361 109),Z3591,Z1353⟩⟩,⟨⟨Z578,Z1529,Z2647,Z4058⟩,⟨Z898,(R (R Z1743 u66 66) u100 100),Z2817,Z4153⟩,⟨(R u71 Z1156 71),(R Z2142 u58 58),(R (R Z3209 u122 122) u125 125),(R u71 Z1156 71)⟩,⟨Z1386,(R u112 (R u109 Z2412 109) 112),Z3776,Z1386⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1428,(R (R u112 Z2484 112) u128 128),Z3861⟩,⟨(R u70 Z679 70),Z1569,Z2721,Z4084⟩,⟨Z988,(R Z1901 u69 69),Z2856,Z988⟩,⟨(R u121 Z1251 121),Z2227,Z3319,(R u121 Z1251 121)⟩⟩,⟨⟨Z437,Z1482,(R u121 Z2532 121),Z4021⟩,⟨(R u112 Z781 112),Z1614,Z2764,(R (R Z4103 u36 36) u100 100)⟩,⟨(R Z1051 u69 69),(R u71 Z1991 71),(R Z2910 u128 128),(R Z1051 u69 69)⟩,⟨(R Z1317 u122 122),(R (R u109 Z2323 109) u125 125),Z3563,(R Z1317 u122 122)⟩⟩,⟨⟨Z510,Z1513,Z2594,Z4043⟩,⟨Z875,(R u65 Z1682 65),Z2796,Z4125⟩,⟨(R u7 Z1120 7),(R u57 Z2080 57),(R u57 Z3106 57),(R u7 Z1120 7)⟩,⟨(R Z1372 u123 123),(R u112 Z2366 112),Z3620,(R Z1372 u123 123)⟩⟩,⟨⟨(R u109 Z613 109),Z1533,Z2654,Z4063⟩,⟨Z925,Z1763,Z2836,Z4158⟩,⟨Z1194,(R Z2166 u122 122),(R (R (R Z3258 u123 123) u125 125) u128 128),Z1194⟩,⟨Z1405,(R u109 Z2419 109),Z3784,Z1405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2179086 ok2179086)
