import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2472829 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 4722911482203211497528) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 12214501430) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405471) (lf 68725718556749)) (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 16912449636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 4280131071041755430948)) (node (node (lf 18143619768341) (lf 688133) (lf 18143619768341) (lf 18143619768341)) (lf 4353683833214512447510) (lf 14027432133) (lf 1071986469458690218)) (node (node (lf 6375858207) (lf 13422960712) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 52232775720983) (lf 4722875450107926216752))) (node (node (node (lf 565253) (lf 8255266875) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 4722659249834531618848) (lf 6376087583)) (node (node (lf 10403111059) (lf 3178785) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 1646665) (lf 127008828350631)) (node (node (lf 7969822186296669536392) (lf 16912449541) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558581) (lf 16040730831) (lf 68727060930637)) (node (node (lf 10625473221738958618640) (lf 16644186232) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738221977645) (lf 972895731106496662) (lf 8892402629997261095088))) (node (node (node (lf 79791760605864921497911300) (lf 139104060407996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053937981860438178) (lf 119860189937736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869298094524989600) (lf 14967054497)) (node (node (lf 99516339626131) (lf 3277149) (lf 99516339626131) (lf 99516339626131)) (lf 12550824099) (lf 7969930299079227113608) (lf 66527500754985)) (node (node (lf 120409073868947) (lf 13422362631) (lf 120409073868947) (lf 120409073868947)) (lf 35737953443865) (lf 132505178595529) (lf 1135039063399170220)) (node (node (lf 11476983971) (lf 136349643374616) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 14564384921) (lf 679987))) (node (node (node (lf 1679493) (lf 70926889590849) (lf 1679493) (lf 1679493)) (node (lf 3288719399) (lf 14362116182) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 87421443301523) (lf 1089553) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447603) (lf 129207314800843) (lf 136355549880550)) (node (node (lf 14832345243) (lf 16644104312) (lf 14832345243) (lf 14832345243)) (lf 1116998273120780440) (lf 14430134419) (lf 132507192058063)) (node (node (lf 810742502000967812) (lf 100067638165556) (lf 810742502000967812) (lf 810742502000967812)) (lf 35738356244511) (lf 121510733373595) (lf 991351)))) (node (node (node (node (lf 1597573) (lf 16711876792) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 126456051843126) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 105015911309471) (lf 16980353243)) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (node (lf 62125695672361) (lf 138553901154406) (lf 62125695672361) (lf 62125695672361)) (lf 118211393167559) (lf 4280131071041755185188)) (node (node (lf 48932092846103) (lf 14630469637) (lf 48932092846103) (lf 48932092846103)) (lf 101717107957911) (lf 15906480325) (lf 1941613)) (node (node (lf 12819112095) (lf 14362484822) (lf 12819112095) (lf 12819112095)) (lf 846779546229620890) (lf 4353854987594686316566) (lf 4722875449008145956912))) (node (node (node (lf 1613957) (lf 70926889492573) (lf 1613957) (lf 1613957)) (node (lf 10994736874783114616866) (lf 109964048269376) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389105) (lf 14967070935)) (node (node (lf 14161240211) (lf 3227943) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 3837319124235667931144) (lf 1044962122311188646)) (node (node (lf 50031738724379) (lf 10200743943) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 14966972615) (lf 110016382146554406048989228)) (node (node (lf 10805829785) (lf 98966247473176) (lf 10805829785) (lf 10805829785)) (lf 68723839311901) (lf 48934106603593) (lf 974965))) (node (node (node (lf 368657) (lf 576527830432464958) (lf 368657) (lf 368657)) (node (lf 7315365933) (lf 131954818023496) (lf 7315365933) (lf 7315365933)) (lf 13624713411) (lf 14832771233)) (node (node (lf 810733704834072708) (lf 3342701) (lf 810733704834072708) (lf 810733704834072708)) (lf 31339638579237) (lf 8560262142083443753096) (lf 62129454227497)) (node (node (lf 981886983952621714) (lf 14362001415) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719541) (lf 16174948557) (lf 7584211047)) (node (node (lf 8338730055520019054755) (lf 12482723880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472877) (lf 16711885001) (lf 1728691))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449468967) (lf 136353804124246) (lf 7449468967) (lf 7449468967)) (lf 55531042086981) (lf 7181459523)) (node (node (lf 118208171548823) (lf 327685) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447573) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 12684861589) (lf 10201735192) (lf 12684861589) (lf 12684861589)) (lf 4501284810151336230938) (lf 51133264076869) (lf 1080995317913796814)) (node (node (lf 1368103) (lf 12080283700) (lf 1368103) (lf 1368103)) (lf 4362592303) (lf 120410684874907) (lf 974951)))) (node (node (node (node (lf 1335443) (lf 1024123) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 138550679928886) (lf 57728185999399) (lf 57728185999399)) (lf 864796144030826654) (lf 16980353229)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (node (lf 106114751783085) (lf 136355548954736) (lf 106114751783085) (lf 106114751783085)) (lf 127007486173379) (lf 4353900032388126785574)) (node (node (lf 101715094462613) (lf 15435874309) (lf 101715094462613) (lf 101715094462613)) (lf 105015642841239) (lf 5436465223) (lf 68726792478821)) (node (node (lf 14966579355) (lf 1187940) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 122610110881943) (lf 132507192074449))) (node (node (node (lf 319495) (lf 4722929499901061333084) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 12885721152) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 14967038111)) (node (node (lf 46730922074131) (lf 3178801) (lf 46730922074131) (lf 46730922074131)) (lf 3959840787) (lf 128107132035271) (lf 62129454243941)) (node (node (lf 87421711769747) (lf 12080021511) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136297) (lf 1712209) (lf 139104127639757)) (node (node (lf 12953329817) (lf 109961363914776) (lf 12953329817) (lf 12953329817)) (lf 106115557187765) (lf 48934106505241) (lf 958515))) (node (node (node (lf 368669) (lf 549504033107984446) (lf 368669) (lf 368669)) (node (lf 15906218155) (lf 14630469716) (lf 15906218155) (lf 15906218155)) (lf 14161600707) (lf 122060556402848)) (node (node (lf 30238650343447) (lf 3187075) (lf 30238650343447) (lf 30238650343447)) (lf 29140480991253) (lf 113813212455107) (lf 66528037642313)) (node (node (lf 4093911069) (lf 1106020) (lf 4093911069) (lf 4093911069)) (lf 136902151184567) (lf 5839167571) (lf 7449960527)) (node (node (lf 55528894275619) (lf 14362001448) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 1117012018962432152) (lf 8121131093))) (node (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 112163408068740) (lf 15504007331)) (node (node (lf 118209782145171) (lf 12214255621) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163571348) (lf 7315529805) (lf 4501501009324950700074)) (node (node (lf 1302559) (lf 12080783412) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 4280059004650550607940) (lf 1076488969238724782)) (node (node (lf 56628003282983) (lf 126455917625396) (lf 56628003282983) (lf 56628003282983)) (lf 4228341815) (lf 990912328639266970) (lf 7986798647)))) (node (node (node (node (lf 1089541) (lf 1007723) (lf 1089541) (lf 1089541)) (node (lf 3837138962656239321096) (lf 117660227125306) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 2398355985748246003744) (lf 52232909938767)) (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (lf 864788446912544912) (lf 8486430125394151096454) (lf 131407277777095)) (node (node (lf 101715631349897) (lf 16107044869) (lf 101715631349897) (lf 101715631349897)) (lf 828762948696850582) (lf 7449862223) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 15704662122) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 118211661586583) (lf 132507057660081))) (node (node (node (lf 1368199) (lf 139104127525053) (lf 1368199) (lf 1368199)) (node (lf 129204361715875) (lf 136352327729216) (lf 129204361715875) (lf 129204361715875)) (lf 869299194305118384) (lf 14967087321)) (node (node (lf 46732801155093) (lf 3277119) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 128107668906181) (lf 66528037642343)) (node (node (lf 120407060603027) (lf 12482723847) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 114912858317001) (lf 1135039063399416012)) (node (node (lf 11208532131) (lf 10201366552) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 66526426865689) (lf 1007699))) (node (node (node (lf 1417361) (lf 8658034801) (lf 1417361) (lf 1417361)) (node (lf 12684992677) (lf 16107044948) (lf 12684992677) (lf 12684992677)) (lf 8338874188302428700867) (lf 1859683)) (node (node (lf 47832447049751) (lf 1089543) (lf 47832447049751) (lf 47832447049751)) (lf 4279914871868140961812) (lf 129206375243971) (lf 136905372803303)) (node (node (lf 6241624093) (lf 15704580202) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 6107619411) (lf 110620845065368920025317422)) (node (node (lf 55528894341157) (lf 15704342568) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 122610379350219) (lf 8389566517))) (node (node (node (lf 1302663) (lf 3227913) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 15435874404) (lf 16040452267) (lf 16040452267)) (lf 56629748359235) (lf 59930162520133)) (node (node (lf 7896026202252887867526) (lf 12885426181) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 14027432139) (lf 131407411962059)) (node (node (lf 4228112411) (lf 12483436602) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 4280059003001081724948) (lf 70926084202545)) (node (node (lf 88858040197222780681601030) (lf 138550545711156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228309023) (lf 68725718605909) (lf 4722911483303528562744))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136904835801273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372719) (lf 68725718556701)) (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (lf 113812943986883) (lf 3984965149814424109092)) (node (node (lf 18143619768329) (lf 1089620) (lf 18143619768329) (lf 18143619768329)) (lf 4353710855362368028694) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 3468267126628559306774) (lf 688145) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 855787295844221098) (lf 4353854988144777773126) (lf 4169459615997977296944))) (node (node (node (lf 1122437) (lf 8255135803) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 131953878499386) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 6376054863)) (node (node (lf 12013723795) (lf 3277089) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 7969822190145161576584) (lf 16912523388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813353) (lf 13893198023) (lf 68727060930605)) (node (node (lf 10625612834976808796176) (lf 16912449553) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738221977629) (lf 999917878962077846) (lf 1085498367919390896))) (node (node (node (lf 684626317392527492) (lf 139104060407996) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053944579064430763) (lf 13422592072) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 14966988961)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 8560226109437932765320) (lf 57731273269289)) (node (node (lf 837756402579759250) (lf 13422878792) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023593) (lf 16174948559) (lf 1957999)) (node (node (lf 12013854883) (lf 138548666662936) (lf 12013854883) (lf 12013854883)) (lf 106115557138605) (lf 136903762043081) (lf 4501537042519412064306))) (node (node (node (lf 1417373) (lf 70926889525313) (lf 1417373) (lf 1417373)) (node (lf 4228259887) (lf 126458199326806) (lf 4228259887) (lf 4228259887)) (lf 46734412161093) (lf 7181492323)) (node (node (lf 100615582834835) (lf 1187973) (lf 100615582834835) (lf 100615582834835)) (lf 101716973740197) (lf 129207314768067) (lf 131957033582792)) (node (node (lf 10805813397) (lf 16912449543) (lf 10805813397) (lf 10805813397)) (lf 1116998273120764056) (lf 14698569923) (lf 132507192058031)) (node (node (lf 94569074278532) (lf 102266661453876) (lf 94569074278532) (lf 94569074278532)) (lf 4362592315) (lf 122610245066955) (lf 8121147495)))) (node (node (node (node (lf 1204359) (lf 136904768684216) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 128655075131446) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 864796144299327662) (lf 14832853149)) (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (node (lf 62126769446957) (lf 131957099724906) (lf 62126769446957) (lf 62126769446957)) (lf 127007486189767) (lf 1892455)) (node (node (lf 3246879172297385738248) (lf 14630821978) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 105015777091751) (lf 15906611405) (lf 62129722712165)) (node (node (lf 14966595743) (lf 14630469649) (lf 14966595743) (lf 14966595743)) (lf 855786745484361882) (lf 119311441748167) (lf 132507192107241))) (node (node (node (lf 1105927) (lf 70926889492541) (lf 1105927) (lf 1105927)) (node (lf 96218878664867) (lf 12885590080) (lf 96218878664867) (lf 96218878664867)) (lf 106115691389089) (lf 14967070927)) (node (node (lf 7748434236364146507923) (lf 3309863) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405347) (lf 3837319128084159971336) (lf 1071984270166769830)) (node (node (lf 50031738740763) (lf 10201653272) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 16040714439) (lf 139104396091627)) (node (node (lf 12953329823) (lf 100065759117336) (lf 12953329823) (lf 12953329823)) (lf 68723570810925) (lf 66526426882133) (lf 1007733))) (node (node (node (lf 630801) (lf 576527830432333886) (lf 630801) (lf 630801)) (node (lf 11879686315) (lf 136352864600136) (lf 11879686315) (lf 11879686315)) (lf 14161584323) (lf 14564335777)) (node (node (lf 810733705035423876) (lf 3285391) (lf 810733705035423876) (lf 810733705035423876)) (lf 31339638579221) (lf 1663051) (lf 66527500738633)) (node (node (lf 1286173) (lf 14362402902) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 16174948553) (lf 7584211023)) (node (node (lf 1351717) (lf 12885426216) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 14564270233) (lf 15168323762))) (node (node (node (lf 253969) (lf 3195139) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 138552827412566) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 7181459491)) (node (node (lf 118209782161559) (lf 1089576) (lf 118209782161559) (lf 118209782161559)) (lf 101716973625493) (lf 1053962173263995074) (lf 61030211084331)) (node (node (lf 14832345237) (lf 327697) (lf 14832345237) (lf 14832345237)) (lf 4501284810151336165402) (lf 51133264076821) (lf 1080995317913796782)) (node (node (lf 30239321546787) (lf 117659824472116) (lf 30239321546787) (lf 30239321546787)) (lf 4362592287) (lf 999920078253867210) (lf 974935)))) (node (node (node (node (lf 1597587) (lf 8389615723) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 105565599039546) (lf 26940786647049) (lf 26940786647049)) (lf 860289795624386718) (lf 16980353181)) (node (node (lf 1450129) (lf 3227925) (lf 1450129) (lf 1450129)) (node (lf 132503030849709) (lf 138554572243056) (lf 132503030849709) (lf 132503030849709)) (lf 127008023044291) (lf 4353927054535982366758)) (node (node (lf 101715631349911) (lf 15436128358) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 6376005711) (lf 59930565189709)) (node (node (lf 12819095703) (lf 15435874321) (lf 12819095703) (lf 12819095703)) (lf 35738222026781) (lf 119311441649815) (lf 132507192074417))) (node (node (node (lf 581639) (lf 4722929499901061333052) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 126456722931776) (lf 129204227498147) (lf 129204227498147)) (lf 106115557105825) (lf 122610245099727)) (node (node (lf 46732801122323) (lf 3211569) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 114912455614601) (lf 66527500755045)) (node (node (lf 102815008792731) (lf 12080701492) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 62127843418185) (lf 139104127639725)) (node (node (lf 7084274890716363292816) (lf 10201235480) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 66526426882073) (lf 1007735))) (node (node (node (lf 630829) (lf 8658067577) (lf 630829) (lf 630829)) (node (lf 11879686309) (lf 819284) (lf 11879686309) (lf 11879686309)) (lf 15235342531) (lf 122060556337312)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (lf 31339638464533) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 6241394717) (lf 15435874311) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 6107603027) (lf 7449960495)) (node (node (lf 29140078370853) (lf 14630469672) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 1794139) (lf 8121131061))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 131956025983066) (lf 16040468655) (lf 16040468655)) (lf 112163609419908) (lf 15772442819)) (node (node (lf 118209782210711) (lf 12214902838) (lf 118209782210711) (lf 118209782210711)) (lf 828761849185206420) (lf 7315497029) (lf 131407546245323)) (node (node (lf 2214846487) (lf 12214255633) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 3394597273064513765396) (lf 1974385)) (node (node (lf 56628540153895) (lf 128654940913716) (lf 56628540153895) (lf 56628540153895)) (lf 4228341807) (lf 999919527894007962) (lf 7986667575)))) (node (node (node (node (lf 73733) (lf 1007707) (lf 73733) (lf 73733)) (node (lf 3837174991453258285064) (lf 119859250413626) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4722659250934311747632) (lf 6376087639)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328720) (lf 8486466154191170060422) (lf 131407277777063)) (node (node (lf 6789122479188201341064) (lf 16107217008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 14027448523) (lf 68727060930661)) (node (node (lf 1318945) (lf 16107044881) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 122609976533143) (lf 132506789224625))) (node (node (node (lf 1630343) (lf 16980476124) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 138551351017536) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305118368) (lf 14967087313)) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 128106595131529) (lf 62129454243913)) (node (node (lf 120409073885339) (lf 12483354682) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 14027448525) (lf 1135039063399415980)) (node (node (lf 11476967587) (lf 126454038577176) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 66526426767385) (lf 1007667))) (node (node (node (lf 1679505) (lf 8658034753) (lf 1679505) (lf 1679505)) (node (lf 15906218149) (lf 16643981396) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 6913040483)) (node (node (lf 84022336846697872777953286) (lf 1106053) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4279896855820162596884) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 10805813403) (lf 16107044871) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 5839151171) (lf 132507192090855)) (node (node (lf 88253503491431971867082756) (lf 16107044904) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 122610379350171) (lf 7852564565))) (node (node (node (lf 1433735) (lf 3178765) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 15704342628) (lf 12819226791) (lf 12819226791)) (lf 56630151028807) (lf 59930430971973)) (node (node (lf 7896026205551489900678) (lf 12885991488) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307581975) (lf 13758980293) (lf 131407411765419)) (node (node (lf 6375596059) (lf 12885426193) (lf 6375596059) (lf 6375596059)) (lf 105015911276715) (lf 4280059004650550493204) (lf 62129856716849)) (node (node (lf 88859811120685952352403462) (lf 102266795671606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96111964126363120197550110) (lf 51133398294557) (lf 4722911483303528431672))))) (node (node (node (node (node (lf 1204357) (lf 16712007896) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 119858981978166) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691372703) (lf 12839352759550854397980)) (node (node (lf 927837191354318982) (lf 3326221) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 35737416622121) (lf 131956831289446) (lf 35737416622121) (lf 35737416622121)) (lf 118210990497987) (lf 4280113054993776934948)) (node (node (lf 31338296188951) (lf 14362001413) (lf 31338296188951) (lf 31338296188951)) (lf 4353710854812276670486) (lf 15906513101) (lf 1062978719843958954)) (node (node (lf 10805829787) (lf 1187924) (lf 10805829787) (lf 10805829787)) (lf 855787295844221082) (lf 4353854988144777773078) (lf 4722875450107926020144))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 136351925076026) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 6376054815)) (node (node (lf 14161207443) (lf 3195173) (lf 14161207443) (lf 14161207443)) (lf 3557187619) (lf 57729259987013) (lf 1071984270166999238)) (node (node (lf 7969822190145161560200) (lf 1105937) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 14966972619) (lf 68726792429645)) (node (node (lf 88521357631641) (lf 16912621692) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311925) (lf 999917328870719638) (lf 1085498367650955440))) (node (node (node (lf 900799099506311300) (lf 8657952863) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288703013) (lf 126457259802696) (lf 3288703013) (lf 3288703013)) (lf 6644342851) (lf 14832836817)) (node (node (lf 702645114753925252) (lf 3342687) (lf 702645114753925252) (lf 702645114753925252)) (lf 6863008549520194945170) (lf 8560262138234951729288) (lf 66528037642341)) (node (node (lf 981871590655615122) (lf 688135) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023577) (lf 14027432137) (lf 62129856929895)) (node (node (lf 15235080355) (lf 12080021544) (lf 15235080355) (lf 15235080355)) (lf 106115557138589) (lf 119311441666201) (lf 1859795))) (node (node (node (lf 1679517) (lf 70926621089857) (lf 1679517) (lf 1679517)) (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (lf 55530505183301) (lf 6913024067)) (node (node (lf 118207768879251) (lf 10200743941) (lf 118207768879251) (lf 118207768879251)) (lf 103915996995733) (lf 981897982156300482) (lf 136355080093896)) (node (node (lf 12684894365) (lf 16912539772) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 14698569875) (lf 131407411994831)) (node (node (lf 98967120789636) (lf 105565196386356) (lf 98967120789636) (lf 98967120789636)) (lf 35738356211743) (lf 122610245066907) (lf 8121147479)))) (node (node (node (node (lf 1335431) (lf 136904768684216) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 131953610063926) (lf 31338833174565) (lf 31338833174565)) (lf 864796144299327646) (lf 139103053766861)) (node (node (lf 663569) (lf 3260687) (lf 663569) (lf 663569)) (node (lf 62126769446953) (lf 136355146301546) (lf 62126769446953) (lf 62126769446953)) (lf 127008023060679) (lf 4353927054535982596166)) (node (node (lf 3246879176145877762056) (lf 819205) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 105015777091735) (lf 8707854109071898132676) (lf 68727060930667)) (node (node (lf 10671579287) (lf 14630920282) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 119311441748119) (lf 132507192107217))) (node (node (node (lf 73735) (lf 70926889361469) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 117660629778496) (lf 102816082665643) (lf 102816082665643)) (lf 106115691323553) (lf 14967070879)) (node (node (lf 1220629) (lf 3195179) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 3837319128084159954952) (lf 1071983720075411622)) (node (node (lf 50031738707987) (lf 327687) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023607) (lf 16040845519) (lf 132507057873101)) (node (node (lf 10805813401) (lf 102264782405656) (lf 10805813401) (lf 10805813401)) (lf 68723570810909) (lf 48934106603545) (lf 958563))) (node (node (node (lf 237573) (lf 576527829895462974) (lf 237573) (lf 237573)) (node (lf 11611234469) (lf 138551887888456) (lf 11611234469) (lf 11611234469)) (lf 15235326147) (lf 122060556402896)) (node (node (lf 1237015) (lf 3342703) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 58829979623499) (lf 66527500738601)) (node (node (lf 6241361947) (lf 14630838362) (lf 6241361947) (lf 6241361947)) (lf 136901614297269) (lf 8855378520966094717072) (lf 7584210991)) (node (node (lf 29139809902627) (lf 13422362664) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 16711884953) (lf 8389599349))) (node (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 14630551642) (lf 11879702699) (lf 11879702699)) (lf 918844288368394372) (lf 15772475619)) (node (node (lf 100615985488019) (lf 12080021509) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 5436448837) (lf 59930565173291)) (node (node (lf 14832607389) (lf 1187880) (lf 14832607389) (lf 14832607389)) (lf 4501275802401721630746) (lf 48933972254741) (lf 1080995317913600174)) (node (node (lf 56627600613411) (lf 119858847760436) (lf 56627600613411) (lf 56627600613411)) (lf 34638576148527) (lf 999920078253867162) (lf 974903)))) (node (node (node (node (lf 1597603) (lf 8389615707) (lf 1597603) (lf 1597603)) (node (lf 2066251531580122365960) (lf 109963645616186) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1581121) (lf 1135028616763637916)) (node (node (lf 1712273) (lf 3162391) (lf 1712273) (lf 1712273)) (node (lf 132504104607919) (lf 138555109113976) (lf 132504104607919) (lf 132504104607919)) (lf 127008023109831) (lf 128108608643271)) (node (node (lf 101715094462601) (lf 15704342533) (lf 101715094462601) (lf 101715094462601)) (lf 855785096552530086) (lf 7449747535) (lf 59930565189677)) (node (node (lf 14966579351) (lf 15436226662) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 122609976631495) (lf 132507057856721))) (node (node (node (lf 1122439) (lf 4722929499901061201980) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 128655746220096) (lf 129205167038635) (lf 129205167038635)) (lf 106115288670369) (lf 122610245099679)) (node (node (lf 29139004497941) (lf 3260721) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 128107668906183) (lf 57731273498697)) (node (node (lf 120407194837147) (lf 12214255623) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 12396576851988690042896) (lf 139104396091597)) (node (node (lf 1335331) (lf 117657945423896) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 66526426865737) (lf 974899))) (node (node (node (lf 9887797121271134814212) (lf 8658067569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12685025453) (lf 15435874388) (lf 12685025453) (lf 12685025453)) (lf 14161633475) (lf 122060287901856)) (node (node (lf 47832447000599) (lf 57349) (lf 47832447000599) (lf 47832447000599)) (lf 2213861519564692815892) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 4093878293) (lf 15436144742) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 5704933443) (lf 7449927759)) (node (node (lf 55528357437477) (lf 819240) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 52233044189211) (lf 8389566565))) (node (node (node (lf 1433745) (lf 3178761) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 136354072559706) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 15772442787)) (node (node (lf 6715326495144419672198) (lf 12482723845) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846776247694688404) (lf 7315628109) (lf 131407546245291)) (node (node (lf 4228128799) (lf 12215001142) (lf 4228128799) (lf 4228128799)) (lf 103916399648939) (lf 4280059004650550607892) (lf 62129856946257)) (node (node (lf 56628540137507) (lf 131953475846196) (lf 56628540137507) (lf 56628540137507)) (lf 4228341791) (lf 1810525) (lf 2039929)))) (node (node (node (node (lf 172037) (lf 1007675) (lf 172037) (lf 172037)) (node (lf 3837174995301750325256) (lf 12483067962) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4722659250934311747616) (lf 52232909938719)) (node (node (lf 12013707411) (lf 3195163) (lf 12013707411) (lf 12013707411)) (lf 1080969475564863632) (lf 8486466157489772093574) (lf 128108608413863)) (node (node (lf 7969714099905612644488) (lf 16643981317) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855784546461073558) (lf 14027448519) (lf 62129722662989)) (node (node (lf 35736342749209) (lf 16107315312) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860077) (lf 999917878962176198) (lf 1085498367919587536))) (node (node (node (lf 40134926082057) (lf 16980476092) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022243) (lf 13422461000) (lf 129205167022243) (lf 129205167022243)) (lf 869299194305052832) (lf 14967087265)) (node (node (lf 83417800140907063963435012) (lf 3178833) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282388643) (lf 128107668971721) (lf 62129454243881)) (node (node (lf 102815008776339) (lf 12885426183) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 132505178595533) (lf 1080994218401956012)) (node (node (lf 12013838499) (lf 128653061865496) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 14564384969) (lf 811091))) (node (node (node (lf 1286277) (lf 8657969217) (lf 1286277) (lf 1286277)) (node (lf 15906349229) (lf 16912449620) (lf 15906349229) (lf 15906349229)) (lf 46734143692867) (lf 7181475939)) (node (node (lf 84023517438318590189256710) (lf 139269) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4279914870218672078868) (lf 120410416439491) (lf 136904835915977)) (node (node (lf 10537361557) (lf 16107233392) (lf 10537361557) (lf 10537361557)) (lf 864792845495992472) (lf 14698602707) (lf 132507192090831)) (node (node (lf 88255274378863047984037892) (lf 16643981352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 121510733439179) (lf 7852564533))) (node (node (node (lf 1695879) (lf 3195149) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 16107044964) (lf 16040452263) (lf 16040452263)) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 7896026205551422750854) (lf 13422362629) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4353710855362368127014) (lf 14832738507) (lf 129207851638955)) (node (node (lf 4228112407) (lf 12886089792) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 1761367) (lf 70926084186161)) (node (node (lf 100617059360931) (lf 105565330604086) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405495) (lf 68725718605901) (lf 4464643554372395663416))))) (node (node (node (node (node (lf 1335429) (lf 16712007864) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 12214632502) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 105015911309487) (lf 14832853197)) (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (node (lf 62126769446959) (lf 136354877866086) (lf 62126769446959) (lf 62126769446959)) (lf 127007083520195) (lf 4280131069392286416932)) (node (node (lf 48930482233367) (lf 14362386518) (lf 48930482233367) (lf 48930482233367)) (lf 101717107957927) (lf 14832738501) (lf 1071985919098699946)) (node (node (lf 10805829783) (lf 14362001425) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 4353827965996922093590) (lf 4722875450107657584688))) (node (node (node (lf 1351813) (lf 70926889558125) (lf 1351813) (lf 1351813)) (node (lf 10994520702001000833058) (lf 138550948364346) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421857) (lf 12913148743045081579550)) (node (node (lf 12013756563) (lf 3227941) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 3837319128084159971396) (lf 1071984270166999206)) (node (node (lf 1269787) (lf 1187975) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 16040714443) (lf 68726792429613)) (node (node (lf 10805829789) (lf 10200875032) (lf 10805829789) (lf 10805829789)) (lf 68723839311917) (lf 1777753) (lf 1085497268139327664))) (node (node (node (lf 237585) (lf 576527830432464990) (lf 237585) (lf 237585)) (node (lf 7315234853) (lf 128656283091016) (lf 7315234853) (lf 7315234853)) (lf 13356277955) (lf 14832836769)) (node (node (lf 810731505810817156) (lf 3309933) (lf 810731505810817156) (lf 810731505810817156)) (lf 1482805) (lf 8560262142083443769480) (lf 62129454227529)) (node (node (lf 981886983818403986) (lf 1106004) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279021593) (lf 132505178579145) (lf 7584211051)) (node (node (lf 15235113123) (lf 12214255656) (lf 15235113123) (lf 15235113123)) (lf 139101174472885) (lf 136903762043033) (lf 1859763))) (node (node (node (lf 1679533) (lf 3162371) (lf 1679533) (lf 1679533)) (node (lf 4228243495) (lf 131955757547606) (lf 4228243495) (lf 4228243495)) (lf 55531042054213) (lf 6913024035)) (node (node (lf 100615985504407) (lf 10201636888) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447589) (lf 1053955576194228418) (lf 136355549880520)) (node (node (lf 14832378013) (lf 10200743953) (lf 14832378013) (lf 14832378013)) (lf 4501284810151336230954) (lf 981902380672499858) (lf 131407411994799)) (node (node (lf 98967590576260) (lf 109963242962996) (lf 98967590576260) (lf 98967590576260)) (lf 4362592311) (lf 122610245001371) (lf 8121147447)))) (node (node (node (node (lf 1597575) (lf 136904768684216) (lf 1597575) (lf 1597575)) (node (lf 57727649128487) (lf 136351656640566) (lf 57727649128487) (lf 57727649128487)) (lf 864796144299262110) (lf 139103053766813)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 91882494649641645491191824) (lf 138554169589866) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 118211393151171) (lf 4353927054535982596134)) (node (node (lf 88520954929301) (lf 1089636) (lf 88520954929301) (lf 88520954929301)) (lf 101717107859607) (lf 1695823) (lf 62129722712141)) (node (node (lf 12819095707) (lf 819217) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 122610110881991) (lf 132507192107185))) (node (node (node (lf 188423) (lf 68726792364093) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 119859653066816) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171377) (lf 14967038159)) (node (node (lf 29138736029715) (lf 3309867) (lf 29138736029715) (lf 29138736029715)) (lf 3959840803) (lf 128106595147973) (lf 1908841)) (node (node (lf 10404368998033204142098) (lf 1105960) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 8781650092566125297862) (lf 132507057873069)) (node (node (lf 12953329821) (lf 105563317338136) (lf 12953329821) (lf 12953329821)) (lf 95507501207548606221221916) (lf 66526426882121) (lf 958547))) (node (node (node (lf 368645) (lf 576525630872207422) (lf 368645) (lf 368645)) (node (lf 12684992683) (lf 14362001492) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 999920078052524192)) (node (node (lf 47830433718291) (lf 3252619) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834773) (lf 58829979639883) (lf 57731139051561)) (node (node (lf 2214830101) (lf 819207) (lf 2214830101) (lf 2214830101)) (lf 106115288719513) (lf 1728595) (lf 7449960551)) (node (node (lf 55528088969251) (lf 688168) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 136903761928345) (lf 8121131109))) (node (node (node (lf 647185) (lf 3227907) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 109964384813188) (lf 15504007363)) (node (node (lf 118208171532435) (lf 12080685108) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163571364) (lf 6241787981) (lf 4501501009324950700106)) (node (node (lf 8117414157133615939732) (lf 12080021521) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4501284809600976371738) (lf 51132995510293) (lf 1080995317645164718)) (node (node (lf 30239724216359) (lf 12080414772) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148511) (lf 999920078253801626) (lf 7986798679)))) (node (node (node (node (lf 873787397950718084) (lf 8389615675) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3837174995301750325284) (lf 12482936890) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356260921) (lf 1826911)) (node (node (lf 1812111379) (lf 3211543) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 7896134315035445444742) (lf 128108608643239)) (node (node (lf 119309428007061) (lf 15704563818) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552530070) (lf 6375989319) (lf 68726792478797)) (node (node (lf 14966841503) (lf 15704342545) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 122609976631447) (lf 132507057856689))) (node (node (node (lf 1237127) (lf 4612235521360850026556) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 131954281152576) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 1004422578034032798)) (node (node (lf 46731190542357) (lf 3277117) (lf 46731190542357) (lf 46731190542357)) (lf 12148170915) (lf 128107132035269) (lf 57731273498665)) (node (node (lf 102814874558611) (lf 12214919222) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 12396716465226540220432) (lf 139104396091565)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 48933972287513) (lf 1007715))) (node (node (node (lf 1286289) (lf 8658067521) (lf 1286289) (lf 1286289)) (node (lf 15906250925) (lf 15704342612) (lf 15906250925) (lf 15906250925)) (lf 15235375299) (lf 120960776274080)) (node (node (lf 47832446984211) (lf 1105925) (lf 47832446984211) (lf 47832446984211)) (lf 4279914871868140961828) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 6241361941) (lf 15704342535) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 5704933395) (lf 7449927727)) (node (node (lf 55528894308389) (lf 15435874344) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 122610379350227) (lf 8389566549))) (node (node (node (lf 1695889) (lf 3211529) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 138553095848026) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 1053968771877191842)) (node (node (lf 7895918115861830975622) (lf 12483338298) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 3984911095072614334532) (lf 130307900137643)) (node (node (lf 6375612447) (lf 12482723857) (lf 6375612447) (lf 6375612447)) (lf 103916399648923) (lf 4280040988602572242964) (lf 62129856913457)) (node (node (lf 56628540203047) (lf 136351522422836) (lf 56628540203047) (lf 56628540203047)) (lf 4228309039) (lf 51133398294605) (lf 4722911483303528562776)))) (node (node (node (node (lf 303109) (lf 8255266907) (lf 303109) (lf 303109)) (node (lf 3837174995301750308872) (lf 126456320278586) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4722659250934043246624) (lf 6376087631)) (node (node (lf 14161191059) (lf 3277083) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 8486466157489704943750) (lf 131407143526599)) (node (node (lf 7969822190145161576596) (lf 16644087928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 14966989007) (lf 62129722662957)) (node (node (lf 35736342732825) (lf 16643981329) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 999917878962176150) (lf 1085498367919587504))) (node (node (node (lf 79791760533807327459983364) (lf 16980345020) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199746654370) (lf 117661166649416) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194036617376) (lf 14967054545)) (node (node (lf 99516071190675) (lf 3342673) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 8560262142083443769540) (lf 66527500755017)) (node (node (lf 120409073901723) (lf 12886007872) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 14027448521) (lf 1135037413930401964)) (node (node (lf 15235063971) (lf 131951596797976) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 16711885015) (lf 811059))) (node (node (node (lf 1417349) (lf 70926889590897) (lf 1417349) (lf 1417349)) (node (lf 8707709976289488486564) (lf 119861129461846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530236715075) (lf 6778806339)) (node (node (lf 84023517546408279781031942) (lf 1187845) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4279914871868140847124) (lf 129206509461699) (lf 136905372803273)) (node (node (lf 12684861595) (lf 16643981319) (lf 12684861595) (lf 12684861595)) (lf 1116998273120780468) (lf 14430134467) (lf 132507192090799)) (node (node (lf 99517413499043) (lf 16912449576) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244535) (lf 121510733439131) (lf 7852433461))) (node (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 16643981412) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 4280131071041755430980)) (node (node (lf 1253401) (lf 13422862408) (lf 1253401) (lf 1253401)) (lf 4353710855362368126998) (lf 15906480331) (lf 1071986469458690250)) (node (node (lf 6375596055) (lf 13422362641) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 52232775721031) (lf 4722875450107926216784)) (node (node (lf 127005338427555) (lf 109963377180726) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405487) (lf 68725718605853) (lf 4722911483302723125304))))))
set_option maxRecDepth 524288 in
private def p2472829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c42449058da61fe2474c359100d237e33686a491bb171c40548d587ce0bf244ac7ed112922e60f9847d0d2122d61ac880a91470d64404489587ce212a28ac6af0db22e821fdc07107f6223446588b8834714ec286400196ca24745a5800082e7186c084c3e310950006000810916e9037e39b804f879a20f2026c47d0d1900060848b65123a013c0d18515067e013446e801d0036000446a810d02e6037a438c33f1719145619f87d310e1068e5b2891d067e1f4c5b1404f96ca24745a58b65123a013c1a388e8809f2d9448e804f11e2228c47c80cd11da042400e801b0346214c490810d03362e220d1cb650a2a247206fc0df0346225446888a091472d9448e8b4b16ca24741a2810910e31f845ab45158212144e3f087fa820b144c28a404f96ca24745a5810916ca24740688bc10666241407f88df11ae013c02688dd003a006c00c810d1786216448c81a3114621c445a88e900862d9c4888bd716b607bc147810497af1abc36b88fd0b7a152c5eac48d098d2f0e5b2891d066604244624bc196960ccc3f38b56977f0ad41d882ee96cf07cc5b348c58fce1fea448c8c510e701c4439889096fb0a8c5a64b6596ca04245be4b1f8fb22c7a5d9c7c70e012ec61ee884a972b15745ca4ba192222d044864b7b863e20225b2c9050b7e0334084890512022dec5b24b9d8fd22e725bbc34d10152d96010801d16c904265d9810917410bee1de8840821303344828b77178624445df88fd0212169c00f801b100a2ec45e086af11e223a417d821a97832ec45e088f097a705041c54b7796ee2e825e8c6c10ff12f3e1e3883e979b1f844254b9d8eaa211a5c9c7e10ff12dde48285a7173a23e459e88f10b4e03340848b9316ed2f263a48846973b04245ce88f10b4e2ec45e44b9d87ce2e725e5c85710952e762d38805173a217448c86df17912e763f685a7173a2f265df88fc978f0e9420e4bc5851a107a5e1cbbf11fa169c24685a1103615744844bc191d21eec3d98ae6977f16dc4804b418042007c5a04bbd8e6a1e9a5ddc735173d2ee63a48bb78cb61a325dac47d0d13196c34846838d061eb43444b8187fa2e025becb7d16e92ece06a88f10b4e16cc2d88109123a23f45d8c01f0036202440283510d5e1b7c47488f912322ebe146821e975b14ac3d24bab891a1a925d4c27b01092e9e1a688088a2b14544234ba586ae20225d1c617108d2d962bb8b650a9e24245cac6290b3d2e4e5c98b9512392e865c9891c973f1cdc0344b77803e006c40286af16ed2e7640286df0dba2464488874910912e6e36f8804973312342d14b9785520bf25cac9010b6e23f40f48b23122207cc4744b938b7224025c8c7e710c22e3a2bdc197082114664258519109115ce2b987af0af52e3e3e687fa913b234c44e4b8d8fa61fea5c5c6d9040d2e2600c83c705660d2422082ef0632094c0dc81e2970f0e3416a4b858e96211a5c1c3bd07092e0615d831696ff1f943fd4b7d92022dee3ed890c96f3186c4254b77843623a25bac021003a2dc44804b738a861e8a5b8c5510aed2dbe159834d062d2db61ca883496d718cc27085f296d3124c2d24b678d822d6a5b2c021003a2cba5b1c01f003a0a8416d4b618c2e167a5afc2b306920c5a5aec54b0ca92d6e00f801b04352d663a186a696af216c3fd4b558fa60b6a5a9c4e30be52d4630b8850969f0f240344b4d803e007416d4b4b8fa224025a4c47509512d1e3e787fc968b1f3c3424b4388f61a325a0c65b0d0922a646788a8967f0d4440342df8fbe0b6a16ac2d50f620b7a59ec35110112cde24085830a321a3259ac4750b05041608280d5120a2cd43578b371672247259dc357100d2ce62df8804966f1b344864b35803e006c10f4b338fa21ff2598c34916592cbe2a98576965b0f1c2204b2b85660d3418c4b298b7e2c9e36c8804964b0f1c41e4b23891a1b742e186a90f8a1682590c7d30ff92c7e151839b05ad2c7642987f896370a8419182da96331f6c2338684962f196c3404b158b9a2022589c81f1623154c3e14af989fa2be2581c52b16052c3e11e8706961b1f443fb4b0b8eb61c1a584c853160f1f844244b058e222c02581c27f01092c063ec83a510ae20ca57fc4ff04a201a257ec4ff0be12bee0f9868e95f313fc41d4af78f920ddc2f64af58ce21f2a579c70b0cfd2ade55b800295e30cb43fc4aef815a15d2576c385032e17b2575c1410bd92ba606a82fe95cf07cc17e4ae581aa1612571c66d0f952b862338adf8b5215c2567c00303b22b3a56ec60d00d12b6e1e08ac895b31c04383825d09fe01a256bc27b03912226444887d80aa21b6436887c90cf219c0014ad58ce6138c3824ad381762b460018acf80aa219c468887a959b1b143404acb80e214d444388d111792b26399873100d12b1e15a83b107092b163f68ac387e22122560c71b157f0e944194abd891a167255dc7ef0d192ae626e8458956f01c443588d311112ad6444807095670aa43e14801889a112437f47ff90021ea43ff4ab18abe158400b4aaf81d6168235cc6b9155b1f8c3fc4aab8f9e1b143fc4aa98fa21fea553c33913f92a9655089fd15470d0c4e34aa186620cb44e54a9f953a27f419c89e0953b0c9c19689e495372a6c53f8a870d622a4254dca9b14f21ae453e4a9b8d661b145424a998fee2a5e3e787d114a5) (q (ReplayFast.packedGroup 6 0x24c0488b30995b30bc02d80570c521852655cc9712f930ae3f78c2a995300440098676994f1fbc2a88c2a993302540478077124e016c471849f08e2130a617c639185d325e42d8b7e985f26144c48c99134230bc2fa8c9712d226242d587e50fa201dc03986370c12269442987fb194b0d1c4b64c978b561f44048808f192d326664c8808993f2b944ba4c99985e26244c286170bea0244047831f193225c464f8969023a0d4c056897512da0a844c287df1322328e0eb82da994316a46394c9f993232544b84c9d83ae0b52572c7f315c932662a88ba7193a0d644ba896901aa16b42c24c2f819a26144c485510c2e32644c285f50c2e327c4b887df131232844b485ad185d32864b88091011e015c4718ca101c60d4c0648124994303344c48091011e01cc493897501fa1fcc1508099024a0c7c1ad897d07ce0bfa64fc091011e01cc4938ca1193e26845d380fb06b2049264fc0cd193e2622650c0cd131201cc493809901fa2e9c4d08c9f8b5615443f28584992f325c08e4c9d8fca1fcc4d0834d12e932562d68c94993701cc49380a501ed32664d087e50b56161264bc0ad18e532563ef8c2e99271cac3d14c91851a1e02647c4670ae132363a187a099170e3416b4c898e221a02614c10313321974340870b18522672643c5510ae132163a38846990715940a14c818cba31de38586809853040c4cc865d0d02266404a809300ee01d43848c290db231da63fc35112e931d622d857698e715442ba4c718aa21f0a637c6af0db231244ca4c6b84021ab2634c2010d51308604a808f0d5e1b3c6104c5b8c1220fa627c5530ae92b363e78acc989b139c2f94c4988fa2fee3a7868c9717119c343410393320254049805b00b2072c62d89a118d631cc4be8bfb12da075c4b88103056a0bcc17780ad077a16fc4d2873f1312204c5c58969068231bc06680d512ea0c5c1ee885710921d0c3a387a313392e2e3ea85a70b9e261420c8980820725b40eb897112fa169c4bc8c49015a16fc4c4810312d2173c4c289810fb610662a8821388ce15da081c97d12da25e462480ad0b7e26240e585a700ea249c02b88e301fe0d046378c4f019a03541778975071a2cac18b81e907ba201c35782130206087414680c5133a00445c542138682043410984189893072c048808f05e60a7c159897506520f7c17f80cd023625a46278c6897f731cc4be8c6b18b6268418f8c7112e20d341ac897512d22fec4bc83df05520bfc06a8c6897f7316c4d08c7112e20d644b4834d12ea25b4401831f03960ad463a898901aa31bc05682f517f6116c6268c4898df169c085803d18dd2fee4cc8c290cba024c1de89a517f61f544ce86c90cfd31d662d85bf134131ce62d89a118ea0d5c6394c7598b6268440389990396316c4d08c6b12da075c4b88bbf12f22084049809100b60164220843f078e269439f8c750db226743a383dd18fb21544244c7b81aa31e615482fe98eb316c4d08095012601dc03a8c75133a31de3b887a298eb1dcc2e486e298e725c4638c1d712d931be2e4898098db0d3415982ee98d7316c4d087eb18d316fc4c44c678d9225b262fc7cf0fc61acc3fb4c5b8b4e316c4be87e10f9e319462f87fc98cb1b344b64c5f868625b262dcc5b18be25b2631c3dd07e210f41db897898c31d3c3474c5f8f9e024c04881d70d9a25c41e38c5f0ffa0c7c2204c5f878e024c04887e712ea31761a4844098b726944b687e10f9e1b3442987f698b3117c23b84a8989f0a7c1598c4f12e9315e1ef82fe98ab1c444194c538cba1c4c234867e98a31b644034c4f87be2ba2614c09501261c243858c28989b26142a885a7012a023c401834d098625d423a87f30b0d312e2e18c499302119c4c24c478f9e197438586c50cfd21ae469886a911322240384c4588ea161a621c0d50b0d310606a8300987f02d416c4b7181722dc261ec7e30ff930ee0f4868e90f721ec02a4c39812a024c35786c5185130de30b8652986b075c58c4c33871a20d2618c39b106930be2a88c2d817215d2434c3450ff5219e4348866985711f42c14c298f4e2672613c33d1641309605c82d898471c4460f4c218986260260fc4670cfd2dae2ae8b6a98171f2c22a8c0b0bba20ea60ec85d07c6213260dc7b50f52306605c81d706760b6a60bc65d182b1c4433f43d5889213ec23843d387aa018c1e94c13814603d25a7c3cb169d30462ae8614981f1d8c0ff86a6981b06bc309865098172be42724ba1892a2e82604c50b00d2184c39f4c07802a124c35286a90ec60812602c5bf14c1300e2e485bf147d3006283847097db2fb460089cd0d92290a600c6d50d8e27525ffc7630f492ff60488095131216fc32a4bfb80b2016c04a873f0f4d2fb65f68a7c97f32fdc5fa89810d9e26425fbc8ff0d9e243a5facbf10e6e1cd456e806917e70f2c41f4bf1907620f41e48adc97df0cec01e810c97db292436789da97d72fac52286cf13ad2fae35a86b713992fa60c3819308792b763078adc97cf172c32a4be5878e0bc25f1c48b0d492f8631e811c97bf18bc3264bdd86861fe25cfc1670a162e7a5edc7a704e61e725ecc7c9062d2f5e35f87f6978720744254bc18c5e12242d14ba18ec21a925c4c6af0ff12dd63a1884696cf080418c4b658fce1fe25b1c7e50ff12d6e48a871112192d5e36687f89697) (ReplayFast.packedGroup 6 0x33418d4dbd87160e0c0af8ad88e771c2438047398e72019c39d4cdb8152336a6ddc16b107d36e632d87e90e921a3a6dbc6c9192136d615483f106d12b1656288491b670f8c4fe4db18fda1fac5014daf8fd6298a6d6c201063936ae03280630e7910362f5825d02be2be4034440b881a01fc2054da987f2369e312884a98d319c46344da590b21fe26d1c0d50b62161a6d0c7bb1091367e2048b029b3b184430980689b37019403383d09b33065c2074cdd8fc61f3c66e4d9785e60bbc0b480c49b2b101407383169b271fc46c8c6630f85363e32d8c1e9b1b198c3474d8b85520f7c17e4d898fb615c26c3c2a91b0b1fc45734d8388ce360601e84a8975300e45d44d7f8fe21f0a6bec5c3173535ee2ae85ec9af302e40864d7785460a844fd4d758fbe1f745294d73832616926b8c5ed0bde11542734d6f8cb6197454148d183ae1a02443c8d1110d35b615187c29ad71124273489b8b562c32446c7cf0fed036e03880db111a232c44d4d6985460b5a6b3c7ef0b052ff6665860917f935963ea89909ac70a845744d4d902635326b0c8111061357e14687889abb1ac433f4bfd934a2ff455885f5130a154404a80910caa169c2e4898113221f5c6474d5b8bba1f2a6acc7d719e5355e1c087ca9aab1f6c60f4d5385761f2a6a8c81d1589353e0eb8b1a9a9b1c444184d418dfa17ca5fecd4113422ac45fe4d4b902233a26a1c65b0d6e33526a0c9890fc234c44d287cd10a635046a187f71562025404886550b7a26046a4c6d712d9351e4298d458f9a144a6a1cccb0aba2ac42d3859f01d625a42dc89849a83269442987cd0fc22ac404a80911a821fec2d386549a8325d4558809501220ccc4b485c10ca934fe62f89949a7b20644244d3b8dfa0e2a69cc7490e8e265433689989a6f029c0a14d35871e331a699c65b0e36307a698c60919972ac404a809119961952697c2c50f95318e049809107ba318c63fcc7f087d318e049809118c52ee635887e9177134b62dd87f69a571d0c4244d2987ba0c52693c09501221952692c2b50f95348e36885b51619347615c87ca9a2313943824ccb931a2ac42fa8ccb13122ff42de89a1130a260468885531a3a2642690c3e31091347e3f087fc9a3b169c6474ccb8b4e26342fa8559199626842e489851302264468dc7db191d2cb6049809106ae2cb268cc011002a159a665c98d0c36332a68bc65d0d01222e44580709a271b443fb4ccb9a2226342d3881b1a262dfc68887e50b4e216442d8853133a25f44d28ccb0d5e1ff2665c095012602443d38ccb10721d0c21e8d1587ba2142689cd110b4e263404980910bea0c7c6898985166225a42e589811a2a216c4be8441078e25c419e896c9a2b15643f285710b0612945864b31868a0ccc19f897d12ea2cc44b84d1380ae016c30a4d118fa22612687cc2b132934363a788469a170fc44254d098f9e1a02683c3dd05fd31360098141189934163e484e315aa0e042f94d03902620d2680c1cb0d0133fe40a883499fb0d4421f4c31902e30c25c8c32d17212db640b8b6c99f70e6c41b4cf98f9a16cc5bf4cf783ae086a67ac03d043533ce38d883099e31dbc37f4cef856a0e12676cbb1087d33ae1fe897899d30e94673c7d910693396331868c99c70a8416b4ce183e6085a66fc2bb0705337635987f899b732a43e54cd98fba075c58b4cd783ae1f7416b4cd583ae1a12669c5c71145332e04a80930f4932b604a80930db21e92642c81919093196384867e985f02e416d4c0b8cb62bea558ccad185e261430b85f50c7218a44c68553103631944d08809100a2ac44ca8c0b12e2332c4b64cd1817216dc667c4670ae5332e4ca89910cb61abc0eb8ccb133a1b7c58c8980999726544c8865b0fbe1fa46658975199b0a843e14ccb8e921fa41a8897d10ba211a664c85d1129302e5d388a3174a25d44b4897d13220f9c40d85530fb6302c4ce86df130233062338cb18b6e15c2605c74910ba2132558c8050d5e202440d8077124e238c36e86d9130226744b6899119621c2438589990cda330414f87cb18162ac4382823d12f20a8c1548971174e25d2660c81b1012201435786dd13021b644ce896d132232c4384883d071a0c7c6638cc112e1331e3ed8cc583ae0b5a660cba7174a25d44be83e710ba32fe146841a996332c44be885d197a075c4b88ba7112a25d265ec4670d0532c6233835712e232be0eb868298cb26146568c2f0c5226342a9881b196225c431c8caf12fa32f44ba832705421f843e88c650b6a260465f87f910b2267466086db132a2644661c65b0f85330604a8093011e01dc03a84c70f4e1e94246872b0ee132fe04a808f0d5e131c24689950d8225b2632c7e10ffa31944c84cbd8fa217d465e89690b7230b265ec091011e32ee075834f024532de3e88cb8995f1f846178629131a26142a986390bea216c19c8cae996b19b437f4cb1985e18a44c689850c7232b42fa87e10fa2154c0498091196225d465b8cb510b625f41e3844112da0d544c889690d9a32e62dc87fc996b32dc3f08caf8fa232d46574cb78126024418f832d165a25f265ac7d1012a024404787f90ff61abc2da8981098e13242cd845b023a32ce056857899631f84048808f166225f442d8cb110d225a4075812290d31f442dc886899631f4418f834b195f1fec2dc89689663))) (q (q (ReplayFast.packedGroup 6 0x2be422c85090a0e20ea74ec4690ae13a6e1c68d689d333a641a1833913893a664e5833d13c93a5e74b8331067a278274bc9c5064e271a74ac33d0ff534ce1c78d329d27207440d8a1a9cc320746d9cdb31cc108be11787029d23147c29484c69d1f39cc22985a09d1b0f7c1ca841a9d1708f46de4e899d12271c1a389aa9d130ccc19889a69d0f282c3888a069d0b1f843fb4e8384f209f40e44e8183fe1ab273fca0f1a16289273ec23d1c061c0273dce030dfd39e604185250e0e2f5c11f4e778db61a9273ac81710262882739c03b006e1682738cd0b135539be294849e98c3198c3f48c609cdb020429480f50b4139ae7308db31a161fa45044e6987c60fc44fe4db39096342c6d94e679a1628346428a0a9ccb06440a14e639ade3052730ca13112a27ea72fc927119e397632e867e9c8f391c545871114f9342e3f68d0a9cb7009c01282f29cb319d415b87ca9caf065407b4e55832a03f2729c66f0d49394636486d314fd393e17882f7056e078a726c08f0089392e72489c70656269a724c341065226aa723c70d0e3629ea722ca071c5e2782721c9b701aa2812720c0f1062d38fe14d82571c7b092c3804e3b8d4e1ab425a86e69c7301940a14e37804e009417b4e35807600e43564e338dfe2f5c3a041e1837607825b1c6d316c538c64d4835313c138be0eb8b1e9c5b281c1a989b89c570bcc178825903c5363e36e880a9a670a8c19a8cc498ab0f7c194841a980f138c22c4bd78dfe09443834b138fe225920f0c24d03c1259615483df06522b9a4b0c1d5162d25763ed8b1292b31f8c5eb49558fb6363a4a8c66f180d25363eb8d32929716a4653494790c62b024a1c81318a924fe3e68b1c802f246c00b493b920e250a49bc903127d24ce47d893a925f23cc49b4923924624ca495c91f125d249e48b892a924b23fc49348db91de249246bc8e711ad234e48988d2919f243c46748cb91d6232a461c8f7118522ee48588ba810b238c04248ad91c622b2453c8e1114d00d601180348057236401548a580322292022c0230089010e01180428037021c00d4041810e010200dc02d003501060168040810b236c042400f801e0212006c00d0109002e0058084802f257400b49439296005a49fc947002d24ee49f8016926f24dc00b493392ca005a497c961002d24ae4ac8016924f250c00b49259266005a46bc92b002d234e4aa8016919f254400b48cb925e005a461c93b002d22ee4a68016915b249c00b48a7924a005a03dc07b002d01e603c8016807700ec00b40398072005a01ac035002d00ae0158016914b235c00b407d80fa005a01bc037002d015645d805480e3230c038486f919621ba001c8cf0005226646788a69127233c44c488f919e224a43cc8cf10f1221646988ac9103234c4524071911e01c202ac88500a921fe43f805490df220402a400390de000a587c675161d36863f88692962719745894c6f8fd631ba6c7c6b51b1d301e0078c06966f1fbc59b4b9f81222e7a3dac7b51b41336e0538cda9a671aec6994dfb90be2aaa65bc33f196d31362b28c4c95831f545604b0590262c126ddc7d91bf536a63f68da89b7305a46dd4da58fc236926d1c7f31b45307640e8c1c98ab1f5462a4b1d8fc22c726d6c6b11b71367e01d8d9e9b2b0af46d64cd9869e3652618c7d918612e0e15a8b8298a71adc66c4c0f8ce2303a585c7db18a5037601780dc851f022c14745358cda2c2a0d0c0890341076e00f81da83bb007c0ee41f9806207e20fdc03103f500fe04685348037006c01f4537811a14da020c01b008102f600e80bc960320445804b0990222c22714c357177d30060148c00982700dc609449f8076127a24bc03b092d126e01d849a893b00ec24e449980761262237c02908dd011601a80448a9b02542a640c7804a031a062c0250189032601280c88537024c14d429981260a6214ec093053906ce04881b2808700d40214b0380762c0a07ac03701e903de01b80f681f700dc07d40f9806e03e2105c0390415081601c820481fb00dc07e40cb804a032a0f3c02703cd082601c8208840f00e41034471805211c2236c02908d911ce014847283c7009c0f141e5804e07920f0c02703c135ae27d8d6a87ab00a41ea4c4586060bfc0f487c1188a1aaa713c06707b5389636287f69c470f744244e21892a1ab270fc6530c9a06c42e84e1d949e386e23e861b0ab2359a70cc72b1079385e3cf85210f4d1ae63e986b89c2b0f747074e1389c219b43b286fe9c2313842974e0f90222122706c48d0b7a12fa705c61b108d382630d8a509c0f056c21d4e058a92194a5cfc83d173e20fa701c72d0e5e01a2700c235070537fe24a852e910f221c0384dfd84a20902672c47d19c909a6135826905f937ee05a83ad05b137e60ab82d89107015446188829bef186c6fac5590b0537ce3e483849be31e7c28287a49bdf16fc4044ded8e361dfa6f5c38d1b8937a60d7843c9bcf2044419486b90d6000a436c05510da22ca5d9cbb30705379611d83829bc702b416c4de19b3a20fa6efc3b7107937762d987fc9bb7173c4064dd9838607041c14dd781aa26ca6eac2750715374e11e83829ba314142604dcf8c2e16726e6c4850b39372e2ae87ca9b9306ac09f819897af16bc5eb4dc78b5e1fda6e2c71b1065370e2ac8a509b83152c3d24dbf83d2) (ReplayFast.packedGroup 6 0x2cd671f8ed91c7e3b6c7d58e4d166a3dcc52586d51faa29a477a8a5b14fe075c7ee8a8d0cba2c627eeca4b0daa268448f8f3b14ea188430f899f12be24747edc81d1fae3f6655a8f6b1f4d3f5e1cb8f0f1eca21f27eac9a1123e185c2be861b14ea182453f8e1f0a623a9c54687470e161dfa7e9c02d006233dc4a74fc9811a022c3c34fc1903a0fcc7d34fb19e62075c4c74e7f83620d3c21d498d812202544c686090ca52cd67b98b3514d229fc0eb8e7f14b53bd619d8323138232ec5074e7f9c9a207415183651cfe32ec77a4b35990a3dcc5468a5b149616a42a8881d108e1d0c3a48a87166a3f02693cc8515192ac66938091012a2ac432b4edb9522292419e8eda997706c42e08cba9c7f3ec41518e3f0c2e3f247b9891f13422a547e98a690b7a303453f8e5103ae3f3c6408a8c9e33182478c4bfb8cc62fea7e9c6170c3629d43048a7f14b6075c7e985cb1de93f4e0eb865103623bd677a89c09f9f3a9c77f83c91b390986019802f0b0d086e10f821b04c20a3a7e5ca590b563a5271fcfc91f5620741b28fcb1ee627040d889a1123e212c4238c851cfe0f743a18749151a0d3c21d8a870cda10fc1e58ad904da38fa7a9c055117d0e6615183991ea53d96234871d195d3b5e4dc8f65140e29843e48ed69f973f2c7e74fd18cba2bca7e7c33b0546296c05c8fcd994629fa7e5c33b12093f26548833d0ff21b3453e4fc7835610f27e2c55d1dbe27f27e1c5f70ae13b667e18fb9120a28e41f18ed89f873ee45488edb14913ede7dc8fb71f793f063368fbf8dce1a927dac3e31f693ef640e8109146d3eee26d854c9f633ec47dcc33d066a28e27d8cfb11f6f241451c8d3314fd3ed61c78cbe9f6728ac6998a529f632a4419e8a37071e3c1453e4faf8b5629627d6c0b90aed2af62de8abc9db328e41c78ed89f572a547b98a929f531b644054fa78e9a21227b8c2bd1ee11c8e1ce872310653e967c889e49f4707cc5cb41ed8cce07b43474fa1889213ec2364f9f9d321fe27cec47d094d3e6e2a985709f2b11dc7ca4f999862175615185d506d122be1cd82a31f2d05e644188af07360a8c0bc4f9786763092114cb851d7d05e658f817904513e562ad85829f27007400f82dc86db1abc405422986da07341144f9187c62f0a6c7c5cf1b1d3e3e2e18abc9f1b0cec61f839710f93b1e1f1838f1d8d3e2e73285f09f13148c2734f779eee17aa7c3c6590d1d3e162b282bf0f953e0e546865d14fd3e0606682fe9eff14cc387877e9efb0af47bdc6750f953de60c880aa9eef06442f84f7584061ab27b9c33d12093dc60fe83149bf30a8c6fc4bd981d62f6476f4df9873237e261fc2a3073230fa7b7c9c11edb157476f4f6b87ea0fcc55a49618e4e2582761c2a91d853da64b8800b001e003446d4f678bf230c27b2c9b9140e29845218f3714f113d632d86b70d0905e60bc8096829b0a8c1cd8c31106613d41cb8f65029a0da26ddc2a3073630c441984f5072e36ec7b2c60510de23027b1c00d11953d86006892a9ebf1c6c58b4f5d852e1e9a7adc74f150d3d662fa8c309eaf03ac090489f9ad20e5c097c1cd15a1025e151839705b221bc04b889f025d05ee0bd83689eab14644438c310c02180c1cb887a9ea702ec16e4f518aba171c76f4f4f8aae02cc2ba42898e460a243c04f4d8c462e727a5cebb13553b267798ec89e9327d43a489f09e8f27cc3a389f49e8b02dc0864f4388ce12a27a0c6db17553cfe330865f10d53cf60e0823e96c30bfc42580cd16c121e643c81ed0036086a79dcf1f15922fc279cc5c71d713cde0758f358b8a12342d04f33840212547854f31810e022c10f489385fe09a444980dc97f32fc43848f1f17f21a0c34084670cba3cc45648a0b1ade291c36e8b3e9e6323cc47388ff0b9e3aea797ca651de626f2796c5c31d693cae3a48a329e5329f43a38a7a9e4f28d43a38a369e4b19745324f2386b60d444d54f218b8e239a78fc60f17e53c7605c8f1b920e3bcc4734f198aba10321cbc39703a635a25fcc6c90d6e3c645fc8bf511ce244c2e78b269e332fb44df8a851e2f173c75a4f158aaa19a43e14f138cea08cc3804f118aa21612787c2a307323c3605d82d89e17003c0058038913b2274442822906da025c0974f09807a12b2783ca7b190a29f2782c1d71ad13c0e6428a909e032a4c3a48a88881b20fc41d840d0bd93bfe564883c9dfb14946b54efb8eb61a9277cc7471aa13bde3a48d509deb0cec6174ef38b8e3a82778c6cf163139c64048ebb1de20d6c7384ef19a1627f2777c0eb023d3bb605c89a69dd70cf45ab4ee98212272a773ce970ff13af640483511d793b964c9895311113b8e36b8a429dc30cf43fc4edf81d6167a76ec1f103da2ada76dc6d70ff13b664ee8ec715213b5e1a781fb81d60c5a0dbc21f043a06dc0fd4ed583e63182769ca2906a227fa768ce9515293b3e52b8c8514b13b362a885829d970fc45734ec99d76280a763c28d066a106a762c35b101d3b0e1f882fe9d8314ac24b4ebf87ea0fcc4444ebd9a16284275dc80906a20d4c4d74eb986a6202275bc0cd062d04b60968ad09d6b1b744024eb3931a003c005800d11753ac674a8a5a9d5f1fac5274ead8fd62982755c6dd1d530d4c4034ea7907620fc1e58ac89127224c4454ea583d20872751c2bd040d3a861ad88089d3f)) (q (ReplayFast.packedGroup 6 0x39c442582a3073608a40bc833b1252239477489b282f30a8c1cd8229169a05e2114c9671f2e260a0bcc81d073620cc3908723186237e41148c310bf205e2114c81d128a24041144e7187360a8c767489d903a212c44e8eef1d8e0cec40e8e709ddf0fc47638eef1deb25ec59e89729ddf20741cd88330e4230c43918ec707e23bbc1f98df904513bbe4788b3d11f10fce49e8b3d126905e61cd8c31103a20cc391870d1bf21c841f98178913b207442583f107c6283459e8a368c0b10ec1378255053515ae448889d0ad63dcc48e895f133e18147778ef5067627042e08a6914b618943118dc7903a30c439186030c02371a777cf731dde3af277acf731dde267c4af891d07362074151814d1f2e23044e086250b8229a2777c99f12be24741cd82a314b63b6c3118f1c97b33e5c4e046058ad63dcc4d086170c0a0c7c19d83231f7227045078eef0c3629a477a8bd91dbe03ac0228405080615842af85a3125612240064eef8ad63dcc1918a0f0676270430b8a751eda29a43128623133e257c48e839b103a30c441987230e42296c3018dc790fa2fe2302c6051b8e3af61cd881d1f31371e2b58f73133e257c48e839b103a0a8c0a6817b118320747e08f548c0b15ac7b98605067627044cf895f123a2074618872311820fc4507899f12be247430b8a5b1d7a188c7b68a688c0b18142b548c194ea187c6e346059ee60e5c1f88a0f133e257c48e8617073620741518c31106637e4390886f1d7e230430f86230c0a29d45348f971edd2b2e2d38e948ad72a4452c8c31067a0a8c1cd82d90ad63a5244ec891103a3edc56585a7113a3bba78ecf9714d217044e04eef9d2a2a42561c1b115852b2e4488acb103a2276425889d067a267c4af891d14b63ba640e88470e963b6e40e8c310e463af630186011d7d371e2fe85ff1d7d227640e884b113a24147b38a5a913b3af46e3889c9d7b24144af489d903a211c3a58c8507e60fd458f81cd072e0a8c1cd82d91ed6241452d8f0f1139371e482899e95972a447e58a6714b20cf41cd881d05460b647cb80ad137e06c45618d0b14192b0e1a78eee931b1b5c49f4891959622444ef89db1b8e26342d385cd0b7e17244d389cf13a2273405c8551042627524c6c61706ca2b0c4e5898d16f6274c30f86210c36273c4e8838f07c624b44b5881d05460b6405c80b3134e3ce44e3889310912b0e475896d103a3f7459e89d9138e1d1c5614dc793b620746e38ee89c7f0cdc6124dc791d625b47ee8e3e966b15444e7489195962cd44488ebd0c2e0d946e38f1d0b7e17247978edb1d8e28b2797c609107620fc6cd825d07a2057c0b285ef0ca6146c2a64f1d9b8e185c1b2898d16f63c7430f86211f663ed41518b4d12f624f451886c91fb53c767da8a2e9db7186c7638a2e9d9f26fc7cb8a589b8f28dc6998a7c931b1824328883b107e0594485c25d07a122464488a9312162a040eb898d14d60a8c779880913860c7c16d80b914b93066257844708d92fe640e8fd8931b188c312890b15022cf450883f106461b2449089a312c6207452e8fd71f4e2ad2485c9211346258c40e85a70b9a16fc2e489c314ba11165358445149922461518dc7112217342df85c917da242c60289b51832293a485c8910b9217342d384150c2e186c4c6890b06760c8c4dc88e7136626dc0eb8bf89217242c1518b4d103a3c644a7898f1372294c2228a4291232cf47de832305462cf47de8ecf1aa21d1c5588edb03ae3cbc16d8fdd1e3a240a313c8910c4d3ef655888f3140e3f743648f1914153b3e55886170c363b3c30d8d510e8e242e76d81d71d36242c62d8a7092173f7441f860912153b6e4878fdd14f53b3e55888f3140a18245f8883f0c9a14145a74dc78546371c2e685bf137e2964533833b0c3629cc304883f14fa0e346634dc7967a28341918a7d03ae20241ad89bf05460b6c05c8a58966b2b2c59a8dc69d7b2a4c7638a3a9b8f20747de8ec711f225ec49e8dc70b4e17342df85c9135e28ac5168a29088b00f42a880b906760a8c3e1857702160b6c61f839708c61114067812e9b8f3ef4763881d06ca371c75d8db29b8f3ef47638a3105460cec0eb8c2f14552cd65658b351b8e2a0475e85a70b9a16fc2e489c314ba29ac20c8a4c9d7b207475e4dc79b8e3b6c7674fcf94f626f460c8a569e5f2cf453d8a0b1e5e075c19182db0172295a78cc1d719013b3e40e8c851cce29ec5238b3d0b4e17342df89bd1d9e10645324edb9b8e20744258d0b18c63f7447f890f11e62cf42d385cd0b7e239c4818907083302e420c4dc7903a172475a8ab1167a371c7ee8d2c9b8f207468588f29a5b211c642874915052cd6549891b133a3f745458b35149229f45f681d70cba2c6452c4b35903a17246858b3d14192b2e59a89dd13b62b2c74c8aab13a93036380822106cd2b2e59a8acb13ba276c4e686d11c9a3b9c60689d1197634b44d34c0d93ba276c4e686d11b8d2b2e59a89df13b6277449688eb12da25ac2508fd50c2e3b6c4e885bd181a3c644e9861f0c42275436289cf1f9e27643a3870b0efe3f045858aca9fab276c40e8edb13a227543628ee71c7e3f544234fdd9d4e184c7e74fd58b7a23ac4b687430e92275c246866d0d5a080c1008fab181a3f3a7d5c6310c5e3c2a76dc9cf0b5638944ea4ed9815a15da71fcc8513b1) (ReplayFast.packedGroup 6 0x125a7e6c6b51f97196c55dc47d15753f2638d80169f8b33144654fbd8012001c0028cc711953ede02f805d056a0d641eb8e369f6b11a42308ad09f671c6c4874f99800e00141e383b705893e4e1958f6e9ee7241c7b7c7f315d13d663a28aba9eab076468b4f4b80ca018c39f4abf8fb22afa797c7ef0b0d3bd63f78ef49e3b1b7c2644f1988fa368a782c47f09022ada77dc3cd079e01a277ac47d1ddf1b0c3484eeb8aa216b47d64ee98a96131a76bc447093d3b462a586569d930e9416b4c8b991620f275ec385049e0e2a758c1850c9d3a9e677838904ee37f273fc6c91cb939c63ee8f189b8f0ea40cf84209b8b1a046ddc7bf05ad36460c581b29997198415287c2959f07445674c6383d234a25fcc66d1df52f7e3ea83ab0e4e20ca251c65b0d621fa43a484a30d192f661a683148947204442a87490fd2211c28b84a3006621245ec81810d62196c38d87d51f921dfc44388bd0cfe145c276803e89471d24358865b10aa1c6c3ea877f094619fa5ecc2671b592efe3ef839b05b12b2e1aa8bbe913f063407a455b8cde19c4493447785fe099c18043f38ab611dc2c34213874a0cdc3ea82d505ae02d405787bf054a1a0434287250e4e117c5684045842605ec1f9804506ca20941e983f107ba2b2c48f89a1141e227c4e085cb0b8206c41a78e4d14b610fc12a829507b205b40b4811b01ce038c61885f914ea2e3c2a1862b1c3d2e3e006800f006d227e1cd82a31f2e296a022c17b06ca084c41283f307a60e6c1f883dd1562227c5a68045141d227e0bd8365042620941f983d315620e6c1f883dd140e011644f8045171d23960d88124915f1abc49f488382da0f62406c61f173916ee2dd8a3c87e70fcc109839b07c60fc41ee88af11062d344068a3887e723941f94b8f938226e45a6c33d1e0923962d38eb0918f1d6c35343f387c628ac109839b07c60fc41ee889f11060fcc782489f82f62ac410980ff0086227c19d8e2f14fe2634521489f8a960cec7178a7f127e2e3c35786c10b66131c53c848d14c120365078e7f13810fce18f833d087606c44e042298a862f7a109c3e307e205ec15182290426284451d8a5d07e60e3459e85cd1f2e270a222c1d708ce13d21f9c21307e228441f18a3b14ba0d4449089a312c60f7440e83f30876066c40685a70b7e1724222480d81720d4440686df149a16dc5f7421387c60a8c109838d118e227c2e688e51f2e26ba472c5cd071a318c4728f9711cd23962e485cd071a3f747cb8fcf137226c432e81d71de1231e10983e307e220745a688e50b7e26144818a011456293c5fa8b3f1d4e231a472c3e3169a0e3448188e51cd23aec19d8f05146123965588b4f0a92227632b84311011084e1f183f1103a0a8c44e889f0b4e17342df85c911ca26bc5168a29017215441098a3091cb17242df85cd0b4e0f7463188e5121e239c20cc907083223fa472cbd911ca210a5eccfdd17ea2eec0d7843b06a2281c502895d1415227e1f182a3113e39a475d833b0172328c518489f964e2ac41f183f1103a0a8c59e88f314122fd47ee889f1416154c6c8489d913a16fc4c28903140228ac5278bf5167e3f74463ca510db2295c30d8d0d14a908a611485a7118e3b441c683e305462b2c51c8a5b14fe075c4d0891f1fba2a3432e8f971382172c7788a4a97ab023404384ad12fd2df630f8846969b18443048ccb12062d3c51548c787c60fc41ee82a3159628e44638a5a91cb191c21e82971b3915ae30d8a6084530f8c1f883dd02f60a8c114856b123e268454a8a39118e0e345a786110a92195c0d88bd8918f283c73f89c101720cec7e6404583620d3c21f825507b205b40b48657024a152c02248c18a92195a448c1b1069e0492441ca31140e39fc4dc456b9dd615aa438c297087915ae19e83e307e20f7474a87f90b6a16ac2dc86c11dae28c2114ca5b067a05ec1148f0514a50fce5088a3b1cfe270a1b4c2970f4508a619e83e307e20f741c68e950ff21abc36b86c1130a08a451e8a5501fe16cc2a5804317aa293a114c9b3140239fc515417b9122025c4ed839b103a20cc38d89d482f31b144ea414d8b7221c204bc891054615ac0bc8883118e025c2e685bf029a239419d8b4c829b0a8c1cd8229029a0cec49489b3136a3b243128dc6829b0a8c1cd82291b760e6c1518f97125226d431288c0812f0e6c1518097066a0c8c7c98ef5012e0cd419183f30676053430b881d18621c8c75e86010c0621f40bd86250c462fe20bdcf4b1ce228bc7e28a2c829b0e6c40e8dc514a5025e774814d1862180c40e8b7d0c020e6c2fc82a302f6025c1b4417b903a05ea0a6cb7d029a3ba6717898e9db71af4767c7491f91231e441817907360a8c46385cd0b7e08a4767833b136624a44728ec91db53b3e151839b04522d346dd8ec907360a8c7cb89291db53b263118f97136936ee151839b045220744d98a4f0c3636ea463c8c7110539c67648f4a918f0e6c40e88330e360fc44638df987c628c2463cb3d140d227e5178b3d140922765158b3d1401220e0bc895b1232266c44e85cd137e296419d8882913b266c48c895b0c2e29644418335067628dc4df81b11eb21942441c39b103a30c441986010c060e5c44188c7113a38bc394489d903a0a8c78a82d90bab02cc44f414d8736207461885d5029905e640e889d0b9a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f62134c3f704d22c1a807c23b0e012b9e465891795ce234a083c19b019a009401185a7020e04744734061a03623ec030831f122e0024003800505c224ac3f0885b0ff2403c3579021121e1b2c2a589249a43207469050218012001c00282e1125600a401185a70992240c2da88fe922f0024003800505c2245c495501f8fa61f0a80ec6cd0ff9406e0048007000a0b8449587e12036018418f89030fa2243c80887fca0370024003800505c224ac01480250046169c48185b50b7216ac49288e71276152c26081b1023a40662cd8654a02f1d6c7a0500f8012001c00282e112561fec48bc7cf121d01860048007000a24dc80a8009000e0014170892b00c2236c3e9829f201e214c49188cb067a245c41e890f071a331248bc009000e0014170892b0e121cac48b890f0fa6345e0eb8d16a01f0024003800505c224ac3f08061201e236a80ac009000e0014170892b2027243c808c6cd11d5403e0048007000a0b8449587d30052008c80787fb0ff2169c2da86af124a152c264500f8012001c002900d85c224ac805c33d11d5400e3e98b5695c3065c0c8838680c30024003800505c224ac0128023056638dc479838d15c2018447d832d10b6240c80185a70b72239c092900983361072801c009000e0014170892b0fa2216c462c32d118901860048007000a24dc0048007000a0b8449582b511ee207471b83c71246214c1c687cd00c217d441a40618012001c00282e112560ad447b881d1c6e0f1c4918853071a1f3441a8ae10012001c00282e112560ad447b881d1c6e0f1c491885320062c1c3a187c90f8e017c02e80610bf222ec2f685eb0286020403f81ab031e139c11f843f0ca61e643805003856a23dc40e8009000e0014170892b056623cc71b861720060f1c49188531a15400e0048007000a0b8449588f30fce23dc47d885b1cc1315e57488d695c30acc47982b507e223da170cc5711de0ad415988f711e60fc480182e118ae23bc15988f3056a23dc5708009000e001440388090db2171c46588d311ae401e1978d86a007315c4778ae10012001c0029003126640162df8ba4a00700240038005002e23ac62b88ef056623cc1708e37056a23dc42e8ff387be0e347dec329197d0b8657085bf05c139b635286a90ec60812170c80518ae23bc15988f3056a23dc1ab88fb0012001c00288cb06b2235c170831f120639b400b8ff312261b7448788ff0b6e119c7de8923107e17d430488bb0aa636227f9cc5711de0d5c47d8009000e001446582b311e60ad447b83df063e0a7c6c24e6d98ae23bc1598ae10f9200246be86d91cd93ef614688631d192d863f68b609e43197c330886698af2b8462b8b3885bf075c16f4c5798ae243a78dc1f30fe21a3a645c5bf1679315e570857d19163c6c7f98c56999f00240038005199d322e47d8c8b18ad333e36c88d31a86232a645cae1063e0cdc790880898af333c47f89030d5e0014003800918ae248c46581d708ce1f7c14f8caf0e12322a667c6af000a001c0048ae10b861b7436f8809121e232c469801703ae0c7c57089030fbe15f414f82db0172239c78d835311f623cc1468ce098af240c3ef8009000e001462b86af199e249436e86df121e232c469801703ae3d7a679c81119e5333e5708903121e119c62b86af0afa002400380051f7a0e944998f1b017216dc4658ccf03ae20bc3414fbd9206243c801829f1f7939b6736859f0b3a304c04084989cdb1f2400480051cda18c424c8c130b41400e801831f15c23fcc4738f5711e60c8c4754f57804a008c7ab4fc59f8a005a801cae10012001c00285c71fff3fcc46b4ff9874a0b627fac3a51989315e59c8ae1853e0024003800515c2248c7fa89030fae315c46d8ff911ae3ffc487500191fe119c7754fff81723ff60048007000a3fee65188ca9ff3001c002800918ae236c4818ff515c2248c14f8b1506b623ec1d28fb79f7a243a62bcae1004a008c62b88e70b9a3edc1ac88e49fef0a3462a4c57853e241c15988f301aa1fcc7fa82b511ee3fdc1ab8c5711f53fde002800700122b8449182b511ee205c15988f3120e0a7c40388090b4e172448188ff121e1f5c2a886af11c223640048007003200142338ff712261b6446580170e3619fc32f86610d0607542bb8c87016e02c43008ad09fef1fcc6614ff5800a001c0048ae100be017418f8ff511de0ad41598e3711e60f5c5d285cd11ae0cbc4754ff5863e00940118ff311ce173409281b11faf23ec19a88ea9f8b128c4694ae1920e0a7c0048007000a2b8441f8903071a3f1440485cd11ae3f5c49782b311b63fc47f9c33b11d53fc605c8fef8fbe0b627acc47d0cc63d627ebc83f053e0be47cc88fb06563fbc47782b51fae23da7f7c2f9120600240038005058e3fb4162861715ee186c45d4fed8aa23fae2d68ae49fd3075c3648dc49f8b0c7c003800500122b8441f82e111b60a7c1c689030fbe3f144874fdb8c362b92570c9070012001c0028609120622ec4878ae1124a17244028eb50dbe234c00b8fdb11953f9e73784c09fb7196c3f787db1fce0aec47b88231fb53f9e4798fe583e636b2570c903120e243c3ed85510bea2b827f1c47d1fc3186c6b34fdf8012001c00286af0db2243c00b8e7111953f6e2a8829f0f853f6649782b311dd3f5e1ef8f6e9fab1a9c3568fcf8dba) (ReplayFast.packedGroup 6 0x3f7c49d85c1004a008c08e81210b46066c0d4847506be021424a851d0912234c0ac88f300be0024003800511960a645fb81f31b421d243a7891b1926249a1afc0050012001c0ac88fb11e60f9c27688e71fbe24ec2e08321058e0d7c0418009000e00144658fb7002e21745e24fb79afa2c9c24c48e382b223ec47984ed11ce313c0028009000e3f7c49d85c105420c840128023208604745ca85a311c606a4295808504f23eda821c15911f623cc1f387ed20730a841908f809f6f018402e8005028a0e2c47b838f1f6d40de13f841091c717044718025004604742d181a916053f7e0048007000a13b447390370b9a0564163805f00ba3f7c49183db09da239c479815911f6215c1f383a50642009401190392013402408e504190ae3fee2fc8d4a9fbf056447d88f307ce0024003800509da239c81b857d0b9a232c3f982a106423fec2b3891700c200240038005100a3f7c57189269ff740dc0ac88fb11e60f9c0048007000a13b447385cd1196240c3ef87f305420c843048ffb10761c2417e81f312262c9c4878fe9002d40fe1d28857083540de48188f30fe613b4473815911f60c840048007000a24ac2d590370b9640f4590412f83a604ba786c7df07463c3281ec8ff0d96243a107c20f11d540de163815909da239c2be835f206d40ee3a38d3ca07323cc3f9857d0542056447d832100c200240038005019a03f40c682ff03260f7c1c288c2a06f00940118005024204940c380fca06b1184001503390961464313503190b623ea276c005000e00240ac88fb09da24ac42d8005000e00240ac88fb11e613b449587e710d2240a6a7c3a50fb23092276c8f30542056447d8321189e1f7c05c82d91a9e241c8188c4f0b5a02e43ef815911f613b47fd5031800a001c004892302b223ec1d287d911e60a841908c2512053fee0048007000a0e341d2883f124513be36f84ee9a9f16fc07f8159058e0fe61ae880882b323cc0048007000a009c0ac83f9123e38a446d82a11a9e248c1db883f0bea313c80088d7192a24ec2df8ffaa05f02e416f4d4f800e00140048d4f126d3f1636e8fc49a9f353c487502d90aa2f2280ac5c91009353e1fc891f1a9e4052800c5cd200140ae36f880e9a9f23cc00380050012009c0ac83f9123e38a446d8d4f119540963ec88329a9f02e43ec8d4e87f305640308025004e0fe447783b105e9406610286a69ffb081435643f991e60024003800511960fe44874c578ea2221a1fcc3270fda1b341fc86cd16cb0c9c3e98b6487f3216448d8b21120616e447381b11ff905fe3f683f905fe05fc425447788ee2ad2068c7ed07f2034417f44ef8052008c2a585bd0991056647988f709de315c0ac4ffd805200940118009000e00142d385ab0b6a047480c893a82b33ff44738009000e0014495815912454066492854b203213020acc1b1000e00140048f9911b60c9c1f882a90fda009401182ff019a056408e85a711962fdc5904ffd8012001c0028937000a001c004892312560ccc7cc88db055202e448787d31ff9315e0028007001213bc4918c5711e5406e1f882a91edd315e003800500123e6446d88f707e20aa43f6901b18ae3fee003800500123e6446d901b189e001c00280091f32236c80088d701721f7c7fd890ea0030d6c4724fd98012001c00285bf0b9a1724483900111ad313e0048007000a24da277c8f711e640944778c4f09de247a627c8f3204a23bc62788530f9a1fb47ec87faa05318044184fd980c200940048007000a009c17983551fb2240a62bc5bf0b9a315c48350258012001c00288cb203638bc48748e5804a008c47250238b9a2392810c8d71fda24da80dc327064a247c80ac86f11cd22de574890690df0d6c58a43af90de22dc1d74e718d9239c2806c0b9177d13be0308025004e13ba7ecc5b911ad3e660308025004e38de1e382f4989f018418f83271cb623ba277c35705e50b861d8838280c30024003800505c224ac030801710b213ba5f0c273053513be0028009000e13bc4978be11c6e240c15d82b320420024003800505c224ac02f805d004640a42d588e7127632ec1e8883e97c3240c0028009000e13bc49782e1125600940118c4f11ce38dc2d385ab127603ac5f08f989c6f0024003800505c224ac277892f202a40343ff4c4f8012001c00282e1125613bc49782b311b6405419f90290ffd13be0048007000a0b8449587e71c6e406a276c009000e00142fa8609189e22ea0acc025004606c42e5811c82ab1f446394151883e054420d415389da13bc643414f82aa10740a9814f18e505560ac815518e53e663e490249c6f0be48108009000e0014170892b063e3f64193893311de3e6471b50218012001c0028061002e0b84495892310be408446182b50576236c47987e7064e406a5c2c62317094086815881720420024003800505c224ac030801710be1f34419839b11de0acc81188f2a057001c004800520564034497502b800e00240028fd912660c7c170892b00c2005c42f87cd202a009401187e706661fdc47385a711c940a60048007000a0b8449590278b7224da806c007000a0024159900d11b540962e0859ea0470024003800505c224ac3f3901aa0430024003800500c23ecc00b501b8012001c0028061002e0b844958aab121d3f660048007000a0b844958339065a)) (q (ReplayFast.packedGroup 6 0x63407b49178c36321246cc78d0ca501764878419207a041c0048007000a01744998351074324ac46586cd0ffd017681e80b911d60e8448787dd00ba15da16fc6cf05bd0e8648781d70fba1f0416d405d921e105420c82c701fe0d8c02e89130012001c0028467124a021636e901480bf1b740148023091a170c2624019921e017c58b82d500320b6a02fc3a103b20b5202ec90f0012001c0028419020e240c042890f0012001c0028419020e23640048005000e235c02f89071196417420c890f06c623dc49285c900b923de35b847d1b05017682e88fb0012001c00288cb08320d8c02f8907121e1adc34588f7002e0a3402e85310e921e1a02ec05d0052008c00484c1093e39bc040891691ef00a4011904f1e390e8e2a58f1c80bf243c0048007000a1064083903d20ba017c2ae862917ee23640048005000e235c465890f11b60d8c2df89030b3e167405c80cd08ea042c5dc803d123613bc492408586a6416a00cc3a3003101863ee8d3280bf002400380051196017c47b905d11f6021448787dd00c1238601e9046810b238447740619a66243a02fc0050012001c45d890f11961adc82e810700be01841ee8085080e0a6447088db0fba075c58b881b0fd21c2442487430e922dcc48d4061800a01743459059028a002400388e100c2236a470c0050012001c20c890f020e23661a6905a80c3002400380051196106481e890f020e01840eb905f06a6235c48180b905aa0e341c24019921e238400c84f308c2236443d505f921e0024003800520b541764878419020e0024003800506a2416e62f892aa0b3041c030800700fe03cc2c840b5875a02d416a50578946005a471c8e3040d41562e4902aa0a709bc21f48e384fa238a826c55920993f660048005000e396c46d8903121e1f747ec880885bf075c16f87bf163141460c3843ea023117c32f868491b3236400c82a7054a219a20cc007000a002420c9011125502160838409080e0212827c90f0a62152c47f84671f39413630d8584a097150c3ce5049820a14da823c4790951106648789030fb6002400380051cb6236c40485cd0b9216fc20c88d6a08b0fac4444b7990362de2808d03d121e40443ff503d8012001c002903d126d410e08385c71ead40f6003800500120c7c72d88db1fae40f448f9001063e001c00280091cb63ffc46d4e5b80c2396a81ec8eb121e1b34813c7e1161940262a8858682ef17ac29686fe82eb05d40bb884a9ee70e6c4194c93869e03ac5c04bf781d617045ca4b018b562dfa48bc1b30ca923ce13d8206916f1c245804027820e01840128027069a0bca3fdc34f036210da3d8c81710651646103831c8a2316ac49b41eb8b22395a0acd02711ad041e48788f30012001c00281eb12561f9c08385a720121f3c0ac88e70b9640f43fe415991e60014003800903d624ac28887cf0fce041c2d3900902b223fc1afc6cb0ff905660f5835f11de05644798005000e002449588fb10c2248c82188f70552245c3f38107201216f445b45118012001c00281eb12561f3c47987e7020e169c80487fa88bb144429b41ef88ba2b420f5c009000a001c1af88ef00c2009401382f306b2235c17a900902b223ec47983e703d6248c1de88f705521ec47b941eb801200140038107208a324c0ac88fb11e60f9c3f68009000a001c1af88ef00c2009401382f306b2235c46581070b4e402447088d90032035431186250b9223fc5fb803d121e0c0c17f81eb03de0ab44458c590005324e408815911f6215c64950458b7e24ea7d9c5511e3133fe06a8302988b1fcc62247b18b7e041e08387ed11e5041e1af88ef02b223ec4798009000e001408382a91186410c4918857000a001c004835f11de23cc08382a91186410c49187b10f760184012802705ea0e3467f80171f6620ca67fc35f11de0184012802705ea0e344798005000e002408382a91186410c49187b10f7620d41af88ef00c2009401382f302b223ec4798005000e002408382a91186410c49187bb0bea240c2fc88bb19fe247c1ac8b2711a6411430b8894a08b0024002800711ae23cc15488c30f82056402e86510c9a06cc2a5813f11fe17b478c855d127533fe8048cfea0870184012802720270ef417a4107820e245e479815907ce23ea083d009020e0024002800702b223ec48b885d002d245e809891f201200240028007119623cc5938916a02740240838159206140261af88ef00c20c7c72d4cff8012001c0028cff1f6f1f4449b4cffa0261fe2107c7d70bf233fa083c8f305fa041c7db891e820f23cc17f82fd06be23bc0ac88fb00c2009401382f5071a107420d8107041e1ffa7efc5530bf215d27dbc35f11de056447d88f300c200940048007000a009c17a838d1196106c0f9828d12262c9c48d41d38742074c16b424587420b5c122841a9f0308ec1c54ae7903e1f0a276c5170d190d7e0ac88fb000a001c004835f12460e9427688e71fbe24ec2e088f305420c8401280230fda0f9c42b82ff019a40221afc0050012001c7ef893b09da239c0ac88fb11e60f9c3f685c105420c841af885b10ba247c48d8b2715cd0d7e0028009000e3f7c49d835f0c5222ec40d861702b223ec649c89511e50d7e0ac88fb11e60f9c3f682a106423e041af4bc590b616d43fd48e384ea1c021afc8e309da239c0028009000e) (ReplayFast.packedGroup 6 0x261423887db09862e2c4c04c6fa0de26844cc8659012a024c03a80770ee21e9436f898120e231bc4c450718b7e2ac2837c859133a2ac44ba89a5132234c441d87090e56040c3e78659012a024c04786810d0e1abc35986cb08b61e944ca89810d3e00626b2cd31107531fe23385f91b1125d632c80950126024403a807300ee2044429885510ae26844ce897d1aca2ff455886530b4e16fc2e48617130a26244c085510fd641bc7b487c3054231fc15082a319d625d2837c55106ae201c36c8d0ea0db0494091809901f941ae2fa8570a0d3131c76b84c8a0cf0ff4833815d158d419e1a482f0a0cb0e544fd5063877a418615a8382a0bf27ec76a8a20a0bb0c644798316a0b71fa469e505980260312827c23d0e09410e17982ef02d2410a823c3b9077601a2821c25d00d140f63628e8495af19d4379825b15ae309a818c2c1058624ba80ec831106a1c841cf887aa0170d640215001876a04ec0b74b638f9e21945b14fff90c61e027eec5b118553f663858c1e9faf142c0b680689f57152c36d8975091a16f47068fd71f5611c41ea85091fb23f7478586310c9e061c2d14fdd8ec218bc2974fd98ec61aac13787a09faf25d436d848d0b7a152c7068c011f5700542af844d1ca6167435487631ce53e667ac8613189e2d3c1df883c9eb320fc41d83c1169d3d5e2da8b209e772b241e7883e9b7736ec34249618faa2582799c29708713c2e4ba800d0016003c49748c990a6216c51d472980aa23243944eff814a395a77dc969001a003c00588d69d1f0a8419082fc9d171f2418a8319032603da6ddc7ad1b75361e6c387f305fa0bfc0f980d51375361e5318d87143139f6179809f17e939ee1458888800b001477d4e73800a3eaa5c7c005171d396e0028efe881b00142064e35800a3cea5f8c00517e1382e0028f329c0700147854de1800a39f26dec0051d1501ee002807a9b3b001473d4079800a01e201bc005006d01f6002807c8073001401c4d97800a39ca01dc0050075333e0028e34997300147474b9f800a2e7a627c0051b39309e0028dbc981300147014bf5800a365a5ddc00518112d3e0028bba95ff00145a74add800a2fd256dc00515b92b660028afe80d300140344ad1800a2b62564c00515912b3e0028ada955b05b40b08386923f11f45dc491b8d763d62489c81b1c15243e0af8142920f093411f4107800a041a481c0c505e923be002890311de0f1c03d883d04ae0a6a481c3c7107e00141e38907088222b44818eff11de20f4285873d04b60bdc0d880c4920f23bc00b831f06ae0d541a4892b1196235c49787e70da6233c3e78cb9126d240e00288ad00c636745e748ff878e059c41f48ef878e23bc39b883c91df0f1c477883e91f7058c21e48ef800a22b46ce48eb82c20512083c7430e9238d4469405f83c60bd202ec0050e6622b45648005079e3782014c66d0d59009e0028fdc804711a42308ace8033152c36d84c2801307540e78ad0800f074415282da800b001c002800900be0064013892b10b624cc7cc88db121e008c46986b30f9e0174465833d1879009e01381070012001c00280291266239e2e48b3c8053009c00c885d1236009636f90148047009c47380270032216448d86db000e0014004805f0032216c4998f9911b6009c011802910b2246c2a584c90b96235c19f890f0f9e00943f5805d203a232a473c085123d009e00380050012009c49b48e58d962c82013c02711fd13be18f87fc804f00640048007000a009c4959031000e0014004805f1f32236c465890f0012001c002802712561b2c01287e500ba309a013c107004e239c20cc5cd1d71009e00380050012009c46d890f08ce00942a887db00ba3eb21d0c0b905bd017e003800500120064491805f10ae23ea02fc005000e00244918019121e041c4298855123e246c1a890011206396c46588d711b60cec05c82df20aa2492012c009000e001449d8007000a0024083805f002e0e8448f85bf167a009447d43a190b2006202fc05f11d50566079831680bf0024002800700be05644958009000a001c0118107126632ec46b8347121e1b343e7805d1a3d05660048005000e041c02f893306a23f6202fc1070032243c0048007000a216c48f85bf09de313c5d388ff100a1f6c46d8467199d017600c81070012001c00285a700ba239c02f892b02b224ec7ab834f206105660048007000a017c288892a80bf017447385a71d72041a02ec5a7020e00240038005120616b42db85b91276249448f84ef004a2cf449940258012001c002801710ba00660838009000e001402e801911de00941a6834b02b224aa012c0191cb623ba00cc05d0b4e006418f802511ce23947eb4025804a241c0048007000a16b449b4025a016247c18f8009000e00148218ffe803301742d38107005200940118009000e00146278019125616d42dc85ab124a239c49d80eb023a017c489848d0b46190c260405f921e00240038005003224ac46586cd0fba2ab200cc8eb00ba169c404890f03ae313c3ee805d020e0024003800506a60d4446b88fb0b6e16b405c89251276017c46986b7003213d202ec90f020e00240038005207a106402e88e706a60e826c1c66d0ece403a02ec107083240f44878009000e001402e88ef069a0e820b9c7e5104605ca02ec0050012001c02e89369a67))) (q (q (ReplayFast.packedGroup 6 0x416e3a7905a82ab16ac0aa4b798fd62de27efc7d71fbd42163f5904c96031f4458040078fba001a406c81b1019352e42b8d4a9e9f1f7c7a74f0f8fbe3c3a740c6711d01342e40e8d0a9b6b20746da504f8cea413a79ec2751e7925a62918968920f06ec483489f8142227a2adc66d0ab5420e02b800d0016003c46950818e3641fe4318970a0fb0cd4717507b80ae0034005800f126541e619a8cc697c72f8c83b4d33814234ca83bc0570016003c0068cce9753015c5d44e03801a380a838c3b7107d3dce0f48b969daf1f641d28ce38642338a751c3e703e63a3a74ac2c10f9539ee0dc86a89acb1f4c74a4d49856603ac1a58318985f1f7c6174d3f85662fd469c801120b934c600981429a1f205c6874d13872a3fda687c7d91ee533b63e688308387070c1024b5983d22d62675c1bb03c532ae05682f6994b08f43804c9f8022032263cc3df18f1326e00881b917e9325e00a847097fb0354180c2a106012ebe00a849696ff2cf477980f496af3c7476b84c69563078c17749a58cb61a3a4d0c1e7039126761a980f693330acc5ec49958aba354a4c8c1b903c526161a1897c8e3f1c7c43d49818fda196c35b8afa92fb1f3c5ab49798e8e36da4b6c7ed1a5525a62278498915b1cac41d405780ae2612143c6d50e1a3242084c76f0e01023e008814280af023c4d280570212214c55885cd134104260848057011e26943eb8ab10b9a172c4d089810fc20a1a343c84b02fa1612143cd490fed04262d38ab0812b1f5c1d480938c0620d2048c7d70c02118c2b8407790ae01d6408884a80e70a1c73d405b862e3a8c18d4059815a033408e4057811e269402b805910a6268202cc05715621a1c2a889690b5a023c4d2809501222ff42e486531302185c42a899d00ea343c04980950f4a1e9c3ad805a80af2ac4343808f134a025404980910fd6204402b899d00e6194c30b88470e861e9402c80758d0e25a42d685c90db226044c8896d11ee2652039cbfd00b32ac4343857d0ba2268402b899d011e269440887eb12d216b43eb8093012221a45bf87f712fa0c7c357843f1b820f743a18b0680af023c4d2868712d216b43eb80571332268202bc773011e269440886870fd62ac44b487d7012a024c0488bfd0b92194c30b805712fa01641ab8cec80b31fac2a885ad193e01dc03a80731ed2024c048835102f633ac21f405792d21fac40889810c2e2f244ca807700e601d402b8f69066e02e44b682df1321015e20a86170fd615f402b810912f1015e03b80730c6e016403a8057056a1f2c2b285631936179406288ad092e2ebc1798803069a1aa4633c411184307041c54baf856a01d403981bb03720e2c59584109663158c3e54b2d86560a841af4aeb81a618942c24ae98aca2baa4cccca516fd262636a8975807a0d045d7468793121a1c83889a08d0f25a434385b9011e351c4d24971902e0e5441947e58f9215844814687994a25a21afc3e715d1040e27185ea811f2ac42d38d650e12023c4d0835f166225a42e58981130a1f44343899d0e56264408184670d961a0a343c7e110b2344a1afc08f13421f8455885a713221a1c3e789890b7a0d7c4c046879a6220fc04789a11562169c4c887cf0d0e023c4d089911a6220fc3f08d6515621f3c1c685a70ffa325c362897d133a0edc3958979020635a2343c971078e32aa047cab1130a16fc4c485cd12d217244c08d650e1202540488d310ca6185c03980770c6e316c4c887db08ce016c395899d0d8e19fc3f5807500e601dc3db808f1dd63da2047cb2d077a25f44bc885d0211016e4c884670fb61c244cc81030cba1a1a02ccab118ce265433689910206169c02d9073184226843e789750cb20254049808f1a7e26243f290771302016434086af0d8a130c4ce869f0f49016602c89a51a621c2441d50778d96223269fc9910b4e30844d089750b7a260436587e11119319e4c28991184226844ba87e30d66319c5584d3985e602645fa4cad88a6126264cc453093d31de1c6841a987305041c44059984226843e688250cb22ac44c88c770cda01644cc81030e2230e43404c779842268455885a7132225d469f405980b2016c336873e98cf169c5864c4b8b5e30aa610cc21132130a62fc883098433084625899d15620254047805b130a41cc61489810b861b7c64c4c29956230844ca85a717fa025404885bf0ca6262430b8ca6984330a43578ab1012a023c02d90731842265435a89810b863262610cc4b133a32b434f8c2112d9312e63389851852312c4d2871b132a31dc4aa89809933326422984c298ef17245584c4ba0f225c45fe883f077a25e4596897d1896262461489950fde25d469c8d2098532ac433689850fb630a2625cab10cb226143ed8c4b132a19b463b4c4b956226143ed85c31302312c5fe86590cfe25343849076a0f32ac432c87dd18ee19b483c4c779332040c63b5079932a2ff44b68c530e121c6c83bc83b134941d638d867e9cc71f547315073889a11c27ecc7db0d8e3f62837c3e7109d31be0a085f097170a347ff4975956225d483789a10cda26545fe8095012231ba4bac975134a41bc4d08bfd1076016402d8b8b0e7931be4c285bf0b9217343298989130225a430b85511fb92e2e4ba89a520de26844c88bfd10761c2432c8095011e016c637866f164e32b436c81030d3e) (ReplayFast.packedGroup 6 0x1a4128838707060614161860902892ab6285825700d20584556838504da0b0414d872b04812cce36b8b3298af1d4c62b5195869e2e028c9c0c305e146462e582b31a9203ac0fd8cd917822ea28c7c3c5078601a28c6c1e903e63524503518b8bda17ac09d84db00d146261df87c9107a094447580a90711461e3e2870717ae3cf28c2c5630aca234a8c1c8e91146173c371518186a643b2700c3bf1c01364632b8d910c9945fe410881f1435090e1278242a2fb0d0c4e8517b907e20ec39a80049d831a9c76086a8a2f343b42604239847200328bbc7c903be0f3417a51758712063c0a25173876a0ecc0345171908245be1e083bf00d145b63e28b0f0e022b3c12e84ff0e8145ae40d8848a2d327443668a60a2cf0ff418a516593a20d0c516516388fa186c5204fdd8c363f728b0c61b1895457e1188382a2bb1f543ec89eea2b70c7c1798e96a2b31d743af800aa2af455c33986751195455e37f870504f21d747b151558f8a2af2821d04313aa1b0453c50438d661b344eb4ad795021b344ef405780ae2b5a7ebc0571fad402e02b900a9f33015c8214f5980ae3e62739c0571eb1009e02b8026800b015c0024e5b80ae39ca705c0571cb5103602b840c97e3015c5f84de180ae382a6dec0571bc1367e02b8dbc9b3b015c6ce400d80ae0032005c0570015003e02b800e989f015c6cf4c2780ae313a604c057184d2f4602b8c089777015c5dd4b4f80ae2d3a57fc05715fd2b7602b8adc95b7015c56d4ad980ae2b62581c057160501a602b806895a3015c5684ac980ae2b22567c057159d23ae1c48383031e23aa3f1c7e317a1454e36d876109161aaa8a8c0571c06002c007800d00761aaa8a7c65b0d6619fa644c65d191145360af8144a297015c002883d2293096c17a4f6180ae003c7b0486b90d621f415281d2a28f1c444aa514587ce28da8a1c7d902f5450632886550a061532823c057208d44fe12e825b05ed44f606183551c9d010e02b86dd098612fc2e78042a277083c4e9513980ae2b243804f6380ae003c7b1509380ae0c6435490930d4d44de42f8861146d44d604c80f4a2670f9c1f88a3b1c52289a898c6b70cb633563ee8cd4a25f1f1c3548e53225b09f4102512b857e0044595834d013238aa837c85d20dd44a689385650ac6204449151279022206c53b512590222a4a684c1cb1a11448e38286ff04f208fa890c057001a002c00788c2a23b015c79d911d079a313a88fc6ff0e0619d413b823ea23b015c79d86131cb5446e02b860d0c1e001472d4f3b80ae3cec41d5119946a216c546511791922a5288aca1310b62892889c05710a6009c4fc4e3580ae38d2777c1f31ddd3de63e387c5032a3de2888c523089e1392887c01509be0902886c2c30582236a885c01301ed42a60c690a8a21304ec1c451078d6627c2882c2710f41440e3a789f295e31c244b847e78fce2bc2145c3a70516106a880c1b10ca943fe2778438a1fb18f421e50fb852e110287cc61b10a143de31786311ed143d602b879f0f3a0a5c2a48c4f15fe210a879c0ef00f143c60c980aaa1df1c24298879c96af2d5c876c057008543ae2fa8d60a1d325544f3430587e20aa418240e181c201e2873c54d0c9921361ee884ca1cb1fb44234f118b5a3c42871c7670ebe27c4870c4a313e9437e3f48846a1bb1e7c86dc24b0531436602b8643035e30243d150d78b7e167286ac2030d4d434e1f88850976f11f43a78bb6a1a3015c27184db027605040348ad700f5433e4088bb0a19b1d3c4c050cb8b5230aa864c5f91ac1431e7e786a6a18b204442350c380ae172442b885513ca27d436f854b20560d6c0218b56a183015c2e4885710aa27944fa86df205637041ad829500863a447b450bf89c2138c24b50bd8b521fac2a8865b08fa1ad461588450d1942ee23e8bb6a173015c36f854b0b9240ac326835b008642de78e84c7088e300285ac6b5176d42ce4f182a913c142c627e84e6a15f28740eb89c89c8b39144e350ad86420cd44e350ab94461c6c50e50a98142050a853c6b50d6229224a6c9f513d227c44a689e6971f015c0058b8ea14b196c8524d5d8cb63572852c68d0d6e1ac44ed50a388de1432850c9551491427e0b483daa13b0e2c0e08206a1370d6c21d509998a6277a84bc057001a003c0058922a12b1314263850108e1424e0c98b02a12309f4701508f81e6167a701c0571c05423660d89bea11700e401b831c808b0b1c0224fe98fba3fa200fc7d5003d422619d902e9cff1c2c73f50878fd2421a1afc32b06bd2f163f08bc49cc71ba47314d63864a358a7afc6b11ebd3d5638a8f5497f71fa45fd4e41857e39023b5c05702ba01a23b4c76901061daa7f4c3351fd141d638d8ffe9c4b1f5483a401f90be3892004c01f001105ce42d81728047007c0114f0580663c125dfc2a3177d05ee163817aa10f20646864edd80623b72733c81d1ccd0d7e3f5835e91ef16b447b4bc58fa22f12801c2a3201937163ee8dc4969b1f3c5a64eeb8fbe3baa772c33d200524464888ee49cc30d947304ac5903a2b12689c8631a252bae3f58aea91ab1fb446a4d638fe6358a6a7c3371a9d3d7e3ea8f5e83a70cd40e94ccb8fba332a7b2c6c91ec91c8e40b87229eab1f747aa4f978fbe3e5a73cc52d1cf132e63e28cb892c31adc4b04d4d8faa35327ecc65d1fb1)) (q (ReplayFast.packedGroup 6 0x1f2a959c3d524c20f7495992b8988f311c49552b9a422185c315800b212e3d84936885324e548461ea8ae90bd648442b192b792464ad6429892aa5670f5493083dd07fa4aca623c927119e311c00b52b3a22e484430b862b00163d843f09272a4230f543578ae90bd6158c2ae92b1126e24ac8d992a111352a9e18883d513424a6c2f8814106fa4a7c03d4a9d953a283c1908a38953b2a74553431193420c44908529985662f92908c3d524c2104c20792991c724ac49085299a50a0f542f887c90ac61594237803700724a62958c5630aca01f271cc00f001638e423852af8c56003a94cc31909724a62956c90f10810c4641d8310a5471f6c3e88a7ea523207440c8a20a1831f843f48a86862301fc1ea89a1253617c492e9287097217ac30b827f250a0f7422d86af25220c4420192a30dba49949398657084e06bc0a18013014e11c4033805f21824aae54092a9951e2a4c4ef92a79ce227e2860c85524b64302951c4030c2e116c90786291b624a8c952c85310aa2a42951c8211761497604d925c86230f5494d85f10bd601fc943861707ba0c4436e86291b5e4a8c93dd21924f54a8e410884a8623102c41083d50be24a1c2f5861707ba445c188884b25431f843f58a68862312e41ea85f124fa16840508311006e4a7e22687ca9ceb3dbc4dc48219cea289c4108a8ea53b0aa42a88d92a537158c2b2807aa53310ac32b5297871a4a567238832a527128c548529184fe09c494287a2a51f297444d8a6aa51b291c945c5b514ad4a263f08f9ea50f11bc23980131c714a1625b850108e54a0e28087a2a503226c52b527f80ca019c1eb527d895e111c237527b9526217451d527994620e944f75277a4ee1f343ec89f68b1f163c24b5277952a1f4c4fc52758fba1a12938ce4724e22a02936c7e10fda283a909c2c104f63e2e11b81c893433e2c1609213002a0f7422d847107aa11bc0338501209e12e4257864d032e3d140068ba9046e0ffc2038e8124da1b7c4d0861724124994939921915022a3c4ef8e7f1525486642a9218a4e748d44255271951e1c2c549526d832e00341ff823717520b0493689a185f62684937c7c510820dcc2f8526d87ba413c88b92330fc248d430b884aa4d729e482d8a7aa4d32a1473f8a82a46327444c28a2c9f17005400892310f8a11c41ea80651f1617aa933c811103a289a931c27f04ee1c0292fc09713ed48c69099263095e12e400a845b08e20f54930806524be019c008800d028609fc37f85f10aba3a0491881e7174a2e9c2055231907635bc0e583dd0d5e482491a9230a4cb1fa43f68a08a46348c43428a8110a629fa918cd6f24121a146d78a5314c248c42d59232a413482454087db14b92bce5408a9315e62a3a931c01508dd497e92f9261832e063c2f7525f802200345d4814304ee17c43e481c8a4bb05740a1525b951629f454989db0e2232ba8dcc745237149663868780a4af048409181630191491e3f0924714d1495652c855114cd494e52b866314a949462ae859ca49f463c926c34905dd492e50c8551142d492625c84af0b39491e3f087ef150d49169129243a47e49066b7915d247548fe53d8a6114f2290c91ec47d17f548ee3428e6313e6075c4ec52398fee48de3e687cf150148d64088819151d32263ea8c88a22f47a488b5233951a416c5435231909248bc4468f5b9eb62a32917ca7b0e9e29e2916c6df08dd48ae3e68e84a4533a645805227951a398c53f522595022a244ef913113f1488e542847d1491488610581c8a43f29ec6308a789b5f1fa46d74d6f9ade29ec3318a78a43b2a3c90dcc611511486642b8a36a42f277c90ac7e11dc9484e315801508de11c425c85010c99484631585ea9d2b19c474a520f95262a545478c47150148365298a5714b2311c52d520b94c2299c6238a64a4131f543eb8a52a40f481c3f987f114c5481e50187ef1411481625b84b90c99041e08387490e8e156c46952039022214c4255057a0ae233a900c50b0dfd47fe15a87010e5a2f44884d047221147f60c9818d071547ee0c680a101f90c163f68304a3f32a242fc8a6ea3ef393409251f58fc21acc4d243ef85860e2a081c56302050fb61f683ef156947ce2d0859f0a5232b28f8c5010a0e195a8f7c403087d404e15a9012a3db1f6c33f4c3d8f9e30f28f5c75d0ebe2e3a8f4c85310ae28e28f3cc870ae2154c52f51e580d2463c8c94be78a962f9a096c1290259478e13d8204a3c319c4337892ea3bf1c2455f51dd81c60d8a8edc0eb23b30d3c18d51d78b7a16825dfc0b914262efc51d51d5892600ea8e9c5b90b6a26c28d8c495189e101c20491b0a3a3396c2d251c3892a101420191c2a39f124c35651cd87fa0e128e5ce4d1975042e01e810aa39309c43d151c78e1636da7a2c52d032e09fc006419f833e3d128e2c40517520acc1a48403171e0c628e1c00d236d47063b38765171d46fe3b08763171d46f63d2879d04ae0a628ddc89910fd46e63868b8aa36f124c24a800b007546d60b281b2a367003c005800d127546c68a890770d2a1f142d2445d8952117425651afa1da131a8d6c16b018946ae338866f006d46a671591a797ea03148d2c06303c5468e353820317c54686129829aa33f147424b519d9c9a048a8cdc5c11dbd46662a887eb0f85465e137829a955b142c556843d02ce) (ReplayFast.packedGroup 6 0x32d272ac47107aa019403385eb0be206447328d37215245643818f3d063930566bb90b289770c4422d86af26be1f242ae8565180211c4237928507aa12e425d86db107630526eec7c9063a0c541a58efe982b35bc03292371d62185c6ee8e5526a229fc5468c1515294d4691b92a126e24a84948935126ce0c7c9b781229bbb18b431593771bba4d744958f61069e07f407b831c9bbb0c7c91b92a126ce445c1a78ddca6ef0c5c18a803703fa2e3a758c5ef1d62050a9bac3f114014d7e600935f08de11c41ea85f100ca399436d8ca9014e1f2a92ec19124b94dce3e5869706394dc688b8657036237729b7c1b11cd5377642989df14d6270c1a38ddca6db1d8c9aa536b944a4da66858a0ea6cf48dc3fc535996ea1e8a9a8d0c1246e4d449ac5365944e0fc45085363944e2a545088a6b13860aa41f88e891edd305e4298a7f182e2a329b0ca0714163a1c72e535f87aa17aa6fccdf914394d7688b935b944a28e41f19232a6b3289450783f124654d5e0eb89f8a6ab0a543d153479802193298bca9513be28441989316a68b226c530530987be28c2907ca851492299c50692551e3226fa579c84906ff0dfc3a4874715050dfe542874f15150df61ab82f086232bcc9a2837f0ac64c24226844708920df4188850708e64a1436f86dd0d5e158c99c87690bea354c9079209268e49ec1ff800f26a718ac2975347a46a49c441892eca41f354c6ef83bf082220043e58e79856a4d1a236c6df08d9200613b827104bd0df6579934506fa0dfe22684490ac61c14931880106fe17cc0cb8e7886fb0c443048af3268a0c44942844d0892116c907856306f94d4674487f8a60f29fc546865d260d4d3e549886514754d365298a61113629fa9a5c2350e090df61be85f2a63f214c52e8a6b26464c7a907c197246a18ac907800ea613065c98453498f960b0c1608d969e4b3c9453053478582079298cc7c70cea4c624d0c2b513414d166008310a687498c11a93418e021c14270876ea67f064c5c747458e8a2e2a97fc56325fd4cf619887e2a5ff004c27192fea677216c42c8a36a673182c034533794ba15445355335856e0ae46cb5333942e05ec4f45331883234fa996d32d14ad4cbe4298a5d263e29aa966d2b9106a4b32996d05b14a94cae0b5816d05e94c460409310a653286406a89aca64f10ac32a524f8566493a992c1c900f54c8e2dc85ab13694c861a582eea63f1f44643531d94ba29ac44d8a94a6030d2c96352f394ba0e545154e798a5a003a579caf306224c042ec92f3032e141c6009073002a39e400752c185664b0298dc39b072a279298cc0ab00f14c5e5448a950fc6277a98aca1d16da28c27d1cfa3141d4c4e2838472a39309fc8e453118106104a987c6590d5a35ba91bd23714fe1f5454a530d94fe4c2e5468e6315294c26040818f1ad617ca983ca7f152a38945484af386221824579530594b629fc53485511b114abe0028d2e961b294c5868a7e95e70c44283847318024a1422d9301032e2bcc9575303a4e220c2579c821241217d4357920f0dbe1b746b78af31ade49c4410920910624be642a867f14f949a64eb926914f1483e138827f25f21e8c90752f984e209fc90485f50f464be2980c31107aa30042b1801325ff49bc2f952fb8caa10ac40452f9a4e24a94418526f82c2063c0a14e39913624ea4d0d04705e90c4671c831113420f741ea926118de4bdc97c92fb0a5a003c97f926f0e0a0dc442052ff8e8611bc03e892325fa2c247b052fd8dbe1b743b752fb8dfe1c0c3e2837f0be14be613f880100f54bde2f585ef0f8a0dfc38252f5831e01e42b285ec9c730c444d08e38a5271f4c3e789eea23f29fc54a9293150d38e61ea926125e638e495885eb1cf214b48398067223d38e61ea8e39001e17c423887c500ce448a979c27f045e447a978c92b124624dc49d885311354b2e57492cb0bd54bbe005852518df15946374c498cc631226c0ca4713b22a0c5328d8113794bb65478a1115123b544ef52eba5d64a744f552eb9aee05ec510924b13f6364c50f529d93c627844f989e9253a27c2974c5a50b3a171c44f4c4b90a629745358a89149a1544625505f943e417c4e452e78b4a16742e0889ea56b18ac007800b256a425a972c00f0016144628891b2a5c71db483b525f944a497c4ee52e18b5e16ac51e52a5a54a2a5442c8a92a5bf289c0bd89f8a5bb287c3a48a22a5b7463c17a52d99432450c4f54d8188fa360296bc2b31a720c6296aca57149e28f452a891b14b14b4e52e8b0114d54b462a68652a59f1fa454452cd94ba2a544e1814d13f13bd60f98ef4a59735ac224807ca59347542d052c785660bca95cd15d257142be85789e2a207440c4f852c594fe2a345258a69176e2a1a961ca1113f229ac6b189c2a5830d2471552bf8e9e214295ec33b1c5d4ae654087dd13f14ace42b8a30a44f214c913529f951e1d3c5445273948629ec53c891b14c13f164fa886313c92a9e50e8a251556288a188c83b154e0c441ea926113420f7495992b91f8a4a7c20892af0c2e116c238846f00ce1b740f1926524e638a4912862b10aa4aee0058016a53f4acc15d92bb0ac64a7a95dc46f0dba19dc6a98565230a415c4914fc587aa2ba42f5856308de248c7e288cea57326841888aa725660f5436f846f0ac611342f8837d86fa))))) (q (q (q (ReplayFast.packedGroup 6 0xbec3578e13209e360c8d992a5254224ac49b85ab24712f7653f89d517ba28c2a09c00d1f163a0c13787a2a69b00340fe8f8aa5e317941c5514f925601ec03e8079229d3086238806700ca12bc17d831107aa31bc15a845b0d5e4f449d692f1282a30843e28677120617ac0e29117269a18aca099377063a0d2c9d754159ade482415a81cb03c606ec1c183b10d0a4d32845ca8d146a26144ec4c218d5e12bc18883d505f631bc23893d10dc211bc94292f100ca0ad46108ed1076206c49028383018a18ac17b84350f4609e43b84c21a75a4f449238c6f056a1abc88b934d184217ac315908b1c7324ac71c8936a11700347c581fd282530863578c6f27a24d3488b82b5282630848455413a48e2b2c6eecddd1136298c4e88a65219a280a6eeca55139e295c8668a0098434f4415a864d0bca30846ee534da22e4d32978d247209e4bc29d6c13f27594d36923934ca8234a6c1204f8b9f160032a07d391272a4b8aa06c00d046e0e2c2f287ca9597283c51c83e72465240e15a83b11596240aa05d04f00fa12eaa04c37f246a211a25dc6ff27061dba257c4bb095d4ffe6fc926aa75f4ebc07b53bb85524ffa9c2c07b00fa01e482b536595122a0454989df1fca2842961c4a31439496e8dc88551502397454751b9a4b627d2758c203062933c61f88f6e895f3ac4257846f0dba1b7c25c92851802116c67893bb1b5e481432b862b03622cf47af91b92186215452c8a671dd626fa7afd40528063d7a8dcd365258533c675884af08de1b7436f84b908e2019c03283d5250a3004904831124f650248dc9265182a33c49999267280a4f4432c8c7125b146e6357927b281246e49764cf199e21bfc89187050aca4e12a04d3fb1a6e0c5c9d790a90bde17c4315856526ed4fde50383f124d53ac6257846f0dba1b7c25c847100ce01941ea928518020c44a03927f1d624fdc0df81e2a80f12e45d24eb198020f54238806700ca49fc14e93f703c606ec0dc80110e0a4e1c75887690c560a0482b5405944e2a245498ef71421500e8a189f513e23bdc4f054018e922d2a8dcd2652372450c4f889c513ca2c4c4f051b99392287c5118a13237228829ffc32f1edd33c69c1817719e14ff61cd8f96a7f70d4c6c853f98b9a2e929fbcd3727c60bd42b290b2a7eb29e44eb8a3300c227c27afca1d215e287c7af8a22a7e729f44ed93f1946e01844fa53ef92ca28429f6c7d512e14fae4ed8a3712ca28329f4c9d514622c4c50353e785660d3496387cb037e38aa9f2c28d20e94f8e17a82ef06b2031269bc7c90be23ddc69b53e192ca283a9efc81110694f7624c85a2a7b7204441a931b13c6352c50953d98ff20d0c9e953d79456226c51653d5949a3394547534f81ce2e3a89bd137269d4f4e4e8889b139d4d6e56e935aa7a3157431485eaa79f1d2469053cd903a3e447958846a7974a4c7cf53c9951a27745438ed5141d4f1e5448a6b149a312454753c58f3610fa9e1c62b0c994f0618a811106394efe50a83e314514ef67018b8f06354eae18f82f69ccf399c9d58a20a77715743149248a77315949cb53b7944605ec4fa53b5944205ec4f940a1814200da9d9ca1f07c628ca9d7c195275d4ec612781c8a75f06342f753ad8c5a17ba9d5cc8514454ea631685ef030a194a9d3c15b1a6d05de2708176a74b0a4412f533d91a624ac465933d125d4c9611c93249e573cac51b53a382be34da9d0c62924a14c963809091264a1dba9cfca6315ca26ea9cecae513794e5e3e4831d1c064e5c01c5323a64629a452d85ad13814c8e9918a4f0b6626ca9cdc3a5142521ae4358ab49c0f057c7034b8d8fc22e329ccc9ff185628229cbc7c903fa0c729cac7c91d064a6a47dc16911f546ee8dd81daa7134e2450053938552283a9c8d0771d02333a9c7c7dd05b14e3604c8036a7171f3c529538987be28aa257c4af0977300441d44af897612bc3e28565180211c4237928507aa019403384b90dfe1c148919385a70a4e1e3168eb0a70b050c11c852d0bdd4976529925d14b94e0e37f82790e094e0650e8d51140d4dfe50f8d0b1411415e00590972106003482b50e393f2438c4f7514f8016425c841800d119e005c38d914ea6fb01fc3b74b758e36343a25dc4bb095e3004238846f250a0f5493e8065097215942ae87c510421b8475886170c5a18ac95292a125c64a6c5ba8e80a6f729fc72e8a8ca6f34d9c9ae5373940e128c5065371894628da9b5c37f108d497652c84a314a912be25d8311095d456e15b8af4895f4a9437384af09721b843578c0108e20f5403280670bd617c48598f770c2e39948548d37002216849b981e325424dac8ad93669cab18ac00644bb8976395460088aca2b3284c1f389fa9cab12ec72a87c5180211c423783d500ce1bfc38291230eba497411c4e55980239548ac8f771f4212e40d58ed0a6bf0cf449f5159a46e12ec18886af196a1b6c860935f0ebe45643ae909123d6003484b88cb1256214c3fc831f06620c6c785535f897632d425b935f1ca94dbe33a82390e014d7e23883d500ce1bfc381867526aa08fa72acc011ca94d4633a82330e094c5e4c08f0aa3bb0c7418a91dd006d47d60f991f49cab12ec65a86db1caa48dc88b9317102243041ea85eb0c2e36ca72ac4bb0622395292ec62d240942ce2f5925d0be132d67d086e50eb6) (q (ReplayFast.packedGroup 6 0x13eea17930c88db28d444a8a0a86eb08b413c928300d10bee2b18f7702ee4e0c0074109911a04242f592051f410426257888d06ea11b441d81091dfa31bc17d845b0d5e13ec1608af5188e4ae49388d6f25f2489227dc6af124e248c42a80170dbe1b6431488cf124a36bc4698bb7127511b61ba888d095e0bec22d86b911b60e3438685eb259650a457b84fb15ea0efc23692b9244a384e91a92948e1b20ec257888d06ea236c35c8efd0be20ddc17d870d15ea185c22d86af188e355e91a837f108e4b3c3f48a831cc629e265aca0b14ca3fb44de4b659aa64882386cefd16ca1c3246dc6b906ea223425782fb0622210446d92cb28520b048af48db9dfa3ddc65a870d05823952386cefd18de116c357892711b6248c00b87d90e1a397a65acefd1eee116c35786df0db22d941608383046e0034319924496cb1b6463786af0cee249c46988cb1aa63b5449746b986ea223425786b91aae2ba42f585ed2316503c57b813f06f2096427d846d09c212bc5b28675282a4c925b2c4fb08da138403d8b65196a1c026abc83b0213311c35c8311095e455c446810918de50c465ac66d2709042618884af22ae0dd444685251a763e8436e81090f95311e91683748d730dd444684af0622374c42086b915d217ac8c5807b00fa08d45d98b65a5fa3e8235cc6b9062212bc6e98375111a2d9463785f1270a19b46ab870496cb179c7d083850dba0b0c9c246b9862212bc6e9884106ea12bc36f8fa118de233c46586d911a6116c17d92b91a86236a1bac3752616223425783110d722d948c5940f0766445a5b2c311095e2234985837522ae0f546378f7700f6384a35ccdd310861ae457492b68d73374c35c8c6f1eee01ec95a46b99ba6179c1c28387058608ec03c92b486eb4c2c623888d095e0bec18886af2846455c5b28ee106ea34ec637892b11b6234c00b8cb50d710dd6a1884fb22de0dd2770cc4716ca0c44257930b2846455c17d845b1dc231bc49588db0fa6210c8a74ee1a616311c5b28311095e508c8ab82fb08b6179c420838524ee0b0c8a74b659dc20c44257930b2846455c44682fb0d5e2d928abd04f0bce505a5b2d1570f8e34ec637892b11b600e401b831d16ca24ba69dc7c70bce34ea8abc3d528613b8698584af06223b846e9c2c11ba53b8662386e50972508c985888d095e0bec18886af108249dc8608ee109f6179c1c28387058608d49ac8069035e3b421bad4310bce505c0bb8109071608d411d806902d20dd4a1692ee86eb430493b892b22ae236a084c2c306ea01ec0845157996a1fe2770d27718de3ddc8ab892b1dc2236aa18c5f106f21c12a0bc2c1282d50b60ca80aaa85719d49c2542385f64c2ca079277095e22348c582350bda04fc2f584e1188e0c4435786e12182508c1c18bb31cf21e4c12f542395d22bdc1d9825926b219d46cf8e8300194d667cf892aa61720ec9858c4705f6116c357922724494c2ea1584af1eb20bec257888d285a3bf47bb942b188e508c16083110d5e1b9425c84b726160e0c6ec81e1038e18ac7c5530ba1824ae422d935917ba50bc98553599dfa17c4860923502760ecc0348617118210cc9ac542d988e430425794230582223417d83110d5e50a41188383077e0ecc95c8f9f285950be95c8f9ea85b27dc5468a9514722c1453f542b988e1b8272ac383046e3952a14c5eb0bda13ec09d8068a84f282c1f38a34a847223425782fb06221abc9658efd18de3ddc49588db00f61f4c65a87e10ff2384e41d92b4996b00dc01c831f064e0c6c4974c47895e0c446238e131b0632d4a1182c1047a0034a12c13f071532d636d8cb4a847311c336888d095e0bec3578cd51256236c00b88cb0fa60cf46d2540f911a12bca07918a99ab0b0c3e54c47911a12bc62386db1f421abc17d8c6f1d2a3352620c3231881335622d88db119e249c465865d19a94a5e94b8382a84314a429686ac988f223425782fb08b611c41ea806718de3ddc2f581e7188e18aca0fc2c1282b19c47c5941383fe0032a07c3bf108149f611881c8a30b0b04a0e488d895e0bec22d8565111a38e41ea927d209e461293ec83b24f94f0e1508a0d1ce2271a8c2c8db119e461489888caa4fb15944468e3908de1b7c9c2876924fa0f5494287c9095e0c449d6935320ae08dc1c585e52409484642a8a849c731b74237488d895e22347ac940e911b12bc71c940f08e2019c17d846f03ce157492384b907aa4a1444693ad24214d5e9ab89dea4231f243e293c3282522362b2855d0d5e24ac49b807b119e01e449d85ab24224ad4446540f8dc238e641d847100ce0bec23781e70db612e493e83d5250a15942ae84af06221abc95092a5281e413c71c540f8aca1f243e2941d282a4f0ca07541d80f601f403c92e2a8371d1c5495145a28a2832a0cca3307ce2822a0bc23d071549ae5038a3107ce49aa939d27314f93086518871114690bee60082fb097211ba17dc4af06220f5417d845b0d5e11c4237928524fa48240338c210dbe1b7463782fb056a4f449d693851b5e413c6b7876926a6415c11b838307620a741bf926918760a02a0ac671010201fc09f876d071650360e086ac984311bc61084af05f6482418883d518de4eb4a0a86db08b64814315940d1196249c4678e7f002d503615a86712819505625783d5275a4f4423786db18de) (ReplayFast.packedGroup 6 0xdd43058069269617cc09f90c1002a12e4942831108b61abc88b84fb208e0ad41c1824d096e19540d98acb06960c52565cacb1bba49aa773ca39074a27da087c1090a0e41cc1ea847106ea182c034934b241211cc25c928518320c444ca85a30dc2158c2f9889f21821abc880911715962f9c087936b1dcd12de25b820690e3182c323887100d136364e88a6314ca280c0f98d8ca8671f242ef8ebca8631f8454387f1141d50be82382b527c550b6324843ca853273c0f98a00a80f27cc6a58a34a74b4a04546538b8a864d4a9b5c9a1056a093496553078e2228c2770c03b006e168a732d173046a374c0f284bb852e45cc12f43758212141c1ba84bb0c731b7423944bb8212141c1ba8d2f1cca0c448398471002a176430486390c1618ac31e940f24f601a425d87691dc139963148e64a5f329644fa87df276d496e4ed8a9314fa288c4fa92bd137d48368b98386a417273c52b915f94a639c44f44f778fde3392732c1090c123992783cd7513d21f6c4f74e659cca0dd408485d90c2e141c600844d281e11cc9c186dd24b53b861488b3d087a082412782809ccb0dd408485071a5f1b7c23945d7942a273452289ff12ca28a21bac1090c120dd2280c2791dc112de13a915e86eb3c1c22d86af0c524a841ba92a5241a4c1c44d920a86eb18a495081090a0e182c034863d0c7612dca07862d1e0e113400a80130bae0c4422d86af05261e8c3a183751cca445c97c843f231e0c7c697834f26461402732d2350c524a845d143758212141c25b940f0c76182c03482930f461d8c13c8f070c5a176c188845b0d5e3af41ba8387077245cc7324f07896e113408485d92706503a481d2a32716296a25bcc010213042400985630892113448184b70bd5305e1a993ae920721042f88f770f960ddc48744b79206305c0848449089a0bec78384b6a50f03147154f07a81e11242b1845b0d5e4a1c36e936b24f6501c783536b8c52208430b936aa50f01fc94351b99ade4e92783cf072371508e1ab82eea82b14b43b6540f8c5618b400753cb802a0794371846b1df9496e91a936a9207042422485631eee305c22682fb096e0c44315800f120649ec953925aa75729645338a0d1fda26fa953c2b507620d5c6ab525ba41249c422d86af24b53c1e42a8a8f13be4a9c54049038212158c224844d05f60c4425b86290be204ec60b89031e0d4e9633f923e9e0f158c314844d1e0d4dae6d7936a9e0f48d430b8d531b623e8272ac2731ca9355e1c1826d0871240e00a80131aae0ad41d88903070609340f14d57889a354c6d8920924e2185c3578d570dba1f2c1bb8f071006190421d4f0788e6116c8f8880903620c7c7838e5d26f7291c4ec89f314ae0e844de4d5788b61abc6ab4efda2e63bf4034537986ee39e412f4c179076042425b8c170892158c31686df250f4a1c2f8536d949a2974544894b14d54d9e42b8a2b145a28cc4a58a28a6bb4c9451f93598b6e26d2992c5a90b5a26c295aca4314a616dc4dc52ad8e22314a922c857146228ac5168a33247742f45144c17821218b4315800f096e11242269383182d39969048d6f0576489491d926a982f158c36c86290dbe113422d86af0f960ad492244b7821211242b184b70bd5140693b87fd182e2a5225bc1090892158c0098501096e17c47bb92ac9897312c95a44b7896e4a9428081090892158c00983110be23ddc732890f02b64be488b530d94b6154453453098662280235cd309143912de08484490ac617c428080131cca056c032844d05f64c3435c84b9096e195a35cc45b246e1abc31586290a9a4a8432b85a70fee1ae2986c31102121404224844d05f6158c2f880131cca056c0318f77121e42cc00a86af25f24c3436d90c103c64d749bc93ab27954c3608485010ac611242f880131cca0194239530b8fc24d9a97cc62b087a0a5400752ef852a10f2962d33b1522217451c52b5950e292c52d894b14d114062808109089a11242b185f1188e2102916c9e903ae273a35cca8d14fe2a44385937a8a030424224844d05f6158c2f8813b1eee005418886b9254a445c95a829506ea4db4280864322e610f21bac6292542005430b86af06ea11ac62592c486eb4a9495a9117052a0dd4188806922e648b488b92b522e63bf295bc3a5198d457e137825e8d730424224844d05f6158c2f8813b1eee1ae495b86af0c56003c226831100d208b48af82b52597411c1c152b788d61b9a941cefd245b39e41c1515f8ac6354c936861722be3c0e7818a8ca2bf49b491b8ee6a29f0ecc77e4fa1909611b464291449dfb08b49d24ee184ea1ab272fca0f07ce28e246dca31112a281a446c1d719111ae60848449089a0bec2b185f102763ddc22383110d72236c15a888d208e0ee41d885011cbe003c14c870c911b11341c1888d04da0dd2446c015111a090246dc6b90212158c2248f770be204ec226831111b6311e1bb87ca91b700540f2844d088e236c03485011aa6311c72fc7630f46395613786ac988f00540078bb7840a508246dc44d111a0a4c1ba825e911b003c386824b07060aec0e194208d73042422485630be23ddc09d83110d720ad4372846b00d2411c1c1822d0496003c386c51f0a5a1e8a35cd0c1021211242b185f11eee113417d813b002a116c357862b001e1b94235806903ca08b4149825f22e6))) (q (q (ReplayFast.packedGroup 6 0x172c14a93bd1d111fe620a87f915420d144e389a717ee4f62a1ac26d0e051fde4c2890306221b9486086af0a965234a4b831f06860cc41a387f70c5a18aca4a94350a96211c425874307ba1a3c30581af1da210fc2e582951df51fde2a5948d0d5e1fdca1a85a72915525e48190c117111a3e5e8868ea92b499c4088a3b212e45cca49c75f052a0ffc86c843ca9230e141c1813b28f55236396810925d9261648183110dca43044c289cf0c2e1abc2a58b890fee4f4c2d385b923d6269c4e391011541520e39383a71bcd47ae2a585bd172a03cc8f5948d0e5e520aa47c3490566122424291c51c824dda603c673180d52362ae92510b3e122424280f126de3b828c6c3a9106926168c6861712060c4437290c10d5e152c4c287f70ff2169c1988347286a522c303864ca86b28aca1a889b2461522e2a5947f220219543ae875f03563beaa44c1f10eae2692a1ad43513f951fe2a5947d0e5e0da2a3ec069035e4ce2a3dc23500d14bb639684db0c0e14328c6c6171206430435789d51eda294a822c60911593db63fb87f91136169c2dc833114c226e47b68a0681270eb40494311a1821abc4818311208a2762675c24d19d5411652b87f70ff251f494085a70b720cc42ae89bd1dbe282a6e7c09520892f7623487250cfd15fe6908a1c862320646e790c10afe275c5ee86af0ff2212c18f8331068e0f7450489bb056607ec1884bdd8d5e2f72694c60922f52f7630b87f70ff2169c1988347141226ec7b683108aff20646e786e521821abc3a78bdd1a52211c30b857f15ba272c3fc8aa1068a271c4d387f70b4e3db49ec457f8c2e48e42d38bfb08ea15fc92889d09a531d3c40c87f906860cc41a38d2915ba27f44d788470c2e1fdc2d38f6d27ad34a619883431a5231841068c8928f64bb2694c9fd056634a25eed0c10d5e463456e8bdca31b27546e790c10d5e46329a2c509021d4636529947f068e26e4630918d2689521e0d88be6a8ff24fc5405293876e210a7cfc18502b606ca772c54b0b7a19326e7d2931b9e2b747cf4b0787ba2c1a6e7d47f0dca1abc8608dcf14f627cc77289d8a90b152c2de862906d2520e8fa864c9b9f43046e789d713e23b9453c4d2998c21fe482d81e9063e34a26e7c74f246a43046e78a99108e169c99186170a9644026e7c74f0aba2fec54c884708ea169c6e7548193aa2bec503547fa46e3e7a8e9c0f1090a00ea2ddd1d30b7626caa3ec629250151ee1a489df251e0d1c8c889c2a8f30d242a4879b0a86463c8e28438a8ef471418b54758a9201a2a39c343068a269aa38ca1f0e9e28827cfd0c10d5e3e7aa37d293251151b6040862d1ae151ae4ec8a0b12ca28d2a34c6030c0221eaa30c0e3006d4a069408a64a683199434648e391c651840fe9340a8cf169425a859ea8cb1574928859f12d2518e2f585f30c1642a2a30c1c111c5517e19e8347135136fe1ee8dbea8bb272419889faa8b745cc8e6545987121bdca2c533da4ee43048b994570c2e516437b84e3071230e4160933ca8b317c43e48389070a08f41ee91291095515e8c585ef0f921bdc1c4545593f20c9c5085453a8a644944088a89142228ec3a4906ea8a7212c42391450e925062a28c3b304a20e0aa27c3dd161151361ee8af2a39b0aec8e6544b82ca194aa24ce990ff9511e09d83daa88b116403d453d8a7a1e8aa21c3bf15b55106304883aa87f1024203800ca87b0b041c58281027e003261cc2c3187150ee9318197263950e62fa8830a86f121422c543597ee26ba9e5d1f50bd54e962b185ed0bd604ec26b8068a6c305045748ebd23e94ce68fa84bca65f0ecc6ec927c897b194c25e8650a3cb0d548f2531f858624aa98ec00b1ec14c168fa918a966716d459952ef863a24ba934c7c9071540c615d9030a01f1d7c8074de5a4c637928fac607267147662e09100a0e713843ae86fe9bbb0ff48ec4c1987fe4bba3ffc7f70ffe1f344ef8347138522c644388b1051d2c361a387fc89bb13740074acb90a64bb23f1c323054230ba347c36900d113ee54489df152a28ec1a187e2897309641ed448f8aba17cc0a08231045a00ec247844886eb2a1c5fd8a8c82130424283810f0c720dd2257c3571c5511262b1800f027e17ca1bac1090c120dd408484fb095e141c2b184490be605840098143030a4a1423984b90ca913ee91b81090a0e306408783750bea1abc1ea907308e611c425c86db0ac6167495292a1263a182c034934b24e23582087c1090c12043a188ca551136298a087c10f0212141c23984710ac6004c25c928507aa0dd42f9860b096d043e0848507021e34bc90484710ac64a1483983d518320dd4188845b0d5e17cc30590d7027e01a46d7934b0ed214bc007822d09f64a9c9e544fb8ed249c46b7927b06fe49a434781e905020a0c33f878114f9043e084850708e2158c1ba860b07aa17cc009847309724a1408784b78286061432a410fa1820424283860b00d20f5490490730bea1abc9a5810f096e447c95292711ac24a3a25bc10f0212141c83983d506ea182c034934b218211cc25c92850bea0c4422d86af096e45cc880829726461e8c21c874309f60d24565931f27912b2e904931d26c22b2c53489d114c647d45304acb961a398c9d244fba18213ec997930489f74c749208b0c896f04242838473021e41cc1ea84710ac6) (ReplayFast.packedGroup 6 0x1c4454385bd0caa06ac63185bd2792523c9284b0d992a27da565c15b008a445c54390c1259a2b2c315862d263a0a543af90d9088210f434789dd063e0f742018fa314492b2e022815b222e430437292cd28fe1e2c3c9875d0ebe375498e8a690356110421e8be7063e0f749aa84051382289463d8a0e89774a7c672415b89762b740ad44ef8c8206c48bc415b82b618a425d8d291206011442d90c10d5e28ac51685ab289112ee0ad86171206011442990c10d5e445c5448a5d0c5218ac3168a6b212e16ac2a882950976312c6b3854b08ea277c58684ef159643fc4fc833d0ff943fe1a4918f087e19040d890ed268a1302586c403159513be35790fe8977011488b815b0c56214c3169097052a29743148a6b0b5612ec48190c10ebe436437288530d5e3b444ef85cb161a270a0adc4ef15ba056aa1bc5511401056e2778d290976011442d8a31146650dca1d883b0f2a056c5a7543b8d5e152c74c864d0b4e30f2a1bc73710754d8e0e58b188bb31524084850d0f464724269877089df01144298a811512445c25d86af0dca277c2a584bd0c9a06c42d389c3068e30f225dc60909761764481804510a64304357911714ba18a4305862b0c5a47d431e829714d6425c2d591131596100c277843ea2272f443af822e8d1f45cc1ff843c89771b9430484bb008a214c86086af222e2a0452e860723ea0a5c8898acb0d1e172c32389c3196e27e48c78c5ca227181c2a588530d5e51fc3ae875f212e06ac5f38655138616f49b1840510e232dc8c79112897712ec37253d98022031225dc609008a214c25d86af222e2a0452e860722e61a3c43883fd15951a3e2a58a8913be1abc88089c3068e16e461e44bb8dca182488b854b259a182c8fa868f17a208d43ae875f0976425c73c813f080206ac8fe8198a6d332a466a53619a4228c29adc81d1ad94cf650c82a313d534366868a469f4b3e944f1531f811a021c4c3847d09554bb68b99490a59b1524a46523385660c528eec4671cc5099e3ab89a504ce21226bdc9f3073628821cec727073a379a0add1f50c9a194c0d6815b1af617428abd157001932ae0e58caaa2af1d7c9b7510983621102878c67309c62f5a867c72f17a204ec8fa944b28ad403e26d904e9ec30b0c9b090f10015367e44284db0e09332e33984e320e6403c2244b8982d60bda569c13b0be5221615a910900d10c463e285dd2695089e2a492ec808b089c022873715b61cac1888e7326b5089e18890c1152a089c1888885152a48dc022878b0f2e1c2453f86e517a21cb45698a2512e228e44ee8a87035e318c51283c518ba4da2569ca950c2e2894a3f8971147122161888a952182089c18880450e5e2f4439690c10dca2a1c53f89dd246e332c09d86af23ea22143148d9f171227dc0eb8a9512c23b9c7dc8ad29b3f0ad482394589997185c442c13b23ea4ce40b29456808b0c44022888526b63d640224885a08a011618890c1152a0114113c227150e2a343a790c4844f29fc54a8a8d0e22277454386e50d5e089c51c888518c7314c4fb4885950e2a3476a8a0f06920acc6308c6320b5089e5468a870e9e43046908a250c2e1abc1b28227199629a2113ca8714fe2a343a78a9512c2204432d899f12be4304311862524660fa455a88851b3e07b41134d9f8e221bc2665c5bd24a20dd623a837496d70504161936116d60e2c31a823b001521ae33a82c11b3d01160848f6121821b941888a8710d6332c4fb8a95102248dc4ee884b219e011451250cf8a9652348b9884710961d0c1ee87a328fe455ca488295281e4c7a6eac54b0c5216f4a42933d0caa1d7c0d5931c99970c444ee8a7f13ee075c54a9237150e1b9486086af14723b9c7dc806112c24f6451282bb15a615747b189950cea433c49591dd028237541034ad394b62a5432d899f12be2474534855117ba204432d8dbb19961f0c16a8461054e2b4a8f5d04f1ba6136c8b94e6585864d82435c61713ee2a54408923713ba29fc2a5948d10d651fca3e875d0ebe399498e8a2503560e6c25e8be70bea4b32732d3551cc921ae52d89f703ae2a5432d899f12be24743578a391dce3ee49ec91eb14d2188c312855117ba075c408865b1b761f0c16a948908c20a9c05d886a9b9f0fa46e753d99472338c5074f6d8eaa12043464f61862248dc53f8a870cb6277437290c11eda3d829aac3ff08024c7299ec75d0a8212247084f6d8a963db4316862b263a1d7c9aa4f6d8a9652348c786af28fa51fc14b87430eba1d7c98e81ab18ba2bec5074f6193ba28e47b68f611f2228928f5c62923d54bde204840726393d862a5948d208e2a847b0862d0c564c74a1d823b0cea19cc61c892a9edb3db42a3948c9edb2a5452d861712c2267c48e8f61144a3db4301860110fa0f8c30b8811133e257c28c88490eae2ad4312896514d247ac5074f6d96da28927b0d04715420ad47b68ae902064bdc49584e10cea08f48078389027e3d827b6d1f5046a2b5461c8389125617848274f638ce6138ca1b4b8982760ed48e6933c95430ad482394908fef0224045841e86230c4482287f6930b002c7b147f9800a21023fbc90321821fdc52989d50d5e3db444d862914c11fde4c2890306221b9486087f713be204435787f913962e2418f854b291a211c425874307ba1a3ca3f860b035e18b43158ed1087e)) (q (ReplayFast.packedGroup 6 0x32ae6558576a6c74d8c17754d186ae477492793f90aca158ca64ce8b298706e401c54c18aa2531259acb3513a14ffe15991c526ed47761a691dca5af196c58c51dd9cb20acc9f387cb20ba19cc9c650078566318482d81e907ba2f6225dc3f1200d013602286df0d5e531c022804d0dbe1abc96b94651b5e477425d8a6aa3bb36bc9ff923f1b5e51ac23391dd14ca16a49218ba70b9a3602a35ca5d1456285ca6593d4a5af011436f86af24ca4ab49f7926525ae4ffe5148a15299a4f5642b8d20a5af4f5493291dd25ad4f5695993fea5af51ac51052ad9456530c50b4c23a372308a920c4672481363652b8a53139e4ab44f44c23a4ca320c6c64aeb802603d2026c0450dbe1abca328aeb1846531c6d791b9097601344e68a4714861c441a88c8918a631840e589e703d24fe496b404d9ade013423e94cb245e15442d484671e5e03345b79240a6eb4dd450b4aeb808a1b7ca3286af15d6308e51f8a6b14ca293c8ee8a6095d7011435786df241235bca6086af008a1b7ca328c2315d61d0ca6493111b5e4f5402286df0d5e5344a6989cd148e1c446448c530396493c4f34c23a41235bca6b8a3f14d629945278c2314c151962df9464a9af35bca6b91b9298d535e9048403080a425c006800b001e24dc49288cf1846249a8dcc57d1b5e35bc8dc804d29ab27345238ed513fd46e62be8daf299a1d3c23e89d91dde282a575c0450dbe1abc9048aeb29aa28fc5358a65149e29843888467237153562df855d172a4944291946299071d3c5324aeb808a48246b786df0d5e53042be8daf008a482441086df0d5e2bac25dca8f09762932575c57d1b5e532402293110a8635bc36f86af19062baca6854d38afa36bc6b7804ca9a315f491f4aeb86a201344e68a47147a2bac8fa829706d2097422081b10c8e26c45d289e7299f17d464a4aeb8e2228544bf88fd0c9a169c2e68aeb1361320e02293110a861b7c35794cb0aa248bca6685a908ce346c2fa864d0ca617340d7842700d2320c92054cd8e9e291aa65c74f14ad532604080650c0e134c1ba53ef944e277c9f78a3aa98f48246b794c19506530454454c59456530e5008965139d530653c8a5518462912a5fc549231d52f619189f68bbb1f142ee9201a40238caa5dd247297331c453454b79456279461789aea96b149c27354b3a7d62a12a58c15f00d152be3578b929ec7519c7b180ef171d2a663f08a989ec73d8c01b9466a95b27bc32d89f0a95714ac293845900f952a63578e84a94f13845eb54a589c238caa51d4390bd54f5e3f093d6a9432b4412783d6a93f06240c98122a93b4c54418883521561c6c1ca8a369f93002c0068fc9119d480626d9200a51f1f84947549b80ca142c1ba543194ba29ac64a89f8a7c32a1ca1893e0a93313f42f95497942e50a45cb8a00a0e72f44839549594ba16ac535499393264c7c4bf548d801a003c46752818fc24a02a45ca55149e42ec51e5485835e194a3d8d31b0f610bee33984e305f535063e281411a8230e2a3fc7010f8e0e2a603c563180d51660728036a8971824838543b8cb650eaa24cac90c1e2b3c41f543b962e008c33f53cf8aba0afc07894670bb602aa9e4c23518714ce63a49338a6ab2b24420534594660ce44f853399a42289299ac3c718b5446e88d8f3aa57f2a4c51d93cf144d49f60b1816505e1489e2de855d0c9a12c42ce4dcd9b9a4cd28bcc9ad135e2db44e14045808a1b8288cc6070a8a193287fca590946297286cca67094629aa7d1c72d201d2b2e0f181bf0376367a0adc2c124f9043e1608388808b4304022815b150e043c5658add0c2e28e43048c4b144a20741f188ad257e4462565cacb021e1824a208c638f2a512c5a74c4b8c1239ca565cc5b021d1e4e1f18850896b09dc1c2410f82b629fc5438045218248dc88b8a95021e1e4c30b862914d212d4525894b14b512d63148811150e1abc4ee8c4b151a1c445658a2521b212d40d889c10e2229a4408899f123a3e8c52d44b5950e18ac316931d0a96277462582950d5e3b4425a93c9080643fc63150d9871a17d441b4c4b93ba152c316862b263a0a54966875f231e1e8c4fb8b0d8e12314a3c9c045222e43040ad8a7f246e043c3728a9510222a1c4cf891d0d5e277452d8793151a1c445658a25189629a458681b113823e8e9918aeb8aa2196c3e18e5d166e2bac63082b108c23b726eac4d31f461432586ca5b097a4ce45f385f507862c344e04acb8762318a3c9ca5b259a463ca3f89f70f161d743af8dd5263a29a40d584bd17ce17d464a89c08bb30a543af90d8821f056c54a8045222e29fc54386af15962a34388810f0c5618b498e829513ba4f2420184390692318a087c15b159629fc54a8a5b008a1abc0878a4b08ce489a087c15b14fe2a545658a8d0e222a1c4ee8c6302b6011488b854b152a2b2c35793c9021e12f40d781ab0c9a12d43c983490bb210e23c9c793052a0a5c98e806909a614ba2ecc0450a96056c88b8a9515961abc9e4810f0c9a12d425e81ab035e06c42168403263a320c03485d909a63e8a641c3490566019c178924f018a31ee04c81df20b90dd62f58c830bdd043e4ee8a7f151a1c4454391f5052e31ec32381b1035643b463182970a961abc1a4843908064c741ba84c1021e0f547d1c78b0a5d31ee62e8c62989727742a58a95151a) (ReplayFast.packedGroup 6 0x119c33f93db1f3a1c9c27886031ea64122053c4af009a1abc37188212186499491384bd0362029c54089df14221bf460540a7814e3c4e42a9220814f49944ed8a7d13ea4be46298829014d20863f4927b25723c4c97c40a38146181c8618820a14321544184afb94b2428453e4821895e013402286af0dc61724410855d21ae2e54244848509ce518a410d26510424ae4975837f2556215457d50c3809a12bc02292b90dc6172420c8b3d24f6496c3f48f13a5be17546adc4a3129b450c4f746fd8e922a4a25bc74914f90b16040937c828709740a1423395262a045268a6b0e923f2a0dec94d13dd03be2858740814717d4257804d008a536c40184b7280a0d6c8fa80a30466079412d81bf037a356c9a840a3808a0134257940506b6200c37180110aca082405187cb014e435c5ca8489096203bca31800b264e1be437e82910501029e91092b921c6215452c89db14fa28344df89f503ae02e458d40a38aca488405380a30be62e5427090c2846701341198673285508ce02684af0bea488430591f5280a1b8c02282330f960b14789825704ba050c2f984e121862e545f48b7ea187430c871d4311385430e42a93952185050e9378fc702853c4e37193511e26138497e807f21c603d45ca9221272a215452e89c3192a29aa9caca6714b232544df5221a4ca3d7a119c7c90ac617749c293950466488225bc04529b6200c02686e30bea12bc95c835106a6182c93d80cb29a212dc3398675270a4f3ca4654dfa5722a049ab8b16a9a349eca6844b7809a1f2c15e82bf270a301c27184b1096e17caa02d26524f64be4a0284a327d1536e02686e3008a172440454d18bea4ae42ae948d9b5e4f6c96f53e9a7d22872a33cb1314214fde2a88da2a577003495d4afb9516198c57d53f5819a4172852c0fb01552f6601b8b2a895f12bc540804d15262f643a492cf0aba011437185c30b3a11d485244af97b201142be804d0baa12bc53e87e90e9221546908a31180a2e92924d38d1c5512be5ec804d0d5e12bc9fa84a31ec72a2c4ed8ed5141912be371855d008a170c2ce848509123734a33924923ba39643e594631ec608249c686f90dfa12bc2058281053a4eee129825505e92f665ec8a6b0fde013402286e325864afe93d92be97b301340228bd90baa4eec53e88550dc64fbc9fb53bb809a17546d780450dc64fd496193baa7eb011402686e327df17245d34bd9a7de2f629b0c8550e924d8450e4bd9809a29f43a48a1d008a1abc37189d5258628c45c58b130e12281c5ec87c523b94fbe022804d0dc64b0c2ea8daf29924eee25193eaa58717245d24bd98566238c5958bd90326498c2074afb93b62bec5064f23801652322ead2c3144501362ea80450dbe0134a3289f1008a29e436f8a4514aa119c5318eeb13763c8c9acd3f5143d013602285d50dbe01344eb8a1f28ca532450483f129ce361a91dc81d0f85361e50f82a913760cbc6c345d58baa297402292091502196c36f8a4d144e01343f486af259a519491d935929924fba91dd357163142f62fa93da986b0fc49dd45d5808a013436f94650baa215c61a8a31145648ec5164c35808a1b7ca3292cd186a294c50e89d514c2154485e94d129ca27bc9fe89b8a17b1b7c5218a6108fa281c9e28da3137130d602286df28ca30d450c8a17217a285261ad2cd0dbe30d4a6894e529b2273451e89e713624ff615193fca9b353b495ed0bd139e27a495e89b2986b1b7c9e294d91173537c32d87e908fa42f4a6d45d5808a1b7c02694652412499c3f488b9121a253c521898f14a628744ea8a610aa216a461a89ef05460e6c7cb89b91e4628c419a87c301220b6478786650ba93c8ea7293c4986b294c53085510dbe290c23e89d50fd253245038da313724f144b28a309173011436f804d28ca482493386af1e4622e461a89c9142e285450989e3215e119c19a83a51b7530d636f8c35139a28a403089e6986b1fa4a60931b0cb653142a88c3529df30543e154c593a228b44f583350546331a61ac4670cb61abc20c8c3511ee3bac4e254c1939e27a40308a2a91730134022865b0dbe51943f486af299253044fd8a19139222e450a54c1808a013436f94652992482479187e90bae1fa4a6089d1145a259450154c18cb6482493387e9298a5304a7394e91566271aa74c7e911ee26bc4b289aaa9cf173445154c9974e0d348ee85cd0aca158ca648d3e9e47196c02286df28ca1fa472694e71432272450b924b142a11f42d488f70b0e3bbc4d680cd1e4606c42e68122a9cf196c02286df28ca4b34357935929ce273451e89e705460e6c0eb8c3105ba15bc93a54e7a9d230549e294df0cb61fa435794e129ce31064e78a01285227a462089b2a78b1b7c726835b03621734091865520da064c9e254e9a9ca53a4a76c9d1149e26d44f582a3073653ae19d8cc6a9d3196c35794e11ad2539e2338c3511ee2dc44e24c35935230d44d34d69939e27a491689b307360cec6b454e586a21b7c72681b10b9a048c092865101c6538e30580c8a6b339341ab918f29a253749ac94d99362273451f89ff01aa07cc1825359a9b253849ac8a4ea9c316a42d889b2a9b35364a6fc9d1140612ec4da54dd83621734091906d032610eaa6cc65b0fd211f4a6e8b350aa25362a6ec65b29ae536e4e794d99dde2802a6bc4671632)))) (q (q (q (ReplayFast.packedGroup 6 0xb1c54e50bb86924a622c7c5290b1d4126041910e9faf0ddc9d14185830a4e9a77fc2b52219165e2cb8efe9e2709747eb44218112022c2104d71854652e208cc04d023235c47898e350c1244fc62d883b1b362b240af8165100a17bc32985c9208b13842a6500da73e28227f8c4ff0e793e4e2e1859f23a616727afc6bd1da93c4e08c8c638c1244fc62d883b04ba3c7c6cd8c6307a135c608c904502322b74694860918b620ec6cd8b4f02ca057c32985431ae1375e6eb8a4e9d8b4b3c96f46bb9d8a1b0c35d89da9d8b292435e89cc9d6f285c52a8a4f13662804a1480d5060931260f983008d7328cc35c8a2a97731b0c6244b5788fa1b0c5fd4b418b9a201259bc3251fe11ae651689af14523ecc4fe43a38396338a1ccc1f3043904661d1811882872ee4549411982862a0452e8a892412013453581190732293435a84f104650e6653587ef1502289c90490b90b922a4c40786b1063e0d5c4fc8399072e277a08cc14314ba29ac54487ef2412013495f8a6b15022a2408c8a4d09e316a43f790ba82331724407811916ad050e0a183a38b7e530a0a1c3a3009a050c2788a79167e412453e44f187462d042788a550746050c35c8a4508ce013459b8e758b9a3b1259bca6314aa01344dd8eeb167627c235cc04d0b92203c6d7921106a20d5c7af44f18286013459f81430746013427886b9101e0d6c824920e8d73173480644f182860e8c02685c9101e0c7c1ab8eb71e264df20a1c3a3166e050c53c8a7d14c23e4c2e48a430d761ae42788a068d7317344dc8a31143a0aa435c832b1ce93e4e50e8a31072a29e4026880f27d20be48c092b682870e8c0a18b418baa287a0a1c3a324123e4c5a083a30286429c278c3a3241201348c0927b09e146061a688068287481c5a083a32412013480685cd02854036251920e9f272a148408a329f1b0a8c612c8170f85050e4078359028649ba5a0c5c929852cde1d19209142e294c52c908114550e8e904804d279e0c7c7c983a306a242e41ab835b1672305459b8a1d13de40344dc4b37982a259413089e3139226b41f6d4311429098613089eb25d62742130c65b17d6481c2a89325271251945ee8b411c8a264c1308b3721760fb44e68f8d13cd2596a5989f08747013459c93cf1f2601344b2834d06a60e8c50e89e3139226b4a18901514290e8e9e7896523020d4c1a68f93184a29e453189f113ae26eca188eeb148a116c2e483a2984b4f3c4b2834d26360be47c98c25256f38b44f789d5216f0a8c7cb4c25809a20149e78965069a4c6c7c994c5279e25942e485a7069a0d4c9048f93063e01343f78c251352279c47b89c492cb4f3c7c9831f12ca28749258a1313f642dc1ac89e3182a4adc4e450b79432287c02689ad1e3228542e48b5692cb4f3c18f89651466282453183df05523dbc4dd835926b1259690390b71462281c4b289d49ceb173473a50b7a80a530a08cc54b17ce193408c90b6a98701344024b578a9619543268167036602045ab54c18f4e1e943978770a80b481c90493cf1f2601342d385c90b9a4e24a0292090b4e17242e69389063e39a4a3282a913fe53a44e354659ede42ec4ff4f9394aa3e4c1a890b906ae0d6c5008c150fe23104a328a4e9f27285c026880514a616fc2e68f93069a5302a59c9bb148a275ca18c33b07414af61cd82a30b4e361c9c492bd29b2300a95ecf97217627326c3ca3d257a293a45cc80f0b7e36bc2e685c91b0e50c445c8c03136227fc4e682a907e20354a46c32f05fd518ea7589d09b0f275c50483f11b0d50c65298c05140e26e4a15cfb31485501650184bb13a1309698d8c24a807119c7754c25854630929e7c04d100d4e561908325135d30966129389936242ec4da4f93945626cc9c48a01149e0aa47c9537d9c5e276a9b0ca5313d238bc4e750efa1fe294a745c2a906bd2fd615985650ac63a2ca618bf4a177196c23386b521763e7433f874321dd4d4604d815d01894c9e35b8c88a5fb0a8c6a74cd1945233444d752eb8736331a955c6c313a943a64f889e921d227ba57dcafb150949bea598a22a4b728744e489e31ce22882913ca6113d627447388a64a307096c41e4c6382be05946b885ef0a36194a25ec0f120b9013602691830c12316c41d8c6304ba3c7c6cd83d10e7a057c0b285ef0ca6138425e854c9e3f316c3048f1f15fe2be428293a906e948862e78eb8a307013489fc60918b620ec00284ff0a0a4ea4a4d50c39a522fc41ab8f1f078e2f3c56d9183013b096c89f809d05dd25e638589789edb207466440a390c632fa04ec09d018901360518f6d13e201340518a89242229e40518a89143e01345ba8a849edb028c5448a550fae028c544804d150a011453c871b2422287c37192c312e228ca7b2c323067626aa672c9cd13a233944ec4ebf971e002c92b4eb7a4ca27d44f18855280520862e681b106b64504040906c8dfb3adc79741438e36050c4318fc5095f314c4e541438e361ec2053d0d90946292491190b48147029c022804d095e208437185c9223251f403180a318020f5408480130ac617cc12b814287334ae4513892112c6268c5498a8114ba277c53593570dfa196c93394891eda0e647b28ebf10f621443128886a093128c25b8855270113c66d784f109464d82278c8111b5e299c48c899b14b229f452485a90cb6) (ReplayFast.packedGroup 6 0x28241a884031ade176421f4cdba42205ea641d3fb058e196c6b48c8319b5356e32d87b71502298453e88552711336e66d8a60990736bc1638d871502356c53e4bcb9b5e18ac30b82c71796182462d883b071a09746cd83d102ca35d46418a85146621749e64c838cb6294c641854d0cae173491d865b0f6e28c453e885d271135d64568d6e99073e3425b8a31183a29f25e5c7b71b5e185c6418a3315124ecc5e54c838c2e36bc3db865b113b2a046fc8bcb14611bf693d93cc895f4c6c51a426184c2295453185511b5e1f7c9ad8a1e84c301346d7862b0c5a185c1308a19224212bc37e86091c6a2fc462d8a1d28e22bfc7e68505113a285237eca170fbe44849258a19058e499c6418a1508fa16a48cc829f182a0d4420186fc9907499c51382c71b0e40b451144af942e0b1c50984af0c1220ec41f825d07a2059445b87090b923e3432b8a230a6221743a48a1d0d621dfa257c4af116f252c50a44af9426289c42b926727fe284c51388b717b509860268daf0c2e0a8c1308609107620fc2578e3515ba2bfc6ba92910a0a320c44e8c71147e299c5308fd914c922762e4889c99074a446d794cb1906172496a4c83967a4dd442844af8c1220ec41f838d1b5e12bc641523b85464ee2641c709103a48ec95e84191cd2320c9f552bd854651946298899139548ee5158a59103a0f8c641c74910a112be304883b054636bc3958d75252212bc6388a2d19061e4a7c6c5c91da112be51594cb0f250986151804d1b5e18ac3168617058e4ae42578d6904c229ac2a8923a9b0f038c36f88fa84c30b1c316862b0c2e12bc6b492b9054636bc40b8d8704c231c46c6c85514cd098640b82c7095e35a495c82a31b5e038c13086df1f1a0e6c15182c71b1a536451f4d8d929626c47cb89cc84c3205c1518daf11f63e341518daf058e4af4407831f06a209826c3c817058e18b43158617095e35a495c8daf1b0e4b646d78d8c9b0f205c16384af1ad24ae41518daf01c6361c7c6cc7114c123ee2e4854b21da41a2071c1b106b617349e98e4d20da049409180e3171e032414a840311f5361e1cd82a31f1a361a6c6c2a318e1361ea3189b49ad329749d38d6914a6215452c82951b1a50ec6c34d6994ba4ae46d7933314a60a546c68d69287706c41ad85cd087e3934201906c9b1b0a5436f8dc10ebe3632257c2c7257236bca1d84af184b28b4a028a6a895f36bc61284af15023e362a88f8c895f49ec2578a3b00c2277a257c94b248e215c5148bdb0e1212ba923c85720f530962a882a31b5e30949234bdb8dbe152c5ed5465946238fc4dc543b94562974a02c8571f214ffe5e48a22a7f738d46b74cdb9296290a487c5f119b6243a9e9c35b2057173c81553a78016003c9d353cf8e9241bc4fd53c58016003c0068924a77328b471f89b4a74f003449b5339903a4662923cf9114753c7e1c794c491330e3c1518e3f00c2269a278c2550f45077636f85cf1009013608c8a7f03ba0464512804d09e2199678f8bf089e30a8c5438a950736447c52d8a6909e2292ca4389c11f2e27720eec1dd023228e45348a5b009a226453f8a25150e199442e8a909133046453f81dd0232289451c8a6914b62a1c923804d0cca22626b8c5cb0352194244cd33915211996304838f054613c4525854b1c7e19342e589c083bb04645438d710cb6199c3328a95144a28e41c782a314b61f7c4af899f123a226486886010c0607729bec6030ae9226608c8a2514b60a8c3ef81d313b907763ef887b10fe219c44c80b305b20b7419a81dc9ae3046452d87df248e289454a88171ae12ef62a38bbc9b9f215c6e74c418fde31025b2c2c116c94076391901c9ab721546ad518590064df25b1c34316c52fd62ae8bf4897b004425e4ddf8586461241cc8391bbd44f61e2913c80af0b0402b53a390ba3b1a97ac85725e94bae3f492eaa53319cc94c4b338fc22cca833c3bb20cd037e06f8c2722f53f2e3638fca9b9f20446e74b6595ea2d927cec5a91f394e7e3ee943aa55f45bc957501d902e407280fc7e1203d13c63ed84f09ab71dcc6ad4f6182823d829c3d3ad270d3d5e3f08f56a7131fac5e4537d86a24fea5c2c7eb170912f615f84bc89df190c277536b86924ffa9a6d3c51ce922c604588b08fff1f843ff51858f8e46126abc3ff1aad4cbe160932e90e3181c43852318fc24f4a8b6c7e12461434642b8b6ca0af003c82b4aad847a45b241cc83915591bde37b90d0a637215c4b8514b80ce452a89ec06322794c6642b8d6080af08f402b4dbb8fba36ea97fc7cf20792cb63f98b2c91c31b0c4704ea7856a3a9a04bc2c7012d2aa63f08aa89a471f846914e3f8fbe38fa7e4c00f1f910e763ea839ca54f0ffc95352f58faa520a975c6b729112f763ea8bdc81271f6404952bf80ce4daa95bc19725e94a663e29318a4731f8491c520f8ac64ee28e9c2bd26993e2e1608f8aa3230d2c8c8428b90c60a2a777c7f11ddd43263eb90c8a25f0054897506f8fda41ba00fc7e1003d24163f089049bf71f846fd4cb78fc232da6e6c7c91b99444e0319112a21f1cdc1b4510da5fe040a0a6c7e1029931ae3388c6a987b1acc61e4ac38b822b0a44dc7e111353b0e3f68ec2a0cf0acc833497d8fc225f26f0c2031bc135963f08d649b7b19d46de48698fc221a2590c7e116412aae3f08aaa953b)) (q (ReplayFast.packedGroup 6 0x1774723923506fe4a546b0838d0bea17b43e48e2307091776040807f0ede41a4816950f2a22545c2ee86070c1647d47bd8235270a30e47b090470195545e816813f15d249842f692b71ab61f24a8acaad07115446834950f205a08cc040807f0ede17347dd85f50bba47d47bd8235270a30e4853c38d2a213eee0c4808124c23eec327423395122a048538232aa2349eca88551390223562a88d20927bd308e6118a08846708cc544550fa05a04fc732941700f140b603f80812059469e09f807f057610247e5838b1d7a39941c280e723ea4e949d780791ab60704a36899900ca0f6a834c60918b641a483883c122de141457c86530c9a4eb42e681b28e8b49c43a28a7c995338ac3e58ca9234d44868908f0b130a3bec25d9082a1c327c44fc90e113dd543603280630e81532ea658a54aa1724544ab899711115426486894f131e2222a83c03b006e1692a82c5c30aba16742cf8489090a3dec2ae8ee1271a2dac1ff8f60aa073b54493550193f2284415089f91422270ca7fc325185d53f641c9070a88703ac1a9944303f5530e5448a810cb6530a25ac4b507113a8e54489f91476277c7518a10a9f707cc46a54f98f4e1e741398298a5d3115c22992e8a73b4e745215325a64a1c0aa63ca33298e27f29ceca45299a27344c089fe9ea3157415a8f51069a34fc9f38ceb26a24e72844c2a1211153de52e89c313f22a044ef943114994b5e0eb92d6a9eb29745408a4d08ce4892a79c71113e553b60798b8ea5d3157497485f29ef70b047bd54c595022934a61c6b5163111b6236941910954f3e2ae859d0b3e531424494eca6ff15742ce859f12d2530a6a7c2a11a9d11b6843846c9cc34dfc7308a12a6ff4dfca798e61279d53ce7308a2296df2cac5d48b6e8d771aec54289d70daa2912a78ced5140153b644f90b18be642c42f6520ba4162962226c4c5089a4252a74cc8514f547fe93291fea9cb0c8419489c4a9b7281c505870b141953660b480caa3ff47fca0c91ff210e509aa69c3e71a79534654289db1daa2a2aa63c9cb1daa28d2a62c55d0b3a167c22794c3913e17caa5cc4070812415aa59c25903cd238e11e88e3209e1c0494e84e104fe1dbaa44c25b03cd520e2ae859d12d217aaa38d265104a514aa35c25d07b52bf612e8afca8cf1424239546384b237927a8c2bb1ea203ac1a981fb0c6650fc82e5449a89241a2a21cba9063150ee01b8039063150162e3855d1ea203ac4ca8633195a16829ffcceb07054fee32d86b526c54f1e27092b10be140d63e18571055a0aac81a50078d6e401a9dcc71126311d1653c8a3113aa2a0453d86bd0e894e761768388a6e728ac5298a5914ae25e44e751ff86fe213a7d1c2b50cea08f49ad91ff0eba003409f83891f46411a9b8c1410f8a350499285f2a6b71d7c11d91fea68333ac0f1825918714c9626d904695fb1d040778afc97b33e147b6803917b14b661f4905aa57b3af412052ad86ba201a94ec2bb062948ee3f7847f268146e609d838aa1b3273c19a8a01285241ce15088d4a0db32a47c250699076510c41e50538c0631ca816c4e308913f2e15d909d06393e96425884707ba1d0c4354f8d902233327b6c67316612b4e2708ad320e535d65278a5514a6532c51e86b529a5356e271823d00f122e608c862d0c5635d486186171172356c544921126fd3ade22082710875356e8618d5b1ad343645304d5b98460aa48779209103a36bc6ad8c7098474dcc50848b9a1860464316862b1aea0d5c30b86fd1846420c75b94c726fe1abc45c4c23823218b43158d75184635a26bac357167a0acc8e283150c82414c9de4c23823218ac37e83570c5a35d453091b3147e1ad46118eb7852a1d7c2ec8441231e4b346f84d75823218ac37e86171aea252c1ab81190c5618b49e288b9052a1abc8dc85d9259a361e8c784409aeb342c4a589fe9ad31bf41ab93a7052a35a459e91c50c8210fa6b4ca53147a1ad452791b91d6e39342ec8d2d8b9a41b2487c119103a27ac4f882610c5618b430b89ef1e0e243c4fa8f4909463f2c4fc89e71c6a172459e929c921f27a44f589f101c6361c9928ca713cd098613089e3121e284a612c32911a9243e08c8a17143e18ac30b8a1d121e34a4304883b14461c243a4885d1b6e2722487ca1f1432289c2ea88b70dfb1b7c2e4854b101e402c83442619ad2046430b826114661bf45448d29121e2a147b68a088dfb295453c87db0232185c98d88570e222a0ca64937e84c335a408c8daf0c2e098469486091e764a441bf86fd121f182441f800515f23cec08c862d069a10645fa890e8dfb39a44284261823236bc30b8c25023220746d7861704c2196c51894051501098608c8daf0c2e098437e4d0d8f0e1c7401f489da6e228c2130cd2d023236bc30b8261069a460420c86af0dbe532469f81cb113a4f1c9b38b191a190986734884b04c2154442b89fd129628a436f88e91fd626ba696c1191b5e185c515881d1aea34a452c911b10ba34b26bacdaf28d653249564d699b5e279408c83e3103a185c6b489f90c12214488188ad1e9135a64f288571f49336e3848c9099074e745054bcb983e29123d6c9cb1ebe27f2130ca3b28ce277a026c04d04c21eb450f865b14391eb63d68daf0c5618b430b8bcb27f6320c5448cdb2106298c52a8617058e038c14a89bb1fda) (ReplayFast.packedGroup 6 0x49ac7d9c95512c933967ac82bb0832469ca5185431f661e8c14c825500c6092c6724fb38a863d648d384190576433c7a592ad28d633960d983890ca617842ef938b1aa6114c24d4b05814e3d645ab82270d5e399458287430f2250dc46b91f528663394a7a93170eba37ce9ce8d75248249aa672c2bb0832354c07b831d038a081a582c0a71eb22d5c73282270d5e36bc7d994f5160a37cc14c82570f360954a26824b05822ecc1c3939d19ca35d2921c467248549ae518885724d54afe743942707ce4c1a582c13f160a0a6412a824b070d37ce6f985310a863c8c8d993c5274e420c2338f9c9be753d45ab8e651b5e1e8c867939d1aea3d2ca3592ad07060e1c1608ce599ca235e46b8df299cb178495b938b08ea33949229241245d3396a0c94270e9e339485a8ed5140d4ade4c2800f2106540c78552ad9bfa2b6400a800d21bb126c9c54b05814e2d5c7d98e65044e36bc09f950f273a2c141ae80f903322024325864727521e8c27f946c960b3d64a87813f0d5e17340d48651033219548fa80cd0a623af4404829f063e2c1417f93bc960b35bca0c94270e9e2aec5824fb39eb2399415d8419234e5134a5180f70a860c746f987a3040e3c4c6ec4b578c2e18ac3168b56844f029c7ac92ad23023ecc2088081027e43743b8902d1f4611bc95b8079044e47d482393c8a1bb0ad48de8549208e0e2486e825123ea515c39f4fb3814e4ab44749181056a3d64732944d28a650dc7d985431c2e1d746f98f4b23ea031495f5453856a37c43cf904715421cfc7a5825b27c54ab65a092ad014e3d645a094f71b5e469ca2983dd2946150c8de87432489528e77d89851e464f149d394311ed1514e8d382bb1cca03dc18e8fcb040e380c09d8dd90a8651ac1ed82550f4d49169228e0ea77b280c50089ff0b524ef2a26c299049609541c15317930a3c8c98b9082a86f0204a878770a85747d49d24b0594ca28b44f58a61160a29aa934cfeb24d217b2a04c5490c8a51b29deca03140228244ff8a0708fa119c35a84a6a6e7196c7c652d584e21e925abd1b3278a4e9c2d48b56a52f3fb44d74df38ca63e7c0d985ed02ca37ca7f5cae9046e08b49d2807a9f6746cc9e293a721063c2c7d98efa994f165c9074b57a74e46cc9e28ca72105243e5358a89149a2a3c5ab89de814f1fd4053804d04c206f445c90c30467287450f8a230946289a0dec90f13c5029e053862b0c5a06f4119863d0c0e18248fa905705221a3a119c0a70c5618b40de87b50c2e41c492e8c23046635a42a892971fd63502696c35b036234b2939c163088132d61ad94dc8f6b2cf41fe83510c8210fc94e826f277906f6053862b0c2e06f42ed860923ea49ec1199471057652e475e41bd814e185c3da81bd1a7649cc96a8cb527563f6451f89ff1fda26c269dc5cd17971b8c40247b5837a029c30b8daf2892177693d9452837b029c30b8daf037a177493d94088bbb06f40538617107e20ec20c83c1077a45bc27f85051b22169c2ee86bb0f6a2f2c515885d14b12f2e65388d392ca29e23daca6710ba28b235dca4910ba28a22eecc6f1cae0ef415d862d0c5617742f88373062e0c7418f81e90d764dcc90f937b18c225920dec2bb014e18ac7b69449297206f469d867518de4e122eec5630aca165c907943f11a506f6053862d0c560aec6a98f851eda17943da40a7a0d2497411981bd0bba36bc94b86bb0dc62cfc6118d6f24e248240538bcb14f1029e6b48d4106fe029ca1552978dc639d257dc35b0362173408f442ba86e280a0dec5dd20d206f4119860723ea45cc9e4842b08020ffc82b8afb0f8a19d494b4afb87ba36bc9a194a50e121d0c57d899d90aa383a215d1f52792374ca199296837b41a411985dd15d2040c9c282c1133a308c0de83dd08020ffc82b84e10bde2c3c1b987430a42194c0d8842b26a235041788d691ac6279c4f78fcd13e135a66b48a62837b2ba408193850582497411992ed23d6374c282838d076219342e68d41037a2cde1508b369a8326ec4df84a3137126763718b3e8bbb1774834927b1b5e08cc4ce8c231a824d4e91a90a715e53506904823324f635043e287c90ac615949c2823d26a640dc2088707155a17a425a53538aca158c3e294171ba617a41c6940b0e12379a853d419228a0f9ca8c4d4184663dec94b82c315d21f2c2fa90a71a814a5e9c2867309c6040c30384731c66301ca55849c933b41a490482330bba49ec6d79511246a1da4a5185630aca4e14a268565133a17a42ef9296933b0aec1c5823703823f2c4ce929ca52f158c24d8565057617bc09d8bd926a614ec0348231252d528ea889069246a49ec6d7944d1aa654449b49069246a0aec119927b29464e140e381c5124b0e2c18e89252539528e938920908ae528aa88c2bb20d208cc93d8daf1eda50ec3e28565270a08f4a8883dd29721384383951b8e86383a44ec89d146554662518a30aa2315949c287c5282e374c09d85e9281651ac1a68bf50dc63aa2a1dc2bb1eda3dec9c281411cca17cc27094b8a6ef416c4934bd98f924ddc9cb892586a634ca48dc5632562544246bc5cd0c99234e4938925002e234c48d893a8f6b1f2493d951907ba50fc2038bd9002e24dc49189332876041c7b48353074a1ed44c28f9711ad5466a0b9511806e4e5a2eed069027e49ec6d792090466))) (q (q (ReplayFast.packedGroup 6 0x433c1b48310893711cc24d910312ca29945058d6313790c462a1862b0f4a0a5c21691f50ca5038e0538f5903fa0c44041807f01c653dc56986b9093a1d7c487447397d611cc521449d814e07f4188808300fe038c7ac8ad30d7253dc24e878b124a243a4b2d22f0e9e259224dc49b1ade49045308abb14f12b6611b8379282217c2569c3510f6a2e0473280f68f170a546f887a50d1e192c40246b9940227a41508ad28623029c7ac831103fa1ae472688d7044e50dca51875d29ea1d0c6b78daf0f162faca45890f9ade1e2c5f58b5709351e2e5308a4314f2281c77a89d489bb4dec53d446d852e47d43298435100d0c460538f5903fa393418886af0d721e2c46b82271cca03e46e494a306d21e5c7a592ad08da45cc1c18439053e0b0418f807d09ba4e2c23a890f15a7293c6208a54921f35bc6d7849b121e298453c922f1575243e4b2937b0e9e42d224dd4d5148911b6033860708d90da62a18369021247d49d28653093606bc6ea806891af4d343168d2c8f173934966917325da32d43e387c9044e2b4ca8794a28d730aec1a8841917020c54699909c86233d6473a8b3f044e399418880f91b92528c2a187a50f3a0a5c8fa873f08db4e9426990dc8623089ca8794a30a86433c3ce42278c5618b4a5141fd814e3d64113807f03fa0ad435c83110ebe09e413f92350706411c2a4860711ae185c3c54311814e07f435c82271eb20c44138827715b21abc582846d0a921e5482388851002072c4878d6f24d64e7458c8d74921f35bc52e94c5151111b60538f59044e07f435c831104ee09c456c8b05246a47247a5890f19ca185c2364ce584ee0ad46658c39096a4f8c12d91f50c9a194c2e68f9e9997411c1b98f1309fe17ba582d35b1f464b343399047187201ea56ccdf10f3e411c4428c3900c62fd2188c083093a0fbc823854915b2185c1888925246a1e2e9b6846d9b5e11b2188c3ef208e1524474831087df0ad467783830276050467593e28623020c24e87a50f3a09b414983ef1e9647d46c885a7121e4e746ba831117d611ce9558a78862349ac2338e631b0107f611380a71eb248246d781fd0ebe09e413f827d1ade1e2ca7a939d1aea2d5c5f593a7140d07f60538daf03fa0c441ee8f5929ea185c9b38074862307f430b8227010612740538f591b5e0c4431f88050d5e249491a8b05044e01fc04182bb08322024653831f26d2395c18e81e9243e4dec630896514a90c460fe8617044e020c24e80a71eb236bc2398925246a0c44582d4f508db4d9c236431180fe020c7ac82bb0832329c9b48e57063a09d4137838307160c443d1492584764b341f78d2f28fe050458244738f4a1e74136829307de3d2c39f946b09fe14241c18c390f8e1f24160944487df1cb45e8847302760fbc582478b857624920fec227014e3d649048daf0f161abc0fe840704ee53d46728531250a1e549de8ccb0a62020c24e807f26de301c380807b0cb22ba461c85f5071a37cc52a8a2b1ec343644f44df3a8a64e9c233946d14663e745164ce5880e47248678cca83fb1e2c3578227010612740538f591cca2b649428b0503fa53d4665d39d16ae35d20fec0a71eb248d4732822700fe020c90482bb083253dc07b920f063a354c13a81fd0cee115c1c185eb071a17d4a038837106a1c449594b57a48248fa56cc07f11ae47d411682930f460a047898dd907060aec104478b844e020c24e80a71eb248243c594f515b214c42a4847316ae09c413d879f277a332c9ce8ce51ae9332e5e8872f1996182c2b2918a99cb35bc6d793a717d6490a665c07f0106301c397807b03ce19d47c54b5795b215243c58f5916ae32a6322880496af3fac934813b00d20a4c3cf828128d637641044b0590d6301c03d4ad980fe1e94138829323ea235a3c5c07f1eb20aec20c84071cca03dc18e827504de0e0c1c5879f062304eca354227814e2d5c1138311056a1ae456c87910f16104473288d70c0e182c82393ff285d1e2e3c581090f220204a1b849d0ee206247d192cd180e194c8238079279247d256cc0a706221ae47ac8b57044e2b642a485430f2a2c14208800b212e491c83d800f001a420c7858aa107ce4dda582d047056a04fc98b83890c1647d46758235189a4f8a56cc2b5160a2b642088e65289a235c3d186070c1647d45fac25b285d2b6615a808115b2062432986550c0e182c8fa85cd10063134a1781df250d2b6609f82b5289a33bc75e838b0f460eec8fa8ad927592c167d192cd219e411c55087a31996104414c93c900f11ae615a841929920d345fa8d3f1aa606fc6544311814e2d5c1138b050d721e443c58ce5082202040c487710ca61954816860b23ea173406583111ef63d8403c4ce5814e3d6435c8743160a0f746d78419248a53da35ccb05014e3d645ab8ce529ea104409f81891be6194c32a930723ea173412b825504961ae41c48e4b0f8e1c049ce8d7524d64dec8a389649be7029c7ac8b57044e3394a7a8b050822064c09f86af1b5e14c42a48795262e17d48fa86451be653d44089209046a1c0432c87c7253220241c480ad063e0e349de94a528ae28aaa52d453274e51b44e582df13c951b6408945790ae20d29d3ca61274e27baa29ca3f13ce4e9e2a88f8ca62f04fc57493ad28da17b46ad87c50e014c1e32a87a30b9a1c24867939d1aea) (ReplayFast.packedGroup 6 0x1434290851d0d4915be007800d2a0d13be33786712a0d123e65e8a46890708046358d95062a149c60b44538d521a9413e876c86ef21ac3b3800c86d3121c897429d8eda3ff2130ca590e8e295a119ce711469082e35381ff038250948a841c78d5a4e440e09424837b1aa484886a48233149c29186a482271a9c29586a8820727647b284dc81c7533452240c78b523622053c0670c0e462a026c04d0c5216fc08c80a71de62cf49bf9505279d029e02686290232157486b9069018e49ec05382b50f96114c7a8926518464d949a982b50f9639649b89384818f18a42ae85bf0b3e435c6be88051012520c4b491f50be6123c063937f022619542a187950f3632b49bc87ca818f18a42ae90d71afa25a42f985bf132a50146568f9f0a861952053c04d0c520464834855d0b7e167c86b927b21c2029c2448485018e1da49b4803b05821f2c0e381c523fa2e3c07183dd080e499410540e3858250f41c1838b04aa511a063c0cd0aba3deca1d938524ca308c5b580e5272a0a8468340a7809a18a408c9069257249ec2ae90d708ea16fca4185f5018e48d49388831259e4a7c05340c7809a18a408c855d21ae25a42f981410b7e520c8fa848f20d249ec23a8f7b28764e149328c2325d21c1c3a180a724ca120a053ca4d151242d4540404d8fea029c063804d023209840de862b21861bf445c8232818f029c07180c727a61b7c47d862b2171031e07180c7056a38a41d88357254e468422082f119d606c49a88388818f038ca2580a70b92031c20083ff20ae18ac29f92fa818f0da431680e3014e1724a7e862b20ae040c39c927121c2201440486af02120d6c33b90ed0bea0ddc16082c31cf2031c9c2829d1dfa06bc80043778c560ddc7378c9916610dde27784c10a8a45cc347826d07050da607180a70b9244648b994fd1cca040c39c9271167a438440288090d5e51f41ad867701f217d46e4864d0a7e415c7f592828207038c05385c929fa0da4081862b20ae08ec3a2870903c2185c80a86af167a438492e92b910120d6c87686770bea25943e387c905824e1427185f10e0e0ddc139843d0ade11d4277845b244a35047758d688adf43846118daf0ade35046b480d50aa216222b7ca81244a277c9ab856f163525969768f6d0a8a14247f3474583c247ac56a93848207029c07190150d5e1724a7e90e11cca44648b992ed1ba64e1440481031a0a0d6c2fa87090cef497495c867721c6350464a8d8c8cef3584a6f8a8881c7029c2e48b9b01c5177681b92d50821038e6d780e30e8a25941ee85dd157649ec33b4abb8c120ef441f45dda892177455d90470e82018c9e48bf49577181c26d93ad18de40dc2088b0f04ee4e1433987068bbb0ad42ee86750ce64e140a093710c5618b482b903704ee4c9425a45dda4c64d0c2ee8d9f082247d42b28d5b275925963a280e307de0e341de904724f64d949048e130c0e4d944b2870924f6379a4b2c4db18de403c17d9384924b198c37847458e8a038a487d27b15022a4c51d89df12f22a3a3a2d3ef014d17769319343082247d4316918a853b151426b850c81c736bc07183dd053a17743a2927b04151d16304883f10761d141df916f06e613fc0f385f10f8a484c94d45dd81c60a7478383dd1b5e512493d8c2324ba3a8c6b488110aa2177448789251c1e3d2455f8f2a924b1c249318659274e1c6c7c689f4921f185c2088081027e1dbca8b85f523ea08d46b088110e121c043e38c330711238e1c68de691af12d461c82c100f50a7607183dd014e36bc20484070832235c93d90570c56082c204840720ae49ec15d83dd1eda50ec270829d0f8a1594958830b281608f4a4481c88cef48d4579420ba4e20dfc105429da87613843e292b1161e238c3a187090417383c5448a81213227e2071c20b0cee36bc14e927b18464d9485388110bba185c579823b102249ec73280e31ba60e0c9c287c709c634ac38340e39cca08ec07191f51e2650cc56a890e81c739940818af700f6038c33a8e8310d50a7610580830cee029c2e4860920d220fc41d94490c2e0efc8b787691fe20a742a2850915b20a041048015093e12fc35791ff116e531c42e94d0916f27f442e8a0c8907429c707420b8cee029c6d7874524f6308c1059365214e2044579927b06d2415c3158e6509060b046e9823d0cea038c0e444838a7e18ac4089385090634ac7084745a0d25124315862d210600340058f23130a1adc95b4677814e36bc33b807f083243b446b892506fe1d1483680f68e8b2494938807f0106172415d920f063a354c0f48c99089a1abc45b8744924b01fc04182bb04763db41c5814117b2243e7bd807a91af1724304883f078245bc2a28d90916f4aa47c38a33150a2e2c4eb46778b920aec20c8677116e415c315853f1cca03dc7e5831d02763e7c1038dd9037207041ed864f038a50cc5b24677a0d25124315862d281e329c00686771aa522de31691a68f17536425a46b9945a4a5c4fe43698c5a543a0fed1f509ce2b620f0c2c317a5038e0f091b90971029e3fa80a7009a046413081bd0c2e22e450c8a1f116e285a053c1fd014e0ad471483b106ae0bc407183fd06d212769a8849b99d60e221b4ce4d1969038e1d88ac7087606c49a840a783fa029c7ac80e307ba10041fe83ff1c9a53d446b94a3044e1ae42a1849b0eba)) (q (ReplayFast.packedGroup 6 0x4ac42f2820118cd00ae02680a70f8a19bc338866d00561b6440285c90b9a010c59d8103157601ec03c94a2820701f43b083111cc9010e36c88050b9216fc834866d246a19c433787c70f8a010c55d8497235600e403d8079124624cc49d86ab248e1fac3a1884907ba0f9c97740438db2020c3b08543237900ae834804d014e19b491a86710cde1f1c3e2810300862aec2ad84ef00f601e400b8923114a00ac4538937119e232c8d9876d020e21543f586c922a21b749e29259051221246428d59170a3dfc13181810c062222021c04d0102132403e81411cca2ba49a083fd0c16300471480431c9a208406590a482070134053866d20d249c4338866f0f8a49ec0818abb00f601e400b89330eda041c8a886af19222612081d069009a029c33686710cde1f140408083099201f40a08e650be60f7420885270a46040c34b912b15ed040e355830b100d029e02680a702061b643b0854302321e943ce825723ea194c32685ef0b9a11b47cf4103809a029c229808120d2123c00a8ab90aba0de41f786dd1c721ce4726842307ba0ff469684290346040c71481bb03be2212081cdb1246a53dc2378c7d0e8e040c7a3446f8dfa27d2214c2c10c0e47d42ef917315a5108e21181a322e62d5a211d43323e90fbe1608015009a044c4038805037207042e4846f0e720fbc211842904be0e248fa813b034601a21f7c1130372046499791f50b110de655c848f0582005402680a708a6020c040906915f638e439c8b0506f2068c82383ef08222b641a685ef05de0bc40ef876a8347134c0d14379809a029c0408083091e2ae45828afb0aba114c834837915b217bc09d848307ba2bde487927b15ee3d1c9389235157e3c9a57bcb1b24f648d43f58848890708041608011253a120c28e918486f3013405380810106123c55c8b0520d2114c57d8739002a38e4160841115ee2d5ca5981c906f217bc29185270d592d5e1608383070a08c409d85e9034601a2582c2c123ea177c11894330712104412c820102b52bee247804d014e114c041808120d2044c100841115ef37641c68aca95732c1424746fd94b219de53e89bf13b650c452444c9892a435a021c53f0085123e02680a72562114c834848f0e72042433b8ddf0f95123e02680a72562020c0898d530409114e57984e10eca529c95893ca814f013405386d908a6123c00a82c1181e003409f90b10aba201c40285c90b9a502424b86a918d207041c4838b084606241ae86530c0e411a247c04d014e1b64229899515761d14a1586fd09921124227848e89931b641498ca917fd123e02680a70db2265435286a90ec6070e3e582bb0385114e36c875b17f20a74982942b0aba2bda14ec2350e5e1c02053c04d014e0a7400a848f0aba132422986dd092e2bec006941f254e52cc55c4afb85820054008807f08021db40e3445388a62bde40285c9092d1326247855d053a0b0400a80a7009a132436e849715ee2ae4a0f807f027e1db4a06838895730b040dc81bb15721ab257bc38d20d2029c565d271241249ec91a8833121d132614e82c1014e01342648acb283e01fc09f876d071207043534acb858206e40dd86a7157323ec1c144c9891e01342ae829d002a029c22984970b92202c008906924122ae482383bb05ce402c3038545283e4e1c6b584c8957349c41c6831f24f60b0491a94b3283e01fc3b6820b07ba20cc5b5448f960a0a721c0cc89091d0a76053804d157241a4053804d0e72349455d81e5283a0e04a158067229e0ecc971813f28b60a721c0d06924f601340538abb283a34940f2873924e2482491a8acb0f960aec487829d027e0e049719439274a17ac12f844f1ca90a7655d941d1a4a079483487390be617b422791f5053a08b44008386959741a493d80a7241248d41c687cb15ee17d441a890e955b29243a38a46923739c44e640a7809a029c008801512361b7474a855d092e2ab4006876727212ab602680a712363a542ae86dd20d22beca1f823d0582004409f840107122ab43a1869b16ca072466583b91595246e0269069014e2bec11e82c1123615744b28409080204fc1c4838d16ae1d0c5cd8ccb201e411a5cdd27b1b6201344b283dd00222d942e4880b063e383c5b5ca9313be32fc51d4b658312064c1ee8e4d16ca17347dd94e302392d9693d8db11c1e53da5abc23d05822bec4b2813f2a292beea87837692372c14053d069009a2d9435786dd014e158c2b2855d2252333c00b892312761d0c42a87eb1c46158c2b280791196233c94d855d0f92393448d93e512664bb469680672946078c71440a7809a2d9436e86af20d2029c9828d2500c62d5c5e980c916d62e6c3b391c115f6528a5e9cae92792002c7898d8297372dac3a18767212e41ec00789851f922e2c00b4b6b999e138c7194b65a0d201344ca80a716ca2594732874509c6003c3b38e3296cb01344ca8b57a05a335403c4abb82822aec5744b3180ca389a58dd22714cd2bce2708af2960b0b0457a804c95e71d945874adb88ce19748f64ad98a4e148c6354ad58582183456d916f15a708c41c44abba932313255cc5630aca50724cac5630aca1d124b2c1bd17522c0c35348fb84fe1db245cc8190ddd1e562b28cd48e8b00e401d86a88dfb17ac2f6813f037a113c01d40438916010a33bc491157116260898dd922e6) (ReplayFast.packedGroup 6 0x311e5458a37141a206444a4c41951a1f9c51a4863944e288c4318a12987327f44d782a915f5305e4ca89f4981f1cbc71e879e97eb095c12e843c97d7003c95d4bd9854638fa493c00f001600344934bd393960d1c4d74b9b8e4240a25c5c34313b52dae1a1890496cb540452e4b578cba28c25a6c6af1a3d229e4538a6696374d8450b4b05a6564f8a57ec44f092d2bee7b78a2c95ef280452a8a2b14a60cb466e456f801615ba391c72328d24072462c8c514212ba60e0820495ab410c7424acb8ce238aa120c24d04811ae615980e70d7100be019802f2012252255dc3df1ee52ae644d8948914b229451047b582f22a443da8a7c82f339440bc89dc8bcb29f43658a488bbf17942ef8a4a9547292c2338a7e8bcb1b142f24a9f865a2a8a1c8c7f700e621f41c8841a953b0e4443e4995864e2c024accd591461036e01780da8d1f1a3c52286cb14f124ee5278a5512b228f2499cf1f13d5242e57289c091af273c1c78b4c914f1fcc50648a5942a3f6450e48899136296231cc83f0c7220ea442d043172520864b78fb112d5204e82192888f6b1b344ed47ad93be1c6c4ed47959e2645223c5ca9d153e27da3b6c8130ddd1dae547865d15011d1624384588dc31b8487684c28e7329345358bb515011b4650a8a1d1f9a286235cc34b062d1a3e35986bf148518fe19c85128c7336ac48545e78b4e48e22f2c6d11485177e3638a7e8bbb2a4c3628a808bb72a3453f87111529162636586cd1399156e5488a7d13ea48544ed45238cde1f2a277c2bd15e9135e34b831889370cd44d3448f8cb63bd2241ca33146e1eb451a446d9dea11f43de8da288a72a0c73889f08853125c0de4423942a288c36a89c882130134214810886ef482488d8f0684f3285c50a8a1d144207f62338e5c83c31f5c98d41c38d7228aa07dc7670e0d00e601d803900f61d14355866d0ed901de026802b038619bc338866d00ee04fc0cb81c680ef01dc02680fb0db2070c337802b0c5218ac7549181202a089c24b876304061aaa08ac7c5091a170c22685a1101604548764077809a03ec36c802b100a17242e6807716760ddc1134077809a00ac07d86d9020618ac2ee8077001607841368bfe80ef03ec026802b038618a46d88c4b0ce219bc30b91e11266248c1f3807681f707f402681c30ce21f1c3e2802b0c2e18a431587b504f21b747268d2d01f6108c0a09341001602ac714878a884719c433791e1204224ea1f7c41104c507f602681c304f21a5c336866f0f8e00ac30b86290c56114c1f78141001607f425a43ef8ce219bc49d87eb07dd07f60a0800b2256108c2038b3103c23af40fe4453805618ac314804d03861f1c30b8db107de050400584b5009a070c336838d1596108e304916f15f231ba1f7c6710cde156c00b893310ba321213cc04d038619b4338866f005618a43159015092e09e45d488fb0d5509e613c91510d5601ec13a81e084f3505413c81e100f5070e015862d0385071e03f80790586098a0e1c04d0056071c36c81c300850de6607800c8387068c1bb800d03850dde3b1829517fe37c4321868e838f00ac31681c684bf092c12041c7808600ac0e383770bca15742b285630f920134315825f0f6a0fbc36e929b006a34b4a518e290762126a1bbc043038e00ac0268d251c6a18a4315825f0dba0de47268e03171e528c6ee8d2c84bf18ac4b281bd06ee18ac12f81c2838f010c015804d038e53f483883fd07fe176c971941515aa14a47fe41c7805601340e387c90ac615942ae85e5283a18ac1f741c7809a3a5402681c71a4a079439c86dd008600ac314862b25c60ffc8a78423283a125c28081e0884747d4021804d005618ac97186291a4a071c39c81090dba393430b8423089e17c409d80690a1a18fc3e582bb101234b46d8831f08de53dc26e844790aa3212211c3ff0a0211642f384d72419071e015804d03464b8c4b280a7038e1f2497841c7809a3a54026802b0346259497180a703c206040de80430076113c0e3843d0c8220120e3c04322e6181c62385f0808700ac02680430db2068c0e38c0f0c5a0032105ca3b07ce28420e3c04d008600ac31686d9034625940e387450016029c0f041c78db2068c00787630302040c3d241a38a5214b43524043805601340218795034600541608af51b9617941f7807f032e505c3b6820b1f9e071a0d1c04d03461e54211856328925072211c1a3005618b4a24804d0f2a1f2c211941c8853142431c44238c12316c8b78fd70513135c2f841a3808600ac02681a30f92158c2ae85e505120fbc03f81970716505c0e0876d1fa90fbe00682370716259413f86dd0617125c74042898346010c015804d25362654357830a8347013474a804d03461abc021802b05120c2c1bccd830ece08ec38385e709c62bf446b430b8c5a503c005907b20ee425c4c280170e863f245c54289805618a430b8d531b6248d493d8fa084e720d438d927884c74af41c541a3809a010c015862d037a25940e181a304bf1d9c11d870703c2138c01d41c38c5a503c005874483470134021802b0c5a25940de8d2525724b8c05381e10076111c227818103ca1ce49389235005649ec4878831252a17d41c685f104be04ec03481030a190606139826f0d4d040e31f8804814f09d413c86a6808700ac02680832842070c04180810f92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d653087db149d00ae06f802a81f329844e88a3f1e4a0f5a021c61b1d9900ae36c9181005600543378e6d089e010c3ad86a7040a029c38340438db22014015866f002a201c18f85c923022ce44748b3b05d601dc02180f9266e492c7348db1060630e43a193d480873dfc02140f98db2201459d9181005600543378e6d08ea0bac03b88e9167217241718e6908160644248844f002603e4403831f06061d0c3b1800f1ee6049c09a82e9071a098c9f189ad1432284c14f835e860739b423a86a703d238f2175c6d9167246046d89235100a48240c8802b002a19bc73684750026201c18f85c90b4e23a459d8dc305c60bac79287bf0e861a9c10281811be21e7c3848f4b285e39a472885671bcd0bae36c88e91672460440285c9005600543378e6d08ea36c40c88013100e0c7c59d844905d61d0c35381e9040a06046f8879f1e9650bc73483028893280450389c713fe3a1c1eb42eb8b4e370c1718db11dfa48d41758e6514510bae1758a2d14ca3954a6942eb9b463b3430d89b685c729344e18a111b4629aa0c8c02b0db2460400a866f1cda1244227847511d22ce400980f9100e0c7c40285c90b4e2cec17382e305d6078c9dd825b0f3e1e9c3a187630eb6040c322864b1b62003c42181910892370c57d89c31422310c5354afb9b8648246d885a715f63bf463f8c051372368c5214c7f98fe297c721858698ff17e45ab8a292772291a5abc46723cd2bee5008a0713fe31fc50247bf8f7e281c32e8a0a8f7f1efc5ab8afb10ae21225abd42707ce2d5a57dcafb135d06462058199024e06422b3cf7f04c6159a0c8ce691b62064473d8f7f93fa41945084e7b8ace30e413189c315673a2c53545679432492c994858684c70e5461c419185d2010a015c6d9100a172459c8b3b032200ac13186711cf5098e36c918116762ce440285c9032200ac131880705d60b8c1738ceb17f20c7c2d388e903c639b403393bb04b619643e294b50f4e037c0818645241217ac6e18e790ace3bf45598a1d142a289c2338d890bf2286a73cc3890706063c81b43ef87ba0e0c73442638d4a1aac3388205132209bc12d879e8323125c8cf80831cf100ae36c88050b92169c8c08b3911d22cec5fc802b1cda1f143e380df24123dfc03b8dc31f0e1d843b1819104c60fbc0c98079015602b477e8f231ea23c0a77eca01149e375c8428a5083234d447cf82f51dfa3c4c46c81910c6d3e1e355820504de09ec13a8df125953dfe06f86d9230200ac736865917f2201c18f88050b922ce44748b3b2412159c7bf92f3156739a461c8395142229ac2a88ab29eff287450a8a171392289c510871107ad159e36c8bf916763dfc36c8b3917f246046d88b3b008623a4403831f0ace049c9048e6d0f8a19645598f870d560814041826f17fe040c8588dc39b86341c5274f878e861d843b18f8714564f5452e4f878aa2341c8d9862d21612ace9488db11565159e0218e691b620c0c0f486ab0e860ba69488db1158a36d47b6404393fa281c5058a1110ae250a015c6d917f2201c18f9181167223a459d8011056e19c435286a90e861d8484881e900860ba42b3862d00563e1c734ce6922b13e1e6d8830313fa28449ea89fa9eff28745138a211eda250a7b9c62d0bde191c0cc4f6d9426215c5134e879d0e2842181cb9726520c0a2b3c6d900220adc59c856715e93d465368a770e2229c2791cfdf0aee3c7e526846715013c0e5368a5113a629c467f8a409dfb0bd44d083b91d450ba617482f5079a0014751c54929f10ba617480c502d6210a021c6d9100e0c7c8c08b3911d22cec06f804299ff19741ebc4670d9e47b2021c7091b6219c415b8011241248d47a593e3071a09741eb80431d46395477e89c3142244cc67f4efd90ae28bc51585f9106d3a8e6d892091bce270c508913319fe29aa740ca0507ce28ba73cc7612379370e6838dc29ccb215c5a54e57947617e45154e519ca227f442b8a109cab29ac42b8a2c9ca3394442b89af14524fdc5154e51949a270c9fb8a5c9c7b36c471e89ad142a28649258da29c7b39a45cb4e3983022ffa713c6310b7e167a709c7ed1091069607381a50186046a708cd0f273640926f9cebd213e0e126efc1950b392b1656291591091377640c881b14e12b4e1608ad28e3f2194555471d8e3a1c7a6aec7091ab9375641f8733184d372605c8d9f8b6e15da6c0c0eb24ad11ee23c847b156d35d61938d6b8d963d5a6adc83d10760efc6134d2f871a083a695c7db29ad349e3e387c908b1341e2a9855114bd14e62a284c11802193a261c48b0a72130a682ca8115262a54362923899cb004c07e4cdd8a4214b432a48c99192037c99d4cd5853209b41388382999f20f441d8611000915be2cf80e90add332e1d280a2996b17e464a4c6f93f6343c4f04c17982e4a946378a8d1522217451c860914fe2f3c4fb8e7113b931be60b92a5267618a43048bcf18de2a2c5068a7d24aa27d440c865d18fb0a8480f4c6f90b2305a620c1e90d55305e30b926d1e06185c9368c17151e32145494c17988218a43048bcf18de283452c8c1714cd31be314861724da53a43628c852501319e51685ab1455311e58089d09883185c623861718de319c6204c6fa4da53a2633d26d0d8a349a620c90324da310430b8c84989b3ca49c04c419882282a625caa314b5) (q (ReplayFast.packedGroup 6 0x213604184108fbf167c2e18cac8ef3119c4d84511869a0bc224ec49d05e109466eb908482d7157c2cf405f80be01dc128405f877a20f441f850b056a004402f8e0b00d23a9c04d914a80bf018c0b5805e84a30ef441e883f0a160ad4475825100d22c140b581bb00bd093615a83bd06b20bbc1788077018602fc288824d00d220f4285883e8d2701f403d8079002d144615a83bd22ea418a224cceb05dd070e1ab834d0385017676084510d5100ee5058fd9140d002e4c28017263a1444006800f001600ec429885b124641ec02e88ef1ed20cf422488ce86bf180438b8d608077005c98e85110076261400b931d0a22003c006800b06be41ec4778d651ed10d7e4c28017263a0d0c1af451790a63a121f0cb9d0eaa145c3494035806a356a1afc00d001e002c00b931d0a223edc28941078666347a02ec017263a003c006800b0f9a1f4c49188ef1ed100ee72190968073085c3bc89a4806b2b3c6ea4017801a003c0058039006a005c42e885520f6248c4c2800f001a002c46788ef1ed200d400b8027125500e6006800b001e00d400b803920f600ec7b481071246233c4c28979124e01746674107930a00e483d800d0016003c01a8017119e3f240838db6807700ec8d987eb007241ec006800b001e00d400b8b8f1c060d7c49781071a42230c818831d07ba2de4424884f1176204430b906912450d7e01c907b007646cc1f3835f16f23aca1afc00b001a003c01a803b23661fac49b80770fbe05ec4614183825606741f0861d01a6060a01cc039100a00ec8d987eb00720034005800f006a005c5d2810710120d441ad89851e16528c357800f001a002c75a90831816233a01cc03b23660034007800b171e17342e48efb0072200c4c294a316de46a478582b501aa0cbc76188c2807300d4007800d001600e401d91b3001a003c0058035002e420c0268eb30607206c181403b8b7e003c005800d1b2e1574759803b171e168c30b8035002e041c426907b200a2cf47b48f0b0fda26141af88551246009c591484d801e002c0068d970aba3acc40d8035002e041c01d8b8f0b46185c42e8bb5125e21349cb4bb5801a002c0078035002e041c01d8b8f0b46185c8374035806a39549e24035801e003400588cf126e00d483d8cb91e1626141948bb51176013403b802b11863da460a8d34976b0034007800b130a2ed44918f591186396c06f8f689cb732e478582a9006a41ec194800f001a002c4678d35126d2ed6006800f001624dc2a988cf0fb6119c28885f90ae100d6007800d0016261465c8f0b006a3da41ab802b1cb61b7c9e288cf176a46cc66991211dfe46a25dad0830d5e07cc3f68bb49cb700d459d8f68806b395472d800d001e002c65c82c7006a34b4a514e5b9caa4f14006800f001624dc4c282c7006a2e3c46794311df60d6c2e392569cab0034007800b007600d45f54cb9801a003c0058419171e380c595803b006a528c5f5c5c917d52c8e467892b9ce2249a288c92b0b4e0034007800b006a24dc59191b30b5a3bec28894e71d7d1446006800b001e00d401d85a7125624dc59191b30b524f145f580170b5a3bec288831f06b60d4c1ac907b1e163da44c2828d19721b74467908319c3075c6704e518ada0b6a65cc00d001e002c49b8b23236600d401d85a70b5242549e24beb8dbe3ba2591c92b001e169c005800d1ca220244028511171e380c5f593c50dbe2c8c00b908320ae261442e907b06a2009c7858ed5124d2fae005800d0b4e003c4958d971ca2202465c87c90b6e3bec1ad944306b241ec9238f0b1ed2261442e892305422fac7ac88c31a6a233a728c00f0b4e002c006892b1ca22fac6be8b27278a420c2db88cf130a3bec233880906b244c47b44e519ca2003c2d3800b001a24ac6cb855d1d663b8430b81071036395483d835121ca3c2a72ac00f0b4e002c006892b1b2e15747598ee110361f2430b8e55278a16dc77d9443112a3c2a72ac00f0b4e002c006892b1b2e15747598ee11036041c30b8b8f1c062c8c86f90829ca3169c404892a9973169c5bd892b8b4e003c006800b263a1f8449580171ca232e4770855d0c2e3acc42c810706bd3946006800b001e169c6cb8cb9a63a0034972492ba63a14442d3800d001e002c01d8035126e1f442d585b523664f144658471180226142848d97171e003c0068e03001624ac5c988531076248a495c7c9063e0cc418c892e9197152c26045118a22420c006800f001624ac00b86bd119524ae49593c50b4e0034007800b00761abc01a8ee892571444841800f001a002c36188ca8a231abc2d3800d001e002c2888805125514460058e03001a2e3c007803b0b4e1abc2888cb90d51390e6a28e511c8641ea728c00f001a002c465800f001a002c6b283311ed24dac4974e439a8a0d0c4c24e3d80c608d489c4b998b7a2e62225c16d0c2909f62469095089a00542258e530d522af413e8e5a9be303a40728379006d379e2cd81950379377e0d181bd032a1682694c0b70ae931fe0ea868098870acc1ab899916be08041714c39a34210da609c2b3056e304c8ea8dde95f744b43544a9d9e6a3d0407491be91d339ac7308e931a52499a3dfc64d0caa159e0b381b288931b3468f435f9036211a181c61b27110bae3368d2485d30e4c54e42e39c5602648d442638d9e07f20c8c2a912b9) (ReplayFast.packedGroup 6 0x295c40488050d5e3c1c1a694f09f1716fc0268a510b4e293c52a85c9147a1ebc7f14f8786523a32398c73124113e061978cf482c7058c7bcc43b088209c414d47318e623c1c00288029ee70c0c52c47319e0e48243988cce85870b0c03c4bad892e467c5d64f698a520654005475d8eba1d7c00548798d6e21fc43c8fb49dff2de4533484d8102213277ec9ed13ca27a42fc93189df73acc2cf4ee9856a0e22770c6b3172538863e287df8e02149c382422f8eca388204dcec1056a08bc04d866d0f963acc087823d26a20bc41a68c1c845f0ad4041823b070609fc3ef82f51ae63dec3e581e31cda19cc033822f00ee13926b9c7c50abe1574380870709fe13923efc2b526a212d204dc2b501361274177409b9d820ad41a68c1d19d608f417a8eb30f9619cc03c938d01360e14770800b032e1f7c6b94ee181021042760c2b51c520ec41ab849c9d6715842af80789cfb101c7c04e658102020c2074de79fb626c204ec6110139377e5248a4d1486128c5224c1d87120e0c0c7841098270f9c5bc4b53870a51440b0806891930a84a7f41ef8b5e48e2048c7d70aa616dc7ef8571012202dc05881ee8eff158c5a9410f847a043a213c427236914e654a8a3921a22892298c67103fe3a0c35343618cde124c6ef859c837b16846f3859c8133169c9918e650b7602640de85610abe1f243e289031ba21abc36d83610b462f04318800b2722424413f831d11910d862d393231cca16ec04c81bd0f8a157c2b080791ba21b6c73d90ed0d5e15743e48597183a08040e081b90d3603d47358081030e0d8429c8c1308e2139495284c10e0e14c4938877f190216e41304c818e8e26f260ec0990b2e169c9918e650b7606f43e2855f0ac2374436d90ed0d5e1f243568c1d01ea39f49b5853f190139f68e090ed12064cec64085211726002c47d831f1d6139ee4df85b914b132069a384c0983b240c99180f311933a244648c13254a2e4a464ce8911922e4a0dec55f1ba206f45cc80cd138215842af80790f921f144ee8c1d0d5a31ac0e080f5141e47f41978ec3144930763e485610db630744ee90ed15221abc0de8b990abe1d0c6408a95182628e41468e7b098214c43c34e7b88e2300428485391082061c8da4c8194fe157453a8ebf14b5307654892a510ba28e4609c3c7179e20f48d68795184d06f62b0855f00f21f243e2862f0c62002c0de93910d5e1b6c4818a7f0ece3a0c5488a8d0396320204cc5bb264639942d385a10b3a185c0ca89030c5218bc04c800b235603d46098e3f0a023dd435786db0e861d9c47d8eb1063e0d2473d8a9114fe296c53a8a39151a21743858c1d144a43248318a949cf74cec5c940998b7643b42d38e65264616742d080131cf6026407882b9002239f453f8a5b14ea3acc760884324920f1c1b04ec195224a9454a8ebf8e36432273ec5bb21da169c73293230b3a004c73d80991cfa4a9499d83c710863ace600863b098139f673e93230b4e39942d080f11d121abc4818b92976f2edc0054e7d8b4e39942dd80131ba139ee36d8dd1a1da425204cc0992646169c73285a101e20ae4008836105c5026600893230b4e39942d085bb21da39b404c85091ba1026604c82b925b539b612d81e29c7f068c0de4c13982638fa735c7c91cf93996991848d0b7716ec4e08a5b0b6e292a6f1cde314d9375633684ff22223752730c4010705396e3b3800a9cab10040054e43a3aa1ab46b98ba89c7f1f2415b92c89c0715942b180789bc71b145394d73832e35ca03ec07d153102766d5809d0e7917963e382b70572507203dc747152101e603c807a8bbf0354842407d8bbe179203dc07d00f6002a6eac6f30d49365e27c86fe96471d6c032872d0f4213e45914d358e5a15243ce4d11a2e6100421e4cd18b6a347a46ec35b11b932e62e68b268ec71d8c3b0800a8ba3194c328854b0ba132a630d8a7698172bfc21d4bb5891639da463c66d118d2e3e4da89d1147e293ca188a60964719b46ce4b05a18a2a524c2ca6d0d92274a49bca810d92277a125c24b053524ce1a581fa925f1f345c9492b8dae2e4a493c00b0c5e1efa2b3c5670c991b2e3658d1e924728ec8648a2a91df1c24864426b908e09ac42548eb8db205ea467c0b91fbd230e1ab880e917700d46bb8803071a009c71f8b3713f9200e41f86131c150fb636883ed13951b461638f07071e0b5c467889924590fb61638a3103ae52da184c8ad0e5618443098c270c1220f412a824f08ae0c2445d80df006a278c01389e5115a18244f689e90e561844309883d184e095412784570eb627c43ae875f2982200c36f89ef13ce0fb449986938c36252a1f6c00b004e43dc32a81a91f3e061c065929902d63442184c72b115a18443098609107a309c12a824f08ae1d743af875b01be00d41848c1505460d4c50b89ad139222eca6086df07da2872184c72b115a18443098609107a309c12a824f08ae1d743af800b0eb61d0c1c685f501be0c7c01a80271176530435788030dbe1a4c38284e50026005422a92af0f960d4c1848e2726b21b4446188cfa8ca294a461d48b11323342349c72b115a18443098609107a309c12a824f08ae1d743af88bb00160e3406f8f071bc619cc33a8693004e3de432a81a91f3e061c94c48bb8f2232a222bc70315a21e8c22b854309c9213e3e1865b27d1))) (q (q (ReplayFast.packedGroup 6 0x21e44f64c25994e0f2c36c87c11b86415c84f90a51f02154c50281f31f3a3bcc6128a2e9f3b3e042a990a50796329c36c8c6300be12ea7c0d0a507961b64653909f20ee3e745158f81245a40a61ab83c71f9220f27cec7c11f393e061e586d9194e427c852942914021b7c83d90571b861abc7798f81205142966538dc3214a2e3c853c5bf174d429665383cb0dbe41ec83b90570f7a1abc0eb8b19194e415c6e18f3920520cec85287c114563d643688a16a14b329c6458dc2a13f29bc2a98a54a0f729042a98a3ca0ef29b42a98a52a0af274c2a989cea05326cc2a989b69e1b1d743d1487985420c8ca7d41d3a26211a40eb81d31e1a0b6c059887886130f2c36c830922053b4e83d8a6087db0fb45214bff97fe294a653c3cb0db201324d5c9e1138e28044d5943113fd318e60f8a048977274c4db8a1b140a12ec5374c1f94da274c4f689b7211229425ffc9e91456427c4e74b8f93da154c4f44899971e27aa1d0c9e3142e28744e483a114290f2e01283ca89cf020403f8770879720142df88050b9a0f2a1f6c9e7142a27340308a288797201c18f9077107e0e348bd90290e562d3c1e58e730e12137427383ed06ba0be418f8bff13ce28f450a88991da52ffe60f9057194d139e83b917b100e40a45a7883f07960d74739872b18c601342738227020609c45ff5057a132415c663909f80c2285a82bc9ed13d627a43f5895c983f197404e909d0d9e415c60f89e8a13b272415189c4994f269c4e789d128062712273cea920522d3c83b883f02be45ec73987350e56318c316804d044e040c3158ca71c7217c433784e6a13326bc4f29431145541ee4f5907b13a1420e51783e3143541ee50c8061145902ae0558078a0ef40a439b872b177540de81b87c2a0db207c8184c4188ea3102834c6ab0d4a071410243ed93de287415183eca0cb26bc4e594311451415e1518a17286226b2076c74310a100de0768036a06f45fc510882314e140c604e87c2a05b298c30d8a6e8ad715ac536484f982a213c9ac4cd7940e335c4e35029907620f40b688050c2201a412a86450f4d3e3e2e186dd091a3e3c29681bca04b1c2c364902190ba324280ec9e71fb227a263dd14100ca059c87341eb93b607ac47fc85513bd07ae4ed8f2d17da27544e6885d1396009c4ec865d0e1635544e740c1a03a51cc4e580431d120acc18f885310b2277c4ed83c717ca0bbc47f8297184e1ebc5a7879924fa521406089910cae07ac18c48ff85660f1c1778be518ba10e447f81ab238a2d3c2a187af0f46309c8d6876318f54076021901d1396218443289df01be276a80ec04310a621644ef8fbb13b5402e5e7883d0882402612b8c269fd744f45a74fdb93b21c444ea4b538a163c4c5a94043938a3f6c74c831f1d2e0cfc02144a5922e2762021c9a7036227143e987e10086129421f843b04aa465c3f087d3094a05ec94e89c8894b0ff40bd89c88087269c0d88043181612944e74c0ba012309a252c9a70362010c2fa89c513be129421d83fd18622722252c9df134e06c47eb8c0b0016150c02187e11e2612941ee84251fcf546c3d144a5871a277c4d381b1094a10fa605c9a7008606c42028fe7087610fc4ef838d094b09548fa913a808706c47eb89c51816010c005840501ce10ec21f8255094a172c726811b02d246541ec44a583623b448ce404393be06c43e98543199e195c32989cd0b4e170431589d1166a273c4e985f90fc215c402184a5204d302e0d88fd70fa61f847f3800b0a86195c32985a70c5614b44e9881b1fd6302c39a94a921e93fae30b8bb09fb7271419f89a71d3206c474b831f0fc2214c42c89df13b63f5c7f3800b0a863f6c1fe89c9054640246138feb0ca540261e490fa9fd7273c4ea85430c5614b44e9910f184e3fac395900192ba27627f5c843084a1c327edc31f1d32271419f89a710b2276c0d888531fb6277a7f3c1b1080a3f6e60586110e6a20ea7ebc29523dd0b4e58c82d30aed3eee0d88355078e110489e8297169e309c3d74ccf8362172c32b47798ef226ca589c9db139227643a38fce95f70acc926490395f61a923d7c3c71085027604e89028f530d0420d47318e862b421bbc7491f9d04d66678f131e75027639887db026a28c404e8a431e0e48244ea805f143a4fbc0428a07162629e209ac7310fb63c1c04e92c31485027690487310fb604d45188fbb0ee6027209acfbb10ba04d204ec027013904d6783920900be3eec39887db0f5204d4536913f06ee185ca7441358e621f6c783920900be1ebc6fc8fd716f204d23d7c7311fae04d42d487db1e0e48247dd87730f5e0d5c1e3933514da186c1818a79174a17344dc8ae5210a281c06682b318862cac17784030402468473684410c8e210a7ebcf07200a1cc43ed857d1e0e482402f8fbb0ee628c442e8c05174e44746264fd590d63aca7e7c85d1a413eee39887db1f7629f27e6cba724dd3f2e5068ae514cd3f261e38b4f0e6e1e5c9398e4e9f77482406f8f069d973b2c4e24fb7856e0ae403c4f8b9daa273a54bc0c306960bc2398ca9714b63e2c3988a5900563c1a7d1d35105e11cc67d18a2b10ba296c3988a570e8e1ea46908a172412017c7834fa38ee6296c398809da4123c1ca738357078e2f3c04e8b249f173e2c52d4f9d939e2804a148c249f173e2c4e78a550e62) (ReplayFast.packedGroup 6 0x6cc2e38809063e073c72683ed013a140450089fd13fe271c14688b7140e119c73f8a0b006a200c7348c768a03073c04e855d0a020a842b089cf13a6275c0f587ed02f627544e480352001158628081b30b8e202418f8b390d5e15845158a291462119c0eb8e71146a200c1c68dba8ac314040d985c710120c7c2ae885d039e02743f683e702f632fc1c68803107e309c8c4925a8a0302744f289e913ce27144f7846710ba39fc4f9803510063fcc4f1444b836608ac2ae844b13da27c44fc8cb91f8a27d44f485f9013a358438d89ee889706cc2ae844b1396273c4e989d713be32e41d281eb041d112e0d98e4d07da1574280844b0ac227f45028a11102a251c503456183661404225809d24f615742b08a2b145e28ec2fc8cf31461158693d87ed064606cc72683ed013a3acc3e4828d0ac24b7c11b838d121e374c11e884d1cf235ca2b0c3e7051a0c8c81f45018aba32e452a8a33151247e46a5444b8aba10c65398a3714b2410454943ed8b8e15841a98d80846f0f9c42e841a84573bcc0d941ff942e26b450a89c9286228720f3d089137906ce2ae85610abe3acc3e485bf03662ce459e86af10120c7c0ff81cf0db2449c93294f7045612641e58631001608dc60a83ed0396079c03384e52226417c58f8e451d9627c21f6cc150016499404e8eb30f92153c3e28e8308ca41ea1e5c1cf167216fc2ae85610b462dfc0c386510caa15243cd844b17d108ae2ae8561010218bc2a180f50b461954326852b086a06bc30a850b0f4507fe0d985bf10122cf459c856107da1b8c3df81ff0c5e0f2a0ffc5971d661f243e2800b03fe0724280822b0b2a309c8a08431107d1efe0f394b323050fb62df81b30b2e202418f8b39167a15742b0855f1d661f243e286e329ee1efc2ca862f00164e4411b876707d91efea7b856101ea157475987c90b460f2c34c800b08ca08dc1f6c3ed24e253dc63190c91635165e04081ab0c6245021f6c3ed10aa29621f6c855137e27d48018a22846f08dc1ff838b229a0e0a0d9cb39036618bc31885970b7e02742ae85610abe3acc24d87bf039e0fe49cb943f07d91efe37181b30c5e18c42cb85950ac2157c75987c527223d146ca83968acf227451d41b38b7e06cc1fc451d8bf24f6a1e5c081079506ce2df8eb303662ce42b3851d287e125441c468d93ca27d481289ee8acf1b6475985bf1b2a16640798c6b10da337429085668a3b1b642df8e6510da06248a0449b8a3a26bc24d89a88a3b147419d8337139514764f28341138906ce2df855f0a3a20e42d180f30f7e21b40e785bf1012157c28e85a301e620e43df886d063e02742ae8eb30f8a06cc03181e723a60fb63468bff07da30941d08c3f177e434261fc9f913be50c45404c259d7626b20d9c1b30ca219542a4861490db450463d81b28f7f16fc404831f013a15743e4886d0c9a19442a18f9f236a20fc1c2927b1d8a1a343df8c250bf22efc4db4c25813a29543f49332977f17e44f692fd143521b62df88050f9221b40d986550a861b8a436c5f50c26059c0b0816d0caa0e142a187bf813a49ec9ed8ec48a3b126428e80810f7d20e62d1830d1011208e32d8d548fc726c46aa89b88d1b28ac4d78bbf13c9119675982391ae50f2e24a80f50b450e5e1ae8dee857326dc52889ed140a1f8c4e9428f93ea40744f7427785660ae48ea8902843f19b413b8f7515fa03ea0e7c8391f021a340e78c25194e0f2c36c809d14a6294452a89e90cb6285c41182a3043e3ce452787ef0f85087e0e78839142e3e0452983cb245a27a436c8a55139e1b7c51e89831202027477a84150d5e1dcc4d9833b007a196c10f92eb24ea0e5c61f828f08ca21b241ccef50d1a0ff441c8e729f031a3477a8351167a0f2c1e38fc91f02210a77ac68d1dea429c7ac81cf17fd3bd677a868d039e309465383cb0db2294452a8419149e3f744d94f618fba35b275dc9b9134e3aec03089a89deb073c1e586df14791a3681b90290d1a073c1e586df14a628f44e78a011456196c77a8a4f19a63d8281bd0290d1a073c1e586df1de6294c51e89cf1402123c5275029839e0f2c36c8a548d1b073c1e586d914aa1a3402f81cf139e28044d98a1728521fc41979375172d1a360e783cb0dbe1b64357868d147a273c52a89b313d248b4a14833b19e91a3652981cf984a329c1e586d9013a073c346926520523d640138c151ade40da6e4c9a708ce372283dcd6f0f8540a61e59029039d3e762d38574897b12f40624f818c8e302a346c1cf06a20f2c346883d1da720ec427c61115fd1a3639a879715fe2e7c220405b8016039c202805a839f0f2c36f81cf1eb2037c1f643098b1a1f2a0e7c0df07961b7c4278ed31e72073c4f789d5146226e419a8f591f3a0e820e7c84f1da63ce465383cb0db20c240e789d313da11eea1889b6861327c44eb94311375073e612884f1da63ce4233809d039e27146e489a6839f213c7698f3921323e041e586af184a206c3f4907b039e23b4498896f0cb602747ac85bf13c620241f183090f864bac34688510562188423d507b88ce027427a4ed3994e0f2c36c8ed3013a29b44e98a6f088a27b2769cf5907961b644278c250dbe3b4c30d84192196234a7cec2a3066e1b427c0c4672261213e1e586d9194e3e04932809d184a3d6440d884e9f03274c5028a6f145e)) (q (ReplayFast.packedGroup 6 0x3bfe2d58a18868b26b41a28aaa898b16d403e427d8b8643b436e848d04fa131277ec6cd1d093bd631880e91731369e1f58da69d971d341f488489d930a9c05982da9d8b10547b6911510ba073c5114ebb8cde19c49c646958d2a32b23edc7db206939f63ec8ec89ce71f647fc4e678fb23e32468c7dd11a130ae04e8efc8da3105436840398d6200e227dd27709f50c862be8c2a846f0c8411b47238fae1c8a727c09d2665392e75991d080fb1fd403e4ccb866a332a722cfb7249125e642e89789c8716d481343cb8796435a71ac6c11da9245e3f5891686bf1f5c1af4b9b8fae2e6a0e3c13d038d2a5e1598a9686c3157c1b049138fd6244a499ceb31f250afe15d8e7c828f0acc49941379c6a0312064c2bd019101e609b8078826304c403c413d827a01e2078c0f100f102fe05f80788283050403c40a9815201e204fc09f00f1032615f8078814b029403c4013802603220a2c0130289004600881469c8300440a241498022052207ac01101e903de00880f681fb004407e49759526277c51d8975149937764e985f9139d376e72b8a2e9b6b12242e285a29b2702742894d81a26e2e4a6a7ce65081e09fc23249bb829a26ea68eca7310aa29da68bc847279a4b7267bc1d3137d338e05c8ca78b6e3f7a277c4ef13c131ee54981d313ea26fc5068a371a9e296261fca2f0aa628aa615d207201a4e642c28c2b01aa26c2612cfcb137d2ffe72589af13960cbc4fe4bf1946628b44d789fd1e3228a25f4c61b14060f9c5164bc193122902436c44110da10ea5dfceff14e52dfe7c28f7d00f12d9e96f87ed14212d1e96f87eb14d504e609c8078801b003411c80fa9637505c7a28b0e85870b041614af580161d945f14aaf8b7a2f02458c3fd076e41c441e81678a1610ec21c816704ae01a2453c7e10d9a2d1a0e2c7c70632071482e489d818642ea436c2712341074e2e681d310091586726902283a715840e986e290731abc7bb43e18d6e07cc10b817f25d60f8445847bf83e60c8c35b8cf683a7173c75081d28d2f0ca41508ff483a7074c34b89f50ac201345398a7d146e0e942b08a85104a486410790fe8d2f173c45144d785760d4c2e780eb126641745e0943e849b17e452c41d3952628dc2508561150a03fc4cd895b123209344fa809d14b2276c91090ad141a0a840e98a7c849b158412684d70b9e3f32332c3cf1c9d18e60eb87dd19c5158620c8a0d0c7228dc53e8b15063e0d644ed89f505421f740eb8ec915263c5c5f685610fba356c01a87091a2e2a2a31cc35b14b229f46c78a490b9a2e944fa89db1c9a0c8c214d023015a0b7a072c4290d2a03942d045e58fc22a443f487eb0fda2a145338a0d0bca166e1a980eb0b361f245b38eb28b370d4c2e38edf155e12542cd81970c721f1ca21459b9c82166a31cc5c7155e125476f819728862c0c15e82bf1c8517963f58a670fc22a442df87ed141a1f845488ba709ae11ba2cdd1d50b3636522b2c19712c915860308a2289af276c53e8a590fc22a4426b8a67114e1fbc54286dd230227d460d89bf06a6376a26bc7e11522170c7968a850fe22024506834d06a642344fa41158dba123408a8c691d66135a291c7630d5513be1f389e489af3e3c5d5442b8b922c9a13cc6c723d909de1a682b309de46a43e586972255089e3e381c3856e09da062c609039e01dc06285cd1012228c1ad8638824f089c51b403b941a00ec4ff40c5839e01340628013024e01dc31c85e50aca20ec41f825d1fe242cc68e8acb27ce103430b93d11b62070c113885d1ccd089e5118a67137e3a2c5064127818a15940e7804d00ee2fc43848dab107e2f3c1c68aff15f217c469b812721521f2c9e8822683471fb40d14227861602146d88bed0616305404e822704f10c2e1a884d7167d089e32c843106162cfc113430b8cb210c434b822706a20c62113d0311b6a10aa0d1c9ab140d03160e7804d00ee158421480c517e236ac41f8bcf1a6e52cc3e5856300f2068c36e87cb0ac6372c33282270c563a0c18541a3839e0134214856100ee03145f88dab1a6e1f2c2b18079107e2bfc2828bcf296614c40d193a90015068e04081a3293503160e78077018a18e2214c66f0ce201e2062c1cf018a01946d587f8818b158402680771a6e031403c85630a450316062804d0ac201dc69b8af522ee01a43388dcb275e005421884290dba44fc30b862b0c5a125c5b793911b6239a40764429809a01dc69b86711b96005441d8505010a44fc9d4862b0851158641d81cf09fe1cf412e883e888b124c72943d182d2096417683d08863377403b929087db27941508560845706cc779822b0d1606cc2e383ed039e2f2a1f6c22b10721efc2ae83ed086227d21f6c7f107da06cc2e3809d0a9e202422289c513be4dcc4ea4445813a21b45158a2913ca1114518486d83e61574345831f0fe2157c759886d13de0f9c4c08b970e86440c4f18dbd10d62c3c032884d09c921b618f82a129f520e63df83ed0366171c07f883913fa27fc4f089c7215a280450883a516721abc4048e2d08ce075c6dd43ed836639341f64839839e106450647bf8ee608ac3458d3b036515866c98a348a0321743f8940088971fc434589e51e922d2a115c1b30aba393411583ed0896073c28089f513b629cc52c8a0d0fda0a8453e93f1144600d44ae8a8a8a03) (ReplayFast.packedGroup 6 0x1dac54089df063627e49ab833d0bb64f4c52686cf1632297218dc9df11ea0c24938831b1d0e0cc42ed93d3005611cc52e8cd3240e1ce218dd271063e0c2447a831b0a82039c84b81b11fad24e6201840500151506159947689a347140a3431b89a249c418488f529ce176c56b87090a820c6c6a48db503d214b4431921c863749c44c4831a8a83134418488f529ce176c56b80eb12710c6e53592710a8248d418f94e70bb61f84547870910c61e74544929f008a3d4430d8c6103d2345418d493994d649c42a09235063e539c2ed87e105661c244c488630f3a24e494f804503d23d4418a861b1a2926262969486927349c4547870910c6486a268c30911ea49c418f94e71c9a24e465d8a6b056633643b185db0ed61c244c48eb116be0c5400580cd040251842488a4d0bb616bc47a831f24e222ec268938b168742147a84989949a29ac2d782b319b21d8c56b8a8129ce48dc8e285430f46109452e93371e3e2c6418f8caa9273393418488f519760c24a7385db15ae1f844ef8a5d0e732a245268739041a530a47ac30911ea277c51d8343066a176ca7389f891eb0c247ed893911ea28c249ccfdb06121c4451a88f586860cd42ed94e716fd0c264c48fdb11920d0461089391d0e26244648fdb06762dfc1a385db063e49c46288309168623d25bfd4f313dd0c262028c5106122cf24c4c9391d0e0c7c93889df13860cec1a0834713f228ec2ed802b174e26242028309968634fc15981e3132206fc595830901ed2d0e01582b300ce493c0ef89fb85c641724c4c9c313be0d0451d9271067627e418f898907863cca4c4c9391d0e277c4e183470bb60cec4fc9271063e00ac47a49399272277c19789c292733f6c19788c891eb26644c88d3e919326f438889b89177463c21d8439035e0a5c03448a58662229a431c6db0a821e723dec7bd031a39023dec0a1031a0512276cb9d0eaa13b234ad09306290c9e19382a102fd14763aa8b4284d31f8413441358c420fac425410b852e2fd43d340d1970e03444fd81350b7e2e9c0854135942e285450c85a9249604d20abc351101d042e06889fb13c610640ff40d18d2a1324511851d021627240ab8a13051a0ca450b86dd142a287423382f9013a39a473f8a2101a2289c63b880281a3055c78b869509920274068949c8d2b055c2eacec51425055e085851d0dba285450b85d502ae16dc2d489ad1de628622eaca170a3a1b7450a8a1d08ce1abc2648a230f7a154c7128a1b026e289a0abca170a3a042c36e8a15026b2874233809d01a215c2085c1351676042c50b41359672285c5a089ad143216b499482f9099204d4431926714260cac7348156826b2d044d682f9142e2ce450c93290b5a175440188bb026917560629085143513262648b270a3913262e68a1701a214744d6802b0b7e175223bc66d16fd0f961f2819d083d108e1a682b30402108a068c0d1142d108e18a8b2b0743064c07b40d18a3a0214068415793f61fb428e8ac50e863112068c3a10bea055c0688bcf144d034650a81570a3a0e841ab8a1d08ce27249fc89ad0056108c802924b14322cec5d285a714463c5c04e88f512ee24e485587eb10aa2e1445284c904ee27ec06a832f11920344336829f0f95034633f8f3f01a211da264ca1d1cd6072c3414157943a14741d081570b7e285404e85f508ce2ce44c48a270bf2286c2ae86290992167424986951f6e372a4c4c51d139200ac5118f3b1cfe28820abca150a3a0e840158423142628744e483a11432492c2d484670a3a539c4d688c90056288c4bb89391796055c01e898918b23c242998008979702742bb48c9813a02c42bb43a19e2e14744f1810b0db21b745118a1d139207fc4378a13128e0a34513841913f639c45108803071a08da085c8c9170e20142e683a114262cfc4f189ad017228542d489fb01aa278c1928a15021627221d0c8050b9a26b45c389e3066e0e825c3c0850a39287e24693a091932ce450c45d5943232544f1451d919227ec68b804d1436287c28e88e7142e28543498a19200a07fc4f1451d919227ec68b804d143e286c50b809d0baa28543498a190b7e2f2c5098ec50a3917565098ec50b92175428ec1cf144e2e9c28e45d5935a288c2ea8a2727de126c857925b13c6200c05c8b869193345c4d68a1f142e287446485b70b5a285450c8d7d13923f9451148c9943e013450d8e931a2e287404e8a1711921fa42a9865b11ea25dc49c8f771bce073c7b68a27142617e4418809525ea1c943ed887e9bcf232417c87e9144617543a48a271bce2b127bbc2f9143e1fa42a9865b29dd23264d68a17143a3b1450988c90baa289c0138f771441379e50e8a230d62285c2a9865b200a0d5c1e38a191a562e942e48de69eef43344e448c99eda278c85788c89edb40141ab8a1920aa1a4c50a4d17809a285c50d8553143a345c2e38f6d143e1fa432d89c91fca288c0e78a271146399c4f14f6d9a2e171c75c89fa9a2f287c0268a171eda284c7628e930fd2286c50c861b0d2628547bb89fb06a640ac68b4f77943e285c0268a1b0c363db45098ec51d26225209ac13513c53db650d8a1d0cb63d2450a86b50d2628642e38ba5215e2c627a4c35b0b9e202279cc1b1069e10fa78bd26725223c5ca208e929e2f009c5098a1d0e56288c3848803223a0e344f18fe91391)))) (q (q (q (ReplayFast.packedGroup 6 0xc6c6d38bcb06662e1c39c43cb838e062c95f8b090e8630844128e871022218444a86171c8e1d4c945873907960cce8aa8f40838f20940e388531fb607bc6a2897d06660f2e62c8bca838f209472386db1fb607bc39c8b331311062e412818b1fb607bc1e581c71c8e1b6459f41c7904a062c7ed81ef038e0f2a238c7250e2e29ea0ffc7eb1bed071e41281ef184207fc723870900561b645bf81c709920f8c3cf8283207d071e2458e470db207fc0c584a108e2071c3378e5308a2354a2b2c5f918e5071e36c849718d61aac5ce820301a2002c20481c68917391c36c81ff0e12412a189cc6b01e20c4c33786ac88e3391c7ed818b104a07bc59483ca888b209422243cb931a176a0ffce470ec21d8c0ff8bcb01e618c423885a507963acc49c8d9488e307fc5e58493019211c21e5cc21104a0f2c2ed818b131232ac5e24471904a391c1e585db0ec607fc5e580f30e861a8ca27831c888b3f6c0f7898c8797391c3b181ff179603cc0c584a10b3600ac0d98e2683ff391c0c584a1079600ac22281ff10ae30820ffce47079600ac5bf87eb0afa1d8c3a1818b094239340ff80e70b9a0d4c0d48122888b391c36c88250b2639d438881ef09b90f2e412818b0bb616bc68a41ff93123f6c25088c928620f2c0ff80770ad643120c5ce470e121ce40c583798ec2218a0c5c7391c8e062c243837917d63aac8764379904a176c4128853088a2f2c0f78da283171ce40c5837921da23242228bcb104a391c238915d16fe122c2ed85b30032116c5b8898889172fac7234471904a391c01585db06f22324222888317950de672386db18d203241bc80bf069638aa1bcc379019211145e5882503de11c418b834f06a630842ed88611b4511c649c848a8317032439c83791c8e1b6c384818b0a9611c41a5834f09160c74351879c891720947238eab0bb648dc2e5854b0db61c242b28409091515963b191050015122e61088610352065c85e864e88e3209472380c91d56176c91b85cb0a960de40f78fdb0db60c5c18c89390d422ea442985650352102432785f5262a1b34497418b8e7243b44648e470e1220942a5848b1686176c5ed85c900163c740c591f108e1122e72390ed1192209424585db168711145e58825110707bc4298cf88917152c2e48db486f311145e5882503de391c36d87091106122c2438b4318420de446490ed1a2e176c5ed85c90a963da46dad3471e39345e4308cf886f3039c1bc9460968703342228bcb104a391c36d87090b32152c0d581950ca61e9c32a82970b4e47d45a14883888a20940f78e470db61c246348d1701ce061c0c98195006e43b433786a9061e36d436d8beb0a960064235843b0ba21e9c45d825522e6220a6dac8251796391c610885717d6176c6d1cb011311345e72386db0e121d8c355820310c6002a222ce470db612346348d1701e6111268bce470db612346348eb323ad3456429882503de3512655c82503dd30b631a863300152e8653c871115052e760158cb916fe26241e588c88b27391c5ce86d90b252e76723882503ba232404e8989009a3d4483b85f9173a2dfc05c8fdf0af2169c95a845b0a9643b478e4b9d809a41dc412809d03ba232453c8e47200a0d5c5e590550e7211f46d18e87131220940268f510bf241dc0ee88c914f2391c1a890550e724ad43498a61200a30b45bf4b158f860aac04841dd8fea20942ed8e4703ba29e407f88250bb62c5471687f114f235bc1a98473245e520258ac825162a176a2ccc763209634522c9c3331cea23244c48e4700562dfc5e588250796132403b8cb51ea116361a88b8087974ff47ed43339c8e20943848db50796125468a858d0666164c2cc88050bb5166672387090796125468a8db5091a1ce42c68333104a2e7474380e917410cce41284930b3e389c2d385c10bb6232419991c301920c7435087ca8667209474383331a8d16360d581711c8e29ec38b8719131e24344a788250b1615742cc8b390caa19442ed85490c2a052c0b0887b0332315ca2743cb8e12391c6da88250796176c6f38eb318d23a1c2c68b990b461ce42e08ba1995623222c6ce471bce1f145d08eb306f231a42af88250e1236d41e585db0b1a03a468b8dd10e71379e41287091c8e36d41e585db0b4a2af42ce87390b82345c0798c69088b1d8c22280f09b6b18bc3188d149a2f23244128cab1d0d34563b1800b052a1e7a655c333188b26242da8d46973b124c24a80f306f203c25c3c5b5131123d6318800a8e1b124c24a8df086370c2453d87272a150c2638c87112a1107be18d8fdb173a176c1988e8706122e1c6228147179649c447a82b30e1a336418f8eb100161d8c5af8315040251843378bb50e72124472986af10a607ba622d2710e1a0c2418d8fdb173a176c1988e8711ea2e1c1598cd90ec61c248e2885310c61ce436b89890b6a48e229ed18f084a14f2386cb8706363f6c5ce85db06623a1c47a8309063e49c43848c451a92051c47981b909a203ac159870d084a0bba386ce170e1a36d43724c4586362f2c6558b9d0bb6410c6224cab86362e742ed8c598b562622622c85324712fd62e58ed08d0f18943434bcb94ca1c445304b9d970e539c1844b8786360c2447a8fdb16fe0cf443785da818f1c4423380c714c9262652b871114a51ce6523871114850c6e47a830924e2) (ReplayFast.packedGroup 6 0x506c9388b370d5e3ca43a38a490faa39742338a58968f1fac6d34b4394da39c44f64b378dba0dfa575c7d514661a5c504455f94662a144eb828d10ba10649f789f1093629e42af8803006a0e349d9841a8abf2a147388a82838716fc2af90d70b4218c457541098cda372c7db81c309c6124c0848d2695db2bb425a85ed0be214940054aed827e2bb258ac3c7158321b4177498d894213124c4c135110e315c5be47a1a82e21ac579813f1cb5029e05390db0f4114461598510929b1d0c3bd8ea50d59248e2dc8d1e8897218c22589f690c727941ae886313c2539449189a913c2279406a87f309de25345bc89ed00ee31e4068494d90ba31444fa4863938a27844f8835d1352218c4f3846d124737bc4f5486393e20d744f089c5124627ac2e18862924727c40268b8f13da27a44f090ed135203542d68f2f08ea2fac464c81b0465218e4f7880b0dbe3f944fa444b93ca216c4d489e510d227a2119c9e513ea217422541f1a08e026a072ccd31de6074c2df822b167207c420c88091a760c7c072886301a23054734881d046627944f0885d16c108ce06888c91462272c5158cc7071a200c11948c9813a21741c788eb0fda335a431c5bf1ab601dca3380352692124c2ce8e9f08b218bc27441f19de62ce4371859b2572074c93d81f101a2499c5b388c92572218c19941f18b7e07c440448c9940e27f456089e083e316fc1158b390dc603942cd898d102249ec0e988c9140e27f438d81f0919316fc1158b390dc603942cd898d24f6074c408892324e2253458a88c91312271258ac9cb04662792491c59b0b7e4d247bd84930b3a185c3148631176e360c3848cc9124628ba4c6d27b147628449a484930b3a185c3149127112926264bc89f2929b27bc5188a811193204455f48838cda4d22431c7ed02f5112e4f8844b13c1209e74d80d08fdf1f0c9e182a114151dc613f933e8e732bac24c4711934e3dbc4e846a18faa4202348ce7114e118760638d0e8c3327546898a30813f1f2c7158e6b013e469482c427988ce197413c45939eca26a419789e0899306ac21d843f07860a6a048c5f9012111f60f98d8a88e32de44f64333a1c227bc4fa871b10224ae41b287b108e211f41998c1518de0fc47798eb5101206cc18f8b6088fb11c44fb89f513de1c6c87089e9219227b450f8d2313cd11c64f789c52572169c2df8efd13ed0cce4f7871b01a2322c3d8431ba5720c6c0688b4706661c6c5ba88ed126225bc4e289eb0d921ec459e85a70b9a17244f489a913ce154423384458e4619fc2bb80b11e410cce756894c863717949db41f181fe0d6455f8e30818f20940c585db1c8e031c01287388317071c610818b104a1f3443086a083bb18c484740c7904a031c22285da818f20940f88f51131217e4264831b1d0e1fc42188b5b013a154c06388c9104e263c0c58d6f129e29ec38c8b14818f031c5e585c703ba228c5bf41dd83160774412831b1d0e071c61083330cfa3b5a199c4c90316077435a8d6f24ea075c7ed431b8636031c2df8bca86373ae45d38b7f104a07c47a888c919c626220f8c18b0099031e0638b7f0666132423e87ef0942071c610818b1ade11c441294e711923f6c0f78473007a26240268f51033e164c30c861d063607c4348459392961322063c4c90942062c7ed84730b2600c406388c90e2248f453d4711838e30845ad871103ae265c10940c7831615f40ee818b104a26240268dc3018e17e47a845938316128423984c908fa1fbc6b78690866716a44c4432581aa31220e3c825038e176c199835713120c942648e47200a41545e5894b0e710cce5bf8771104a071c2ed85931312062c0268f510bf2027472393d306651dc67ed8825038e176c2c989890316391c38488c921da50c439c86df0a962f6c2e490b90f3a3a443b843259c8e20940e385db0316185c04e8989009a3d4430d85f91796164c85c90050e722dfc1928fdb28622322413c5b71a35071e3e681c703162094350c1ef110913260c58ba0838f20940e388530bb5122e1508cc4838f20a4413818b1c8e20944c4804d1ea2071c9e981dd06671ce4192c46727a60d6c2a98e4d1966408a0e3c9890316391c46483250dbe1ce47ed81c716fe164c8028711179623dc5414325931220940c5804d1ea2154c2c987111506071c5bf91811186401474385c917963c6439c41c78b262624412882b1c8e2cdc743835120aa1ce4a188fda8317391c412818b1d0e071c2ed86d9064a20ac42b8c21005639d44c48b7f166e2322192c325104a062c74383330e86071c2ed8d51079701dc0684325904a3d441e58c210916232441281c70bb6391c36c8b3b16fe062c7438325054245744c48593017217e42a98c2f0cfa15e2245c825038e176c72386d91ea20f2c61083330e8623744898bca879720940c58e8706661fb43a181c70bb610c45a54333904a071c2ed833301a2391c36c87090f3a00ac2a5898900ee2dfc39c8f510796338c46443cb904a071c2ed8cb91c8d0cce7238825038e2e742ed432d864a400a0e3c1c718422184412818b1d0e0cb43e68e470e124afc19987e707961abc39c854b16121d0c3d0828302a10f2e0e38c21104a062c743832d18890cce0e3818b184220947438b91038e062c95f8b090e8630844128e871022218444a86170fc214642388e470796)) (q (ReplayFast.packedGroup 6 0x268c38d8ba524f61e225f4c6af1041093e1278c2697ab1abc04580871d4a2f2c4cf86dd0db2266c024804b00d601b403780472a121abc798897f0cda022c043808d17aa12ac33e84750d5a1d0c3c14bdb81e647025e5c049009601ac036806f008e54243e786af1a3e2f2c4cd86db17b32f144bf4bcb8f9e36925e3c5ab13051a6e33686ad23820c6226fc66d0d36080410180bf0016137c37f4bc58b6a260a5dfc66d202d19260d586491e192ede1aa9108975f08d41c44ba18ce6138c17d934b23e92e762de8a1e972317049864b8f8236047c2e58e4c970f03c40554b7f94a617e45364ab792be247455b4b7d8f3a1e7c35386a50a86152c0c08baf04092dde4d98b770676273a5bbc39b0fb20a8c16c8b1f058e38bc776922c96eb21545ba4b719b6205ea5adc2950362442421f8f1323912d2e03380630c292d267598f3691e70acc6a488f303f5004e065801328c2032418b499781d60c746ca8203132e002a556ceb1269e0c5a4cbc5c11d660772499c66d0b7e20243e58933060e124c014409793a627b404b8a1a87db005433a83ec926703243e54127915601dc0934143810a050a45ac8b5108d24662b589b9140e3fb453044c180ee2b120a1d2c324f6253404e804d24ba050c2608919108e1fa426b92ce9233497404e8f010e92135a260d25d0ace013493d894d013a074c5398a930bf2434406882b509821d0c038891901360eeca38834d1a7e477467587c515a1246692e804d14e633dc93d8d69115616b41a691dd210a34649fa44c18bca211a0a1d25d2586159c026927b129a02740a1895b1232266c4ed8a7d14e62a4c54286b712c2196c310861f0bf22f749758887231a21ea0a1c61724ba01342e4809d155a37340a184c109af265c53c44c1a4ba4b0c2b3804d24f625343f48749094629b42fc84c11696308a260c567013a4344068834d1266135c64d8e151331050e2e48dcd25862a249b2834d1266050c06884d721da34fc64d8ceb037e2664a1f890f0a7e1224692809b09823884284904682870d3454083650286243c23a859d0b4603ac0798c9b1a9e2662556cd690ad640b430d84a314ed265e42a84a30e3647e46b049579272310a4a6d12700ee499a461c5c9118522de67b8a5914e632d453345df8b5a177a45ac84917d23a02455d145177d21167048a4e8ef7380c3e543cb87360f2a3bac2c30f950da615983691f6d1dbe3a18e52813f0d341598423013d1c860d58d108abf063c72044af95a2043a245c1d71dad0fb638087050a4e13921bbc025202a1b7406893f3063e0fb4910855f0fd20ddc51889cb13ca075c15194b687db207404e926524de08cc245817b071a0e3c45b8803146630fc1f6448b846605ec42e88b71462122c4e544a99d061dba237c3830812101c005445d81a6033c55b43e594d6293c6ac8a60865b1f1475986a50d4e1254a09407180e233dc2f2828b15260314237832d141a0f942548a6701aa41321f2c45d0b4e2012196c07103a60dfc22e91811e8e021437e428b80e211741459219108a2cfc0e98b3927550a2e130807119ee0a2c7a380b906fe0f94506832d00ee11bc2fc8c9514ce3cb46538aac865b33dc19680d087cb01c414585e525f20f941a8826100e233dc1458f47017201dc23784af0b4e3f7a257c45d10150f96130807119ee0a2c7a38f2725fa0e945118077041e11ba145c07119ee0a2c50683e514ce035413085ad08ba12bc03b908508dd12be0e98b3b024d0f96794826100e2074c1bf827d155a119c545865d104a49c404e8bed0cfd0a2e22e9180836f3b0c068407188ba06dc4058747095e2a3c03881b7051627641ad83531e4e509c665428b88ba22d47a341b78b9a01c63a389d908ba0dfc3a3877516763c9c64084af151e21544cb89570e961d34345843106820a2c17c8b770b9216fc5568a650daa00f45a3828d00e222ac0db428b88ba1d1c3ba8b3b1e4e282c3a6874b095e2a3c42a8c81013a0984a138341051a0f946e3828b2a161c8430093188eeb098404e8747190212bc547885508ba3d1c3ba85f914e201dc0688d7b17b23c9c59c8b3f1b624ed23bac09d0e8e12bc547885508624c0a0cec3eb033a2f1a257c45d168212ba26ec47503fd12be062846f04c2154c3a3837f08ba201c40285a70952299430d808514ca0c7c26e834d190512a659c845d89521172256c0f10b4112a625780c508de154c130446f94e61d1c538445d84c211bc7a3845d06fe276436e8a4729ce26f401e85b71e52119c2578a8b0d5e1d0c25684a90ef61dd423a8d550cb24c3c4a681e9065e0d0410c8a0b1e4e072c1e38c6c88bb098404e837f1e521b7425780c50d5e1d1c32e8919133633dc53989db149235542db803d08ce1c54389857108ba17ec7a9446f86fe1b741308b370e8e27647948a47286226f4437837f0dba098459b874713b23ca45239431137a3c9c072846e966f074c33b446f858e0dfc36e8b3703a611ba59bc2c706fe1b7425780c508621d1c42e8a7114ca276430d8335112a137420c8a0a922b39c44f044af96b62dc47949271166e1abc5458a8f0faa098403b80d1122a26f443784ae922b01dc0688a4708ce21544ec8997122a255c01e85b7088a29942ae86291692435a222c5b708ce15443ea844496e32d6c5478a711516215453d87d504c22d9e2fc8cf296b7) (ReplayFast.packedGroup 6 0x79442b882112de08644c1804d1316083c19489730682259c18f885703ca0e3420b8c6d16f2261c47981b91a910866410896f10ae079421087f7071a0e541ee897704320f9c4b94219856a31b44cc81b9040e020c13a846e83cb07944b7821912f60f7c4cf84ab039e20844d144ab843225ec4cd885d07be1e144cf43df83ca2fdc4b7421983ca25bc610804900de012c036804700d6137ca8584ab0432266c038808b011a0f7a255c4ab043308640f28bd912dd12ae4cd86d5010a25fa0f2c5e703ca539c4cf43df931e1e0a0f2c1e5056625cc15a89770432022c04484ab12f621841ef44ab8bce137c255885313460f1c41e8355078e2f3c7f5850b0e7a095c88444ab8bce12ac36b89a3011602341e3883d0e123fac3c4899a87bf0f7c20f45e78bce267c2558219013a026468f46d78f9a12ac10c8b928957079435786d70955179e5ea81e5009201bc025806d008e01ac26f950b011602343b98071131e1e0c35786d509570da44bf42f38926070a10cc1e50422267c18f804900de012c036804700d6137ca85880718a254244cd80710e162eaa108c33d066225bc159897283cb0124037804b00da011c03584df2a160bcc0e595090cba07944cf821113361c2c56642118092012c035806d00de011ca8481e5133e1b342f3821113460124025806b00da01bc023950903ca267c36682f303960864798886112f60d1c7dd896684330124025806b00da01bc02395090d9a1f3c5c9833106860d1c4b9897b12ce2f1474242118092012c035806d00de011ca8481e5133e1b3417981cb09be3224a8541e58092012c035806d00de011ca8482f30396079479886c90d9e266c215897e83cb0124037804b00da011c03584df2a165424045808d03ca1abc36c899b00e21c2c3c141e58092012c035806d00de011ca8481e50d9208444cd8bcb005625ba0f2c31f05e6072c0458087043207a425586710cde07947158e45017e2cac4b3832f12e512ae18f880b0b4e021c04686a9022611d4255897f1b1e259c19d832f068225bc4b9895712f5311604e8b92861324fc4d142f385e625bc1848c21933e2fde19e8be9809201bc025806d008e01aca8481d70d9a3cc2184c04900de012c036804700d6137ca8583091346073c4cd898f09be0c244d181cf00e2266c045808d010a25fc36a87829757022c04686af0f051e164cd84df17550c26179896f009201bc025806d008e01ac26f950b06122fdc410897b17d2022c0468bd9133601c43c24bf786460cec4b9841912cd2fa642a899b17d20c7c6284be990aa266c5ecc6d9010e022473a842b12ce25fc4c180b90b6e0432410c3a5066a215c210430980de01b4035804b008e0c22179c2f3133e2f64015899b10aa268c41083c728452f66179899f09be2eac5eac02b13352eae024806f009601b4023806b2a161dcc038808b011a1e144c7c70b131d0bce17989a310a60124025806b00da01bc023950905e6268c3e68bab1df90bce17980ad1756021c044869b17aa21844bd83c705de0d54086896697ab1a6c5d58d9290cb1f3c77e469b863e0d0c17783c712f50bce1798967068e219434d886505e6259c1a38bab1a892196430897b10a638dc4d142f385e625ec1a1886105ea0e34210486190c221944d142f386aa0bca5d5cbab06620d0c1a3897312f6259c5e2cbc7178a261c8c8897e97570124037804b00da011c0358bab12fa54225d5cbab10a6268a5d5c7f510ca25ec1e38bab05dd219643280df13352eae1aa80988d37268c17a838d078e10844bd4511818e20c226fc69b1346137c5ea8be90a222fdc59d899f0f9a3a144cf8bd90b4e267c3368983013216ac4c3848d17563bd471f91c10b452fde2888bd509be2fdc59d899e97ef1b344c7451189be1a6c5ea8be9134625ec288899f0f9a0d0c482899b17261b5c4bf8bbf130e2c044c1451192f6137c288831f0682202c2e689668a232f544bd84df0d362fa44d184210fee0e341ca83dd07ce25dc4b985111d524d446774be993462fa44bd921910c200ac4cf4be99676214c4cf4bd58d36268c045806f00da01ac0258047011a01245f4899b2a121c6c3648bd497d7381c3de4be992de01bc036806b0096011c024950909be2f2c0f488c69797075c0458087042a086419a833d06761b3c4bd899f12ce4f4c4bf471f8d9a4d7a34dc98f0d36266c38f8027104321744bd471f89be1c7c4cf8821063e201a410d11d0d36266c36488208e3f1a6c4cd86c90f9e1c7c4bd8b93113b0d1c198833d12ce25cc4b7889d078e382a38fc69b13360d0c38f469b89be1a66336875b0e561c0437f879f0f3a303c13684f905322bfc70c45e792de0cf47d844df9796179c26f899f004e44744bd849b083242b44b744df8bce2f2c18f866d06860d1c198833d12f6259c4b9896f078e42ec89e82b305de2b2466c8ceb09be1a6c34c91388bcf268c5e5831f0092012c035806d00de011ca8486af17d2267c1a1834706620cf44bd896712e625bc42985e7056633640d887d50cda2fac384871b13361b6ca3c8fd71c9a4404005889109be50825f5c85310221abc41889830bf2262c5fb889b130d2fa6024804b00d601b403780472a121abc045808d0db2266c38d8bd590aa1e225e5c049009601ac036806f008e5424357808b011a2f2c4cf86d913362f542d38be9223a))) (q (q (ReplayFast.packedGroup 6 0x281c38d826f0e8637ac15b8283086e0f744ce42b78f022832137ca0d140e1c6c7db8487056e1f243e383550d5a081413a91e304de1c0421b8a0b231e19743a3876d08d6132c3a2473d904a308a33dc67b231e3c4c2a28cce8cf706c41aa825685230304198835514220f1c144c1b12015062e35786c106d22822060c0c103163edc15a87c906aa06c42e589cf05220e348c783c5078e0b944ef811f2152083c4e9860705110a464e3829103620ad41aa867b0f0a1cf441e82578882095c7bc47858b9606c476891010876151c98881970c6d1cf60d88355199e2d2c7bc467b9f6e316c3fb89df13b61fd44ea8179139e172c25189d7143e226c4e84291856a27247db85450a96276c89e80690522354477c874321e22762148c545227a01a48c7853f03620d54220843b0522095c005883d032e2d2c6b8418b939e062c2d385ab13a206c419289df0cf63b444ed873d0316169c06081b10cf63b4419289df013a274c6ee881513aa277c3d688308d1306c41aa86510d12333c31785450016463c75b473d943e275c25189d48cf7062c2d380c1139e0c944ef881106aa16ac4e885470bea027441887ad13a9151e2a5910116b6134631788f4864b06c41aa83251629062e06089cf09a21e1c0c589df204e0d5417781df227a01a45f280ad13aa1b144ed873515ba151a0c5c0c11532275436289db0f0a02746b089d5139e02740c5867b0e7a2cd42b847f78b962edc2a59101052a503a3c3c0c109a20d5417781e304a62eda2a3d05713a6273c04e8fdf0aea277c2fa87ae89a30f1c4ef918f071a273c26889d90a8e409a3c2c5f50f0706c45fa454793aa1abc362904313b61d6c2a3872d0f391cf64ea86c520862efc4ed44d192862752017cebb159500b6496802d12be00bc366894e898f12342de84c680673364018c763234500be4a2809d005a257c0178949157216ac68f885910a6216c1a3833d12b6258c49e89291f7624c2017c02d12be00c44a9802f06620d1c19e8343126a24a4498893d01d613446a48083092a0804725402f8062254c4a2809d005a257c6d28b331a3e2e4c4ad89410b4e16e442d86db125224f40d8854b1c1a0d846008ed0805b00c44a9802d010a2502016c02d129225143f5802e805b00c44a9802d0066253c79689410f0624a449686cf0e7a25123c1c03112a63cb44a0894f0b36334c49a8931125a0c8c3678fd28e7b16dc7a146d78c5e466a344c6311ae100c63f4894f006200cc34486b712591b0e568823d294100be2be85a9005d1af650085ab14051a6e2d38b5d0b75179e1a687c90f8a027c4fd45c7a5a62a5210fce65081e09fc10f44dfa5c228fc2da8a4e898308f411a813d0266136403444ab80fe02042378c1c884329cc0e78a74882f0f9c4ac820a87bf4444719439990aa22da184cca914d507960f28a10842336c410842738432376c4a38b7e843309cc6b04211898222d20f2cd59140d022e3ea86011d39021e3f087431746236202ec7c500b901be5a9883c80db216c3f3406b80f201a2025c8530a25011e023896a8093142c7f34047810e267c1088987178e08444c38087133e022c1a38967068625ec18f87e100d601b4024806f008e012c0f2891103620864a858bb912fe172c184885910a6266c4d1832598163b42184c06b00da01240378047009607944888087133e1b0481389828433021c4cf808b068625ec035806d009201bc023804b03ca24443608219004e48ac4d14219810e267c045834312f6214c44e89a28423021c4cf808b068e259c1988973067a25bc108831f00d601b4024806f008e012c0f289110d82352447981b90d36268c3e688531d0a021c4cf808b068e259c1a1897b066225cc19e8bc512dd022e035806d009201bc023804b03ca2444043899f0d8208640458308843b0aec8b3421980d601b4024806f008e012c0f28911010e267c360899b10b23b3a045c08b01be25ba046c2b3078e4932045c08717d2267a044c56d16a9021e04489a3039e266c04680891346022c035806d009201bc023804b03ca24440e7899b0d7a086410e808712dd0876035806d009201bc023804b03ca24443f4808b12fe02244d18027200a542c5dc898684332cf44b98219174a25ba10cc1e500d601b4024806f008e012c48880891346073c4cd86bd073102364bd885d00d601b4024806f008e012c0f289110112268c0e78edb1335022e2e4808913460794035806d009201bc023804b1222542432d81cf13361d2435e808b011a1e1c42e897b004e542c5d2870b11a225ba044c21913362154035806d009201bc023804b03ca3b6c488408783ca021c04485a71326171c4b38983067635e210cc21912f601ac036804900de011c02581e5122202241ef896f043a0c944bf86c313263bcc4b3898301722fba1ccc06b00da0124037804700960794488808b010e0c8c1cc432580d601b4024806f008e012c0f289110dbe4f4c6be8b3f12ce3d944c39207064a25ca10ec96f00d601b4024806f008e012c0f289110b4e2cf44b983230fe207cc10e93d31afa259c5fe8986843b01ac036804900de011c02581e51222169c59e897303e625bc191808b010e25fc361821c87bf08644bd83df0b4e2e921efc21912f60f7c36f88c287bf01ac036804900de011c02581e51222542435b821912f625fc802931e8433) (ReplayFast.packedGroup 6 0x39040a280be893b0ad41ab83b11c524fe424e447b92fe3d4423d89ed12f628bc47f8f0292f711ec4f68a6d14e225fc7a88a7713a6215c4bd8a6f005629cc0388db688f725fc5388a7713a629b44c18a73130e2232215c9d314da10ac36c8a4114a239d423d498793a629b436786b7148210ac537498394da39c44e9497f93a629b43fa842100be00d4348c69113d922a621888a9224d1a5e5178a6d0faa274c34b8a0492f7274c536874f200e260450249778e961fda4bacb4313a5237636c88dd18c525ce7ec8a4087ef0fdc7d3496f8fda3a3a4b5cec701a1259e3f5885710221c5c4398846915300d474942e1856a0b820fcc7ad115207e24b1c32f1b09257e57f884292b71cd442142bd92ea270a126c2bd0499256606480f120b92506675870684671eac4a082330fba21e24abca310fba27924a9c9f30fba29ea4a8c70906e649c24a7c66d0eca1c1a4a4c9d50fba27124a2ca61145a250e4e8897914c9250650387dd13c124f64d886c719ed0176100805c926b032418780aa86e719d4382407b80e201ea0c7c18f02be0dcc0474931a08e12d2496d0430ffd01ee03d8a8c8e33380c0a085f08e2f1c6438b876c92533a5c4ee94bd141d095e1ad81b104ad24465b38a7891ff0d5c82a814291f720043b6488794fa073c540424788ce2c6433f8247110d11c642b83e7165a11c2247c48f148123d630088d98f2e1db2280c3e711b2297c40d850091b3217446c874903e636848b1906e919323244f648d996f2274a43cca791462275443c89ee916b22d423889ea91872dfc34448b59b86196c733467b8cf629e2394c8ff13b5011e0238ab688bb011c394402d805a011c22e489d805a011c8194445808e00b42224893805a011c4c443e1805a0f821fdc02d008e0fea174c04705d11c76023871c825f011c016812e812300b40238090911700b40238fb4910f011c8dd4391805a0e42391c0470e45036e02380da8fb700b43ed4073805a011c039487f808e00b49cf43af808e0eba313c047005a189a43ec02d008e373a096c02d008e04b243dc02d1e4121ce016804718ad002601680470011008e01680470045084e01680470425219e0238f0490c300b479f4821805a011c7b5480f805a011c4494003805a000a400c02d10cd1fde016804715691eb6016804711151e5e023802d110d1e1e016804710e5015602380548f0b011c43f4781808e21f23b6c04710f51d160238edc8e7b1d746ce46a393ae275425189da8d3f3544068468993de28c46a58a808cf727c44eb8aeb151117160d485cd0246203c3c881950ca916262c48ee313a915165408a5d0ed63c7c34243a193ba0e8453f44bf8f46472414c43a1951a4c9c543426f8f2e0a02126c31907420c52125cb2b133210641d041bda726289207ecfd51a4903061178e5a805f1fd407e85c50cf609bc2468ef506aa0274060824b231e1514017864d0a0e52bc25f402f891a027431786890b4206f43e3802e837b0274a5781bc849703f433d87f504de123477a809d0182092c344824d295e0da2126c67b01fa171424685a106aa0932344c7c5295e38fa126c2f11d761f2a125c48d1dea171450f83550a8e06c46e6859d1732455475982ef227a077c7208ceb13220e24356824d17c247041254547836217142a38ed08cf71fd407e826f013a0304442426f84de17141aa86890a8e4a9228fcc9703c5139e8c98068864b02fca2c811e85cb171454e848d12a216843389458852351642cf424d81064c4461c424b91f610da121c3c71ef2095c02741c984da092a0c5cfaf14cd05e63fa8d1f02f2276c4538a7c82ab093453940fd84de03043fa832506aa062c137867b0a8a147c3c28291199e13f428585cb036247c432a806701fa1e7425f8cdd1ed218dc08f81550eb6326473780152245055617282ed0486139c243869f0d46072405f40fd86aa09bc33d8545199e06c42e586550bea03043578155015a047c0ca8ce501fa391228fc355052209bc33d85450362172c32a8ccf0a1617d406083b108761004005852d0f3a1abc28f80ad02ab027439e8155163a297239ecb1d14d519ee2e5918f031606c406083550cf6152c768878516960ad48f2467b8fea0c92144cebf14c1062e2e581b10fea0a240c59487231e316c9528289290e030415b451f856a0bdc08f8ceb23f60e22144c28906aa1fd430b862b0c5a002c148851f182e009c9528d0b144e0ec41ff823b20c1147e1aa862b0c5a002c14880c10fea2094192d2a5056f027415b89d1120a299a15bc09d16022e4c4e786d314b10a462e581b10a962d6c7684289818209bc50887cd05122e4c4e386cd140d0a264298a1084df0f1c1aa828883171514303864e81830304198818b0b960c94508881106aa214c0d887e104de185c1488a0d1da20adc5d8843a856f17d440887cd18650a4606086d30ee609bc30b833106aa062c2e583251422214c0d887e114020a448c783b10786151432b850b09fa43143a187490e8e282450590270cda1c0c35e8f3d091a1ab2148c25710da3de421d8801032e3c2c28f862b1696195a137c18b0b9606c41aa8655290e15148c78ac083170304198818b10a6216450880df1419062e06083311402062c1aa81b10b9609bc76885471136280a137c1b1056a51741488817013a0304198818b06aa1f84506867b0e7a)) (q (ReplayFast.packedGroup 6 0x13c652e80b9097512fe50889c308f628ec195820b149a297478f894d013a2a0449084bf13f200ac549927b121e277c49b828d09e2025c2b08a270b222de4535459198ee026a2b0c5b7007a0cac0cf87ed0b22171409a85608b8b187c68545918e9a384a2b0c5530fee1e5c38e8d5510c202c46cf44f193862844015890f147601dc0848ab301a112fe50889c314ba2a0484489de8977297404e804d165e025a23dca8114ba277c8448ba513f111b6270800a87a72a2478083d288af2e8c76f442ba10a025a210c0711a790fb65ce804c84eb09d457443d38cb63c6a0dcc1b9040d0f460308a80830b3edc886877f030a10ea1d3c0b3017623ea16ec85b145109f653a885b145d084e33a86c2812f025c4c2898714e5025e10980d113a629b43fa8097084229dc13e8a2f05ba41f44f642dd94a2025c539802b14de539c0128a4105ba084c53684bb05660d349fd427d8fea025c2108a7305ba29b4528827d13da40145d28357005623fc6e185a714de290432d8d2a84fb025c539827d085629ba13ec21301a21fd404b842114ee0e6c4e98a6d03ae2944539865b11ba28141a890551632290204bc2dd14da1dcc13e809710ba3474517880314e219741d39005174a0d5c2d385c914a2370c6958a40874f0b74401897514e109f610980d10fd61fb452f8a050b7e09f44f6845714ee2cf41f6838f145d09f63f58a5f0fd229bc3f68a050b3626dc16e89d3200a31b413e8a2f03962f0204bc09705ba29b438d870b14ee200c53840978ee6084c04e8097074e084c3b9809d012e11b41e983d088db1dcc16e89d314da4b0c0a18a2f100625e453843d381fe0f4a1e8c3d114bd0f4e1098773012e03444e985bf200a2e9c5178a051c920a348108e8d00e2447453b43d194da294452082dd04260344484844514ee200c78142dd84260344536890907a20f4c53b82dd29ce2cec80289b70d5e294447f8a5f148211b45398d1d0e361112236ca6d07a20b7452883d311fe29048028a5f29ce26dc4e9802b11ee29ba16ec9ed07a629dc22b8a730426034415189d314da075c3ea83d1071a2c7c16e831f067602b482a8561136d115e10980d116ea29b21e9c3d113a629b43fa8421078e009c34843d1871a084c06889d30fea28bc1e88a0507a6108442e8ff687a7274c51783d1140a0ca410980d10552420c1c68a7707a6215c65f8a730056361453743d1871a0f441f6c213210628bc4e987f508421064146885d0f5226da1e8c213071a0f4c159834d07da0f4412c8e2b13222e9c2df824a87db28bc53b88570426420c4e982b914e632fc1a083a7a9ce26da15cc34d00564cc2109c8a914da25fc53b847b074e27b423682b9145e1a5c42b894714e62afc38482130812101c3ae800b0a8613c425f4213857228bc454897f14ee29b442b83a713da251c5398abf0e121a5c15d846d166211ec2e2897b042601a411a8ebd08ae0fb43de875f0b21084e4bf8a77057228bc42b847b13a629b445483a713da251c5398987157e1c2423686970b8a25ec0128a4103ae24240af9417057e081c94e8353042626da2e2c2bb04aa51341ed815f057d0ae6236838d13a629b41d389ed03ae25fc53b83b3057229cc4c2871b1b8a0c7c19d8323136e281410e83fd232e3ce215cc46d076a45cc1c683a713da11ec4bf8a7713a629b439082b9085e171469a8dbd0db2237414a8207043a281246ec1d70faa0a8419182d68b8b41547268a4113a629b43ae85c5136e50c452842b98e5a15244e98a6d13da075c3d1875d035633f421f835b05711c868b9872d08020ffc212875d0e4111b61d389ed12fe29dc4e98a6d08da260c502869711ba1c246298a6f0db239d460f48dd92fe29dc1d389ed13061a5c23d898911ba0ffc11d8bb2931325fc53b83a713da260c34b846d08f61d743ad8401035629bc21e82831311237623d83a708da25fc53b89ed13061a5c3908283131229bc36c866d11ba2df24c4c3a713da274c4c18a05064611b44c38ce114d91c863d185430a921c84005498388da274c1d389ed08f625fc53b88a911ea28bc42b8335074a2afc384898307ba1024203875d0016150c3d182830835260e15d8dd307060e1411a823b19aa25ec103831d031a1d745b9800a92f71b643ad879e88db0e9c4f6897f14ee22a45368a73128e28bc23688f586a22e041fe8beb239911b64bf8a7714da22a41d389ed14e6251c517846d07ba23d41d38c6291eb06c484d446d92fe29dc1d389ed13a629b45398d1d140a0c8c15084a314de22a423685bf1e5a123e1158b6088db25fc53b83a713da29b45398a051152251c51784a314de297c6b189b71cea06c41ad86dd087639342008d2c874f11ec536897f14ee22a44e98909093a28bc42b846d063e0d641a68a051d021fb4528897b0136297c2478a73168e32fc1d383a90a323b2c47a8d5892f711b41a68a050fda11ec24e8e8106b20c7c4bf8a77145e215c53689d3071a0ee41dd9047197e29cc015848f17a2152453785bf1b22260402484fd0e860a6411d8702891f297c50289d314da00ac012848f14dd1cc61dd87311ffd11b623d82b508da38ac72c8def1a3111b623d849d02ba0eec4bf8a7713a629b417694e7136e416473587750cda29bc69f84a3140a29cc0128809148216fc2368a5e82bb0ad417882ef19d63ba4255935102ba) (ReplayFast.packedGroup 6 0x3c3c1bb8669025e1c3c1e84223826e025c10b81cf174a40141ab85a71b86290c53082231fc602341e98a788447169c10b8a07137229842b58ae483d704dc04b802703d62e9459d900506ae0f1c6e18223200a2cec5d28357042e073c04686e307a7090c21186471cda1eba111c6af0b4e088c51f8f251a56293a111cdb10d5e169c04e81cf00e2034440e82170c36320c612865d0e1621441e993750042088c3bc43d3903a19fc42883f129b507ae06881eb061327a40138a57039e296473889ce83d702740138217039e07ac4de89bf0ef224f47e841eb839e009c0f58a4913ce0a3e48d8a4683d704dc04b809d039e009c10b828f1672322c37181a3135608cc84481eb11d50a3e44c87eb04660a8ca18900084670a3c4f9422584660c245184223903a1bbc37884cf099a089411183d30f0217ec69443d3903a208442886210fed0f462fb84630a66133427b4309a23a0c2451a4233842e08cc514437785464ce2184c1cf146e28a4363870b057b19746aa8a2a846727944d78a2b146250c44e54217839e1734a7381d310120c7c1ad8217057a08cc4ab89cb13ca075c7388a35100600d441342bd8b9a20241ad94e7039e1824062807718b620ec6cd8ac9035a194432b862b0a9908ce0e781d310ba085c69d85cd10120d6c20c80e51b622d0435794e7012e08cc01a8d5b00e21c249138c91094908ce04b885d1b620344734823316f227aa119c7dd11d5085e2e6880906b610640e780e51b62074ca7389d5146227bc42e896b006a01dc53d856b190906de01c81cf010a172440481b701fe539c1ad841903a6085c43c8e2c842f073c02688c90466085c15e89fd1fca28ca15ed265039e21740bd80d1006a356c58682bc842f499402688a91396271c4eb885d280106de01c85c910120c7c042804d1152025c0e780d505f24fbc59e821713b6272c4e289d513ae269c42e87e9139e02e40db42178b9200e406a8b3d27de2024042804d06ee073c06a93ef042e27d40428a8507a229f210bc1cf0612172406a8b3d27de021410b8a83146a29ec4f989530fd221749da83d198a60cae3848d5a8613172406a8b3d27de2024042804d006a0dda10bc5c9167a4fbc0e782170e8e1a3210bc085042e39c453c42178b922cf40e787e91ce228c442e821701a202740bd421790ba172440287470d5e336c6ad40d58b9202140e780d5174a009c15e821707ba53f406883f129b627845038c53138d085e0e780850b92201406a8ba5004e0af43578f63039e02142e4804d11522014404831f01aa2e9401382bd00e21abc18489d9141629ec4f981f303ae314c709877d042d0c262e480d5174a009c18489d5138a25240e78085009a22a49328d6f20ae1fba184c1cf010a17245d28027057a0c247af8a06861317245d28915039e02142e48ba5004e3d7c15eca7913ae114c54240d5810a172440481cf06ba017c88e80d100e2120c06a8a7913ae2a144bc8a8281ab120c93293eb24ca3f3a01cc0d5004a00e20dbc6b10cb613b46d68ecb026a001c0fc403994ba06dc06a83ed012e154c4a6809d1502050c4fc803914221fb415082bd19862a2215ecf2d01a900e60db80d5022a0be406a814313f22a04549893713be00e40db83ed012e12844a6809d259e2a24780817b048f196c27692eb108e212431083fb0f2e36dc14688bd1a1900e60db80d50b862a4c540927b1e5a40149678a8913be4d5c15e81f316f600e20dbc0d5150206dc02686dd0b92091c93d8b3b1cea055c9ab8b64848f06dc03b8a6b0fd6035404e814325bd06de0db8a9301aa2a044ef8937048e17241e982bd967a2842123c0d514ba091c4e18a6b266e16b418487eb0b0611d487681b70dba17240ab9095089a005448142ad9b5a2a22123c0d50b9e3a840dbc30914d649ec51d80970fd603544a688951f22244c4258a11144e1d0c780807107ba0aec7d286dd0cda050c0db90d5090e0f7c5f18b31027a0e120dbc74311be01c20cfc13504d61fda06ac0d529ce067a06ac24701a9067e52e819f012e154c78f8a4d013a270c2db81b71f5a27e20dbc0d5055a00ac5f6832b039606dc64582bc836f035415982ad069a293452e89c30b6e067c04b85531e3e02740db432b81aa29340cf8097069a29744e185b70aa63c7c04e8ed9258d0ab60cf8097149a29744e185b71512035470d90a714d5067e06a819f048f1064a7b419f809a00ac5498a5d1e3e027454089df033e042473f8a8e833f013406a834d0566297478f8a4d013a29ac99b85a9033e06de2118ed91c55067e72680d5069a0acc026802b00ee17349fc890f0cda1dec1008315293e087a06ac19f0b9a067c2d38a11138616fc53580d50856270c50889df065e067c2df8a6b01aa01dc0db419f93be091c5088a4d129a2a0436782ad058e0a8419181d7065601dc0cf8a3b041610a41e8927b112a123c18443d18db2231c0f483d0885302742a243d1864641ca0cfca11033e0ab4191835b1c9a293452e842915010cae156819f01a20f447508a3a855b067c45189f8848f29740cf8f1f114648920cfca1114ba3c7c526809d1502270c2db847b1476082c19584bf1512013404b8553048e0ab44ef803d09ea23840cf8fc30011091e52e8f1f149a16dc278804d012e154c5408a890d6a196c195809d124212ec68d80b70bee23544b181f5048d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c09b812f0fae08420a1c1a3012204bc3eb804d00ee2c9c36c80d10b7e2cfc0a180c70f61068e048812f104a068c102807701a20c6c2df822b0c520ccc928849308ee1872102c0970bf204dc048812f104a25341128677040a356459e89b9192a3012112c5f913de35644fa42058fae20941398676834704dc09787d7104a013404b8d411bbe43842a980b90b6e3c8a09bc419012304dc4378091025e20944a687d7034608148a180d100ee025c14785f90b7e08ac59c86e305e6220c2884205935204bc4f389f513de1c6c4768bed104a25346ac85f9012e01dc0688333088a2262048c137082a04bc102822506ca025c2fc85530ee620944a687d72192083c1248091057a23b44f789e713521c942db8d29075d0af63eb85110dd2068c04982bd199a26aa15ec90d256a117427985708123081404b90c9041e09243848825129a17e43eb8511025e196415e88d30cb6199c4868a43012226e215ecb270db21d6c2df8b7c844b025c2fc8553025e1f5c0688c31042327bc4f38cc113510816097804d00ee2c9c36c8c5101a216fc18f8143018e30546878c6f135233c44f541038db22c9c2df814318a21a943538b7d1e96084400a844f040a01fc71c8d31020619142f742118b7e163c24b919f175a0c44217843510e2194a0a1c66d0eb6231c5fc8c0f1e7a42fc29a4137844a04dc1fc85bf0286025c026835d18a104de1128773042220944a687d719720134932867b1186025c2fc813710690896108882518f62534112807701a20af43f69142857b281c38d8e10844b20944a687d704e508464f78825042231ec38d87d7185601dc3d880d0842327843f684ef13ca04bc4f389ef04221f5c112874310c6173465c804d13e252b44e294e5012e22d42fc847d045603447778f7b08ea435c2d090f728b24c6411d86730e7508964f087ed09de20944a68848842308940978825129a0af4072828b04210af611280c7025e209465c804d1ade4e742398d551185089609783970286025c026807701a2112c1ae8225100d08ce30d8320843328b41818a328287174c0a189e513d626a423889e08287050c82089ae828717e47fd8c95145904be012812f01a220940a1821907da025c15e82a307363d9c42a872903a63e5c4df4219904a050c09780d10fae0af410c88550e524ff467b421981a20c6c5b8412f904a01dc11980250286086409782bd11ce0e6414742bd810a4382147c097116e3afc48c412f84322094119802500ee025c73a81d30dba21546b48303025d086641280252432050c03b80970bf2253410c89f51a9628da10cc7d70bf20862119cd7d046509e61a883fd11ea0c5c18a83b50f7a505c15f8206846720941118077012e17e42e4894d0fae09e4063808521c20a3c59e8c23214208ca147c82521c2031c90c8abf0acd09e60428825044601dc04b85f921c209e46458d4b0acd09e6412822321c201dc3eb8c2324ca08cc26b8855054220941118077012e17e42a9894d0fae128c3a486891c260f747798ce7071a374c75987c30cb21dd424281c28467074c4df8a7d2112276a111cd7d0285085e010801d0af106de9a8810e8323157c1c441639b0a272a0afc66d1aa504de1d283ab13fa272c150832303ae0f82097c7d71221033e82c806302c503164d989b90cb61f8a038c039036e033c0978223026e01c44f3911d148e27344bc8a4280e3217406883e3042e01c44d489e90b6e06444f58551018a2de404b40c5842e26a420a81cf0c1201340628c5b1076366c564815f02ca08cc0068653208a17ba006ce030cda18ac31685e3001908ce20685f10c2e138c572847713c106462df8809042e06cc59c89ef082a073c43189c50dc607744bc89f315c619b44998307018101c60688191223a03145d385bf012e073c038885d1f9e244c4a18eac832344740c88a0b138e25e45034191a23a073c038885d0d3d04de11180cf025e034401c81cf0bca27d488e80c51516025c52c81370b7e2e9c5068191110d04de0e780c5012e01c42f283e3103a04da111c0cf025e00e40db822301a1089604e82c7034623aa111c2a3058e105410b849b0da107ae6e489cc826f43e4533412f807200d402f80cf036e073c09b81eb025e08ca0f5c1cf006a017c9054137839e01c420a8a49148e290c35d91c7139904be01c81b7025e356c3848035039e01c40678217026e221c42e8c9113a904de6ad8709006a027423381371cba26f209bd4311aaa19744ec412f839e2fb2067c039036e073c06780351ab61c240978137145228dc51a8a310d8e0af209bc077076e23d2097cd5b0e1200d402f81cf026e04bc1508232826f28345058a0713fe09e4500412f8fda01dc04b803500be07ac09789f312ba27ba097c05f006a07ac3f68077012e073c0978137051e292209bc217044504be10b8137025e2982111c95d137a50c44ec41eb94a60c245154137946226e4a679070825f1fb40e7803500e210c402f8217167216fc0d986e310123a541ae94fd0b2e0f741ff91b7025d033e01c81b7042e073c068881d044a009c03881eb0446033c2df8c8b0366202460a831f140e068c1f882ff019a2d442cf412f96a2435a067c039036e034411281eb013a00e40db8223026e025c01382171d5a27bc4dc888714862434530856b14f6294c15180b913aa0cec78880cf05b6) (ReplayFast.packedGroup 6 0x292483f8a28824f00ec067866d049103de07a812f17d9033e07a812f17da033c026809701220d342fc80f5025e20946ef803b0f8e19644a687d7041e14441c686750ce60bc49b1938d14f22cac3f484b71875033e02680970bf203d4048812f104a25343eb820f0a22033c1c68357293a2fb404d80f6819f03d409788251bbe35042db804d012e154c048803b0f8e1f5c107838d04ca0bc201dc091007640149fc80f5104a25340678a611d5a26e4093804d00ee0034068828b13aa30d45038e231885049e048900514c24fe407a8a7d025e20943eb8097060629e404b8a610aa24d747918919015a108c96040cf812200ec097900527f203d406780971b8617e49ae87d721921c6c6478a48819f00ec07a8091021200360268077174a4fe41ab800d019e21b40d78641030a0df49ec877a801b0f0c8c783c523ea136c69b87cb001a0dd403f9261099104260488b3b0d5e4fe41ab80f5025e1f5c06383810396238c067c2f705de033c7db403b81ea024409781270b7e03940f28097009a01dc5ca86290aba03442ce8bed0212124c7db8209018e033407a8091025e0e040e58d39063e0d34761803a8413031c3eb8a3120fe29f20f2c5f9012204bc07a812701ca20944a687d7041e1444a4e838d0135049e07a812714ce28b453082190e3606fe8648096824f03d409787d70412074c53e8a4926ba119c093815582aa479a093c0f5041228dc3f58127012204bc026807701a206fc1f181e484130244093834d056603d4097820907ba0c5c0668225012e013403b82191bf206fc9df8bed146a1c6c56d4225825e1f5c84285a916ce290a10cc127012204bc3eb804d00ee03440df80c720fd08263f58b79012e01dc097804d024e02440f281bf9c9a0d340df809f0b9a068a0f2c0f5104a25341458848837f0acc10f877b04022662093c091025e20944a68db1024e06fc2e6835910161abc0f2807701a239a41048225140e23c44ff89c70e360862112c825129a01dc0688e69041236c409786190e361a8451488f9139608662338d59170a3f04301860100ea1a0c31281d511b108265168a0313a20e547de41e5812e17e4412894d1ab20a3a0dfc1271b6220944a681bf012e17e41f281e50c36105c42541bf80ee034409381bf140e1a844fe41bf824e06fc4d78a31025e28a4363871b145a23e403b844501a106fe03b80d1055239a40938d1317fe1c42093c0f503a6049a0c3c9af0b6e28a207bc55326ba22ac10c823314c6140450140f58122539c015812f01ee1f140df85bf174e070c0c380f5010218c465690d683871f148f94187812200ac0df85bf174e061c07b87c7009a025ca73812f104a08240e1807f226a34bc17a41c38b7e05ac2a181c2841316fc5d394e7113e00ac104880916721f1c02682e719d6078c1c4806304a62d2c2058d910f22150c14081c3995a002c0e190f2837f061c07b87c70122539c01581bf044a0d3417181c4844b089415e8804844b04bc048802b29ce013404b935d21921c2407b85f9030e0894339822b0556020c3af82f30f3e1394a1a41bf825e539c9ae802b009a025c2fc81bf0cea0ae4112418781ee0244015804d012e061c33a8249818e43220c3c0f701222e942d3802b009a025c1ab90051b5e2cec3e394e705c641740c340f7812200ac026809729ce03dc1248b3b06ae2e9480285a71b5e061c125d4e700560ae4159824a849303dc04894e7005609242df822b05720acc1a6824b83722cac12582e28457024401585bf0b4e013404b85f90aa6539c09787d7104a432438482ab05e609cc11542f380ce3a8a139c2b50aa6411c60e8ceb134209960568f2284930244015804d012e2e9c124854901ee150c0058171100a0af43eb851521920244a7380c703e239a4048802b24ca20944a68519158a0344048802b04e61d5c13289d714663e1c5044273818e1ba43b987ad0f0e23343ac80910056499402680970bf2154ca73812f104a25343eb820f071a026c8bc93151efe175c32d85b70fb5092607b809100562e9c9328805009a025ca73812f02d64d740c3c273219105ae49380810c6219540c3816b27b903de048802b009a025c2fc8825129a1f5c03f80f70eba144207bc0910056013404b80f706ae2e9414a824911de1e8a124c64b0a92361a07bc07f01060244015804d012e17e4a73812f104a25343eb80f70b7e2e9c1248eb305e6185c86b87390b3d0bce93280911a4a23a2124c07f0106005407a84990b42119428840f780fe020c04894e704920af4159834d16de03dc17142bd825e0244a73935d0056013404b90c9012200ac6d7804d29ce09ca155c091005636bc02694e70b4e09ca147c56b11b509ce04b85f90aa604bc412894d0fae14542ba857112321de433c84670e4e02c405b87c313fe0aac4454249812200ac02680970bf204bc40291810b4e089486487090f3e09b4380422b81a22db45f842258fae4e745ab926a842f1c0486d87a2834706a407381228287002c2a1862f23b102d63eb821703d6075c09b80b9067615e400382d51d9202d41d5888a826f075c3eb821713621de43678caf0af22c6480887270e4a19841d34091825e1f5c41281370286025c2a981a3012208164dc92b501723c8a048c1a30286024409b80970bf204bc6188d4b041e03441c688f520c9068e0a180970bf2)) (q (ReplayFast.packedGroup 6 0x27b457f86110a921cd43ce87a30d5e10cc4e98657067a0af2115c22b15fe18442a487350ca610cc3d1422b8456098c5a787991bd1098e2a490f512be1e6ca16422b818a210ca428b4e8423025c53a8211020e08aa035c23b046a130400584d5209201aa112c5051b2d04de04b8a75020e27b411283dd020e27b404b8a750fc204dc53b912710a6098c1558a730a86152c49c82b9148228146bb832704d235142d7889c84c704dc53b8263012e29d46f1893e84c7025c53a813714ee098c45787a4826f098c08389ed012e29d409b82ab14e61e8c3d280c5169e1abc0d78657057b169c59042ab812e29d4108c859020e084209bc2ab14e6294408389ed012e29d43e9854b026e290215cc3ff1ca90aae04b8a7510b2025c53a8aab14d9098e131809714ea041c4f687d30556152c3cd879913a6162487a935f14ed0aae04b8a7514e6378c6d24263884a025c53a826314e629b41558dfb14ed0aae41f90091079084610889ec84c710b44e98a6d012e29d408389ed0e3e29dc06282630cad0a3e4298d64820f041c119809714ea24fc145c09714ea274c3668a6c84ef1c943c0424998d60c4c725410794ee009c5388a6d04ee02341458a5112e62944124809714ea1b1450287cf005e041c4db428b94ee037c539427794ee09ce0138b25179e096c5dd426596be419c3de8ac684c7169c453423384c608cc5284263812e214c53a4233845607f4124823314d9092e7e087970e45092604b8a750b5616d42dc8a5f148208644db4233812e29d43e68efd13a507f604b8a7503fa28ba115c9ed012e29d4112c33d13a508668c8802e84231f4c48289d28413274c3608a6e840b3bd43b141fd8686274a0f5c7050e020b14293909083cb209403841d3940206fe0068070836b0acc5714187813a47a44194185a8e62f4a0aac825224d04de2da86cb14d9049e2de8126825f06c41a583b107fa10ea093c48d0db631a41b08eb309590426048807082070d242a48543127222ea07ac54b1da203168878c26816f11b438140b587ce25ba048c00d14a6013452880910bfa17fc52a8a2b10ae240440889cf25d625843b680b18fd204d44068796812300346a58a2a8077169c2df8e1c801b1f5c097803b10ae00340638091145228c451a826313950246058803b10aa04bc05b80b50122154492a8a3f180a27ac0158126812302d405b85cd0b4e02c400680c70076215409787d7018a025c2fc809101ea040c5ab8a7d1372281c530802b1e3229e2081c9b11806177c4ff40f58fae279c5ab89ee812302d400680c7007621540978b3f012203d436c90e881232cfc1a880b70b9a02c415980f90122092c04184031ee20b8c2a040f98846179c13b40c5809a03141a88b3f18a21abc5248a7d15b62a2a062c07701a2013407c80c50056292453e8bed03fa2a2a062c9c51352278460a859319e102d605b85cd0162003401d8855025e20944a682c70dfa040c44c87eb016a17e404b804d00ee1b6462880d1167e0c7c06289b92036281a05ac0b1016e1734163812f016a040e2e687c11b860f2c08140c5818a3d82081c551166a3014a7589b4816b226405a8c95137102de00680c7025e20943eb8ba50212025c0818d6f08e643a443780b6820704bc01d8855174a040a084c12f007621545d28108816300ec42a812f0b7e40140588109809a040e59380f4816340142df800d018e00ec42b8855025e02c44f389f513de04245938fb28163025c2fc8553025e40142df800d018e00ec42a88250fae02c407a86d91cea055c08189ab03d6422409b41038aa60812062c65d137a2764a188a46816f154c10288d11aaa2732058c097200a11cc43788d30aa6031405c8f23256a314c0f54091809a341c01d8855025e074c6c6935d00762154097804d2422488c7f08096801b00ec42a812f0fae02440818ba5200a169c058802b0cda292453e800d08ce0552058c103200a2e941ab94e7025e1f5c02680971a0e17e40588a43137229e46028f191942281c05682b32582326c12640b1809a025c08190051a0e04bc5d285a729ce049c47e89b1148a2734601861b0bf21f5c41289611e4615c405680b1016e222c0da92c10641049e02680970bf240145d285a70fae2d5a081c03b29ce215c0978825243228a451881870056119c0268c3f1bb63622048c03b10ae215409780f5012211cc08185cd021221bc5148a3113964b5c51941099d422792081c7d7025e00ec42a80f50122013404b85f90aa6084409788250fae00ec42a80f50122013404b855311a617e442b8205021226c451489cd0676075c617804d0205042623381091a86269a081c29f05460a8408180d08213119c02680970aa632c2081c279135503d659b89f48123024462840cf82322bf2048c03b10aa2094048835b06a2033c4fa89bf14fa28348448728819f02441ad866d025e20943ad86d90d4a11d40678097167222649ae81fe819f1d6c336835100ee040a048c03b10ae04bc90c8a291462272c04883532131024665c835c807704bc04880f50076033c2e683591016042433686e282130244067835900761f1c06381bf009a03de338866f017e2b2a067c03b0f8e03d404880cf0cda19c4093809700ee034407b820906ae3134171830a81ef04bc01d80cf024e025c03b80d10cda03dc07a80c70cb21f5c084867f08ce) (ReplayFast.packedGroup 6 0x1fb400b842114ad00f601e8b29007a273c00b8a5714b240148af403d810a004c0e98a4f0fe601dc00b8a57007a017c015803914b22114223403d947a273c00b8a5713d2294c32e86cf1ce2234452c81c7039e00e200bc071001a294c4e7801300ee00f452a809114b21b2438d866d01361d943b380170152039415a849d145612ac146873081cb005c038800d139e004c03b809114b21b2438d88a9006a074c4f4922d0646251c6e28a2b071a0ae40d58ae1087a0a6c042806716964b42054c071001a00f452a809b0ece1d9400b8a53139e004c03b809114b21b2438d866d1152074c0e480a91a4a27a49168323128e3714515838d05723f1a054c01300ee01c4006803d14aa024411e809b0e86296442a80871d66244c527409b802601dc038800d007a2954048866d14a600d404381d3013608f411a823b04ea3ff435383df0dba089405486ff01de03947598451149e125c294864d0b4e173412840e5802601dc04881c9047601c400689cf14b21b2438d866d1152074c69289e9245a0c8c4a38dc514560e343ba87cb09220dec7e380168153135426c801701ca43cc31885bf1df5026e038800d14a6273c0098077007a29540488a590d9219b40e988a9006a1c04383950d09fe37548888ad10dba1ab451e81e901360c8c4a381d71456095c67a89b2813701c4006807713d20ad41758ee90322115405440918cda1d6c36c8d350d4a0454353403d80e200344e78a530026074c03b8035010e1a2c877803d012228ac01289e910ae0f9c4c094e716f21d0c527809b0b7e07c41dd872d0a9236443d1816b04da029201ec071001a00d48778a53139e004c0e9849d004a27a44378a3d136600f43df411584ea444438340e5a18e127a069c52d0a42193a052c50b09fa1c0a04fc16d07b5004e0f28039001a004c04f80a5022a27a2052c09f014a01dc06980e504fa0aec1a689fa822b00e420a8090813f02940f280390026215c20a807701a603940068087102a19b404f802b0eb60a7436c89e921aa1a9414c8b232222477c37f409f807220540068a59013e06ca052c1e50072004c42b841500ee034c072800d1d5e293c4228087102a02741a980a5022a29640d98a531bd605720d9c00d13d2251c52941159f521b642d38bf908ea37d2052c35303ca00e4009885700ee034c072827d001a293c04388150576417407394610ce61f2c22a80a50eba0a7437f81e30e121cb455f8f9913d1029601c800d14aa215c7b9401380ee034c0f28039001a0aec515827900ee034c072827d03ca00e40068a2b06a22e040529461057619cc3e5845519b20ff41328c511b1e470472686ff2a1a004c81140a583ca00e40068a2b06a22e0410e83fd00ee034c072827d057634cc15f838b040e2b8c62880a50392414488540e581a6079401c800d00ee0aec0728a2b06a20ff4649830704ca06cc6a98ae304d103960f28039001a10542df828724ba079401c84150b7e0a1c15d800d01a6045411180e514b2273c1a6836d051a2b8c33680971cd6294c675871b0e61045620a89e90212166c08a81b315c5034e0f28039001a273c06982ab051610542df828704c2045492e4287801a2c9c5d3809113d109860068a3d14ae296413082868517079401c80d3001a0a2a183c039001a04546be925c8557003442b828b991628aa069c1e50072003403b80871b86293c069885710aa28ac52c8b3f167a239c36c85a7147a3f8c52a40d380ee079401c800d1d5e293c4228a5701a627a4155844714b1034e03b808703ca00e400688450516293c52b80d3122e2962069c077010e079401c800d004a106451e89b329c2421403b8087007217fc0068901019a034c183858d1cad0c1e40a8967157d0aae0128a3d14ae00ac8c08a55299620e2145c815013a144213ecd191ef909a67bd867312b106460c883828467034451242119bca1c143808c1d0a4e11ba09ec6751949045e07581171d6636548d88c6a822f03ac15d8edf0b4a124c8d881fb063a365408b8935027a3782104c2011c563acc5b480be83fb0a9c0014155869248ca09bceb3047a388204bc2b30cda0bac7598201047a08bc2374087826e021c04b827d14ea29443e8828b172504de04381fc820f0d3c15d8aac810f021c1088a72810f04dc134830314ee0aac2fa81550466025c53a810713da1f4c429808704122e4a181c78d0f1e1cd45a78aff0c2606bc21e865305e709fc173c1970a5a002a155c09714ea214c0aa82690e12025c53a810713da1f4c4184209826e025c53a81ab0ec60822134c137020e27b404b8a7504d229044e9833d055629dc17386c114de29443b181ab10a60bcca43869b15510bce04b8a75055629dc09b885302aa1d0c3f08ba285cf0aac53b809714ea041c4f6935f13a50aae08389ed04d229044e9854b0556210c667838d076e26dc50d90b714a10aae04b8a75020e27b41348a4113a60cf42a58137184e29441e482970f4e1abc59085b90b5626dc52f81b1290e0aac21e42c5832e104a15ece0512bd0aae13f84d084d3041c4f6809714ea274c528833d166504de53689d3026e29dc08389ed012e1c7c53a426390a62e3209bca6d026e0844539822b04d20aac13186430f3210f2155c269042229cc09b809714ea03144218b4f035e10ec32b831f0b4e229c4e94269842229cc04b8a75020e))) (q (q (ReplayFast.packedGroup 6 0x3477341cd801a387a0e5c00d24d9071e00692a4837f003486041bb801a447a0d9c00d254106760068aa6833700349514191801a4c8a0bbc00d211505b6006925e82d7003488b4169801a3efa0aec00d1f71056e0068e3a82af00341b1412b801a2772094c00d123904560068a38821300345464101801a283a07cc00d152103de0068a9481cb003452540d5801a29a2068c00d14b5033e00689f6816f00344e040af801a2a1a055c00d14fd027e00686e6813700343724085801a2a6a03bc51318be0ce44f74071954a2212035c0cf0d490136094876c808b0034507890b14d100ee2ee800d261500e600693231a890096006928f1529003e91a800f224d005e380806b0dfd003e933800f027e00e41618141047a19d400b8707181204f437b84e1057250fc20840179022003c0129267027e1d7489280450072050433a82c302761edc00b803b009a1c2437985eb1e8a14b43d084a903962b32026c675201e05dc034800b28c63a0a01dc03b008b00344088a94807700342ae801724ce003c09f875d224a4a943628811251d00e6408800f004a005401d401790222a02007c00f24ce0b0c00b8389021e08d470191f515d9005e408800d009a445c01c9267002e0ee482383bb09b6084c022404d8072499c1d9917309b62c3c02240178072499c161804d057e01c47018017015605a46f9946b06e2102405b4017801a499c01c8071057e2a54a30803701e2270c0058a6b278e16cc00b4071961e505c270943e809b28ec4fc838d0072499c16187ab041628440388077042605b41d19267282e19d4909857b009a17b203bd26705861ecc7019039015501c600681691be651ac1b887010cda13ea01cc00d24ce0b0c3dd87ab0072136c27086f90df61bcc1c5838924c60ae43b882f3071a411c00584090f1601342f6816d013e12e403880ab015a204416c89f880e3499c0ad8811001a07a43c587bb14762354508404d801a1e2c88b855d1022171a01cd267007217cc2f78e03047a0dcc789810e8073499c1618039163601168fa8718807308d475e838904fe097438287c505ce17ca007d26709c6158c3bf85f123ea43c42968673046a4d2c12e838715c209fc0074025a4ce04ec2f08025028219cc01c8d9d240100e60069267004a050433985e1027e1eac54a875d1526177401c800f04fe4e0c2858f1329222a846d282bb28a900e60069267004a050454a813f0eba177454086730bc204ec3db87ab0a56301c22d850700d231949a540258bc2499c09f813b058208f433a8b0f06e61d742858f13152601a4a488a8104b6056c0f48ba915e60ab200bc04d24ce005c0a085e1161d005e3059267002e08f433a84ae802f380c00b800d007228ec01292a524ce1eac54a800b057e2312012c00d24ce013416180711b7a2f440a08025001608ec6c1947f008a09c43cf4071a4ce05b40b084b5021e0094005404da4ce19cc2718071027604fc39e800d009901c63bf926700e243c48fa4071a3ea503c5d0823504ba09fc1c3404da54a341201dc00d24ce050409d8a9505f62f4495285dd2472499c0a084e3001a2a549e894948073499c01c803b1c064f1c2f882b909b6138c16192ec8077297470192670076013400b82b8809b003493382c3009a380c54a8ac707164bb44fc823b09fa05342f989c3185a518403b8a6a8077499c33984e30efe01c40ca82b9010a003a01cc03b007202b42fa87b90f5615d452e40399c06499c01c803b24ce19cc271877f00e20ae4a07808584764e0c285920c80ef265450840718c561dfa026c00d24ce445c8fa802505723af201dc00d1c06499c3d58a950be2136c27182c315da45cc8238a3b222e18fc4fc4039858602aa012d235224e380c00bc4e10c5617ca009c00d1e5628e45848a3a801b005c01c801301a201c480293f9001a3abc4d989cf004a074c9ba82a91bae5232012c039002e4fe48028077007201c40068017174a00940268a550076021a01cc01710de06fc00980d100e227a45bb8a52804b00940df8a3c804b0094042809b0dbe079401c409b8dba021600b85c902ad00960428017004a00e47a480d4807300e4006925c8123018c061866480ef03e48c0405f8f8e03da01ec19b083d00ae095836a802f01c40068017013628aa00bc01301a201c40068a2b139e005c4f48109274629640158cb9136500ae038800d0026034451589cf002e27a49d18a59004a28f41f18395066a106c142841d054604244808817033a2ca47578a4f0a3239f473985b10f5a0734057810107e6000a00bc071001a273c00980d114560e541f194e713660d0401e8071001a273c515801729ce26cc1a085bf002603441f1802b050e29549329496802f01c400689cf1456005c194834103a610644d9401780e200344e7801301a228ac1ca83e3002e00ac01e401780e200345158a4f002603441f1804d002d00f665f8a58802f2de40434013812201c43ec800d007a004c0e982a100be481c00b843100ee370c92987c281230244038800d145601c4006886f1d8227a2054c1bb04810246048809b90ae01c2048c0710026074c1f3800d007a005c99640758fe2333202fc03d002e004c0e98071167200343578a571f16295201ec1bf00e2004c0e9803d14560f9c42b87ed00ee017c36c8b39108a01d202fc01303a600f451583e710ae) (ReplayFast.packedGroup 6 0x18408a402b8e1220ec1b787090bea00ac2a18213070e309c3088613013a03442a980bd0ec20de43d180ab04ae039412a8253025604b40b8cadf01a904b6068808309a237fc24a8ad907923acc18886d70b4a02dc82c830f28620bdc06740bd84260e1c0688553013a309c0848819015e06fc3318f59046602f41e68d6d019d02f6384883d0425026e7ac8232809b20643c9402b805618ec30b809b022a0424384804d072e1344318881f0426309c14987a30e861d8c0df812c809b04241b7809b022a00ac30b809d017a207c0c180d101aa154431d85f50e1206cc1e98171032e01341388ae71eb208cc1f182a305620abc06786b910a206443a187530ea21e7402386db1f2a0392026c109103e027404d8115009a03da05ec5f5070e08ac0d980bc8307027401586170bea026c08a836f1b5e060c1c380bd0455060e0848daf0c2e026c08a881f0532084c096cf590f2608ca031c06700c60f4205ec0f710ae434411982bb04163af409f800b045a0a4c13287430532080c140404d90ae1fac094861b009a0ea438b826b06b9013642b8d028057034409680d50aa202742fa809b022a04240948213015609c41c387130e2a06cc40f861b15ce3d6411983e305460ac415788510dd61d4c3a880bd06d600ac02640bd8aa20e4c174878500421fdc4478579030602f2096c0d1013a026c08a836f021204a4384821301560e1c30887130e2a207c1e18259037e3d6406f8233019e0f8c151812c855303941308d1a84b303441c38553184e02742fa812704ae4c4c15480c904b2466c130857084b31f14759883d040209649d842a9802a19bc2498eb308b103162d184510931026e068809b0e1203144218212818b026c1098b9f0426309c14b83870aa60dbc2fa809b013a031421e8c5d088224e4067834f0a8602dc32a80b91f3908ae1c0838b00d1026e1e383b7018a1c241098aff057a15240d581b1055210cc326822b0f4e16f43b1809a876f031438483b70a860f1c0e686530426521c154843315fe2ef411592050a4e14321e3c84f04250ede06883b7019e0f1c10943b781aa03141b783b7046645cc1ec80b7299e11121ecc549020e06c45f380af0ca603943498380876f0b1c1c6836f127203141b282a3088e0edc05b81b1069e3ce47eb829700160f640738e070331111e1c68aff0a92184432981b1016e0ede7cb812a818b0dbc0848709042602ac138881901be0344067844701aa06cc2a880c5076e3d8411940c59086309c31e863b018a0a5c29689390879111e2688403052a3b4c87e8842888b1c249498212887304fc1cd81ab076a0db413444358a860e643294431827e0e6c1c287c907690dbe1f6836f018e3d6407b442f875a02ec7f7436f86de084a216c963016d10ae2278f8886df10ac0de929101a20274384827103962c44208412d8aa63c543e1866b0dda04b41b7442b8856033c0958233022a0e3c0808639015510ae10980df07d910a680d8232884f073c107442386e20eea210c1cb03a634f205ac1e90169107682d810887672de406a43a387660e8a20ccd210465097e1fe8383043a355c21c8dd904bd0e8e1d1806881533ba425a80a8882f01fc054802c85eb0ef48318b8326a233ac17a43a1a86204aa172c6db05c90dee1d0837b0015104e159834b0413051c13d8d4901d636641044411907a20ec1d18afe881b19c49a443fb82ba04aa015c8190dd600ac43943f9837a1f0a1f9c47f1d990fb608480f90e1602aa1f3c34b00bd0f9606393ec87c31e5c38e43df913627aa194ca9f02020ca409543db8ce2080434a427b9a9209ec0a3419b8aa6066a172cf3705c9005e09e8016834b0d2c0d243d38ba618da1e8c5d30c2900462e980108797174c72041498ba605220a2c5d302890f262e984ea8787174c27440878be2021a1ddc5eb010d0ed62f680868283050404341398272021a1d9c60f010d04ee09d8086827f04fc04343a78bd2021a1d1c60d010d0e8631a8086873718b404343998c56021a1cbc629010d0e2e3058086870f182404343818c0e021a1bec4e1010d0dee319808686ef134c043437589c6021a1b9c4db010d0dc6701808686db157404343638cde005424989028093140c024419f9036067a1aec81911250d6e3f484ec86b31fac343419b83363c8a1abc1cb1f410d4e78388128163206c05840338db600ca02dc34f00b50d460e58ac4869b2bdc06843398fda399a19ac1cb1b65007600e83a6864f0d2c479402d9cc212aa000c00100590c8e3f4851c826b206c09a432190ba3b2a18dc66d15e90086010888a862745b406a41079272041a188c66f239d030633680c086170aec2374309869215020b3cf1302cd0c1e3b08bb4845f19b411740fb8cda03ea17dc1271f550b7616e80e485e71af408042eb9cf603e2173cc6702290b069a280ae857f525407b42ada51a0422155cad701ed0aa60c484268087010c095429b8bde021a0c3c5f3010d01de7838076801b00340c34299801a3d6a145c00d12510a1e00687b4837b00340de4047801a011a142c00d172109f600692c484f300341d04271801a3e0a136c00d0a7109a600685d084cb00345824261801a16ea04cc00d0131095e0068c4a84a300345514241801a1b82111c00d0ab5084e00685da8417003497b41f1801a4f820f2c00d2975074e0068e5e839f)) (q (ReplayFast.packedGroup 6 0xe1c3ca802d028a02fc237407984fa01cc14389451136294c5b189ce807f22f401f407394b2299c02ec2871135005e1198387067a11dc3fc838d079e0f341b9912301b20e6c62a829b020242a40c78d94800b11f406880f901ca0454094847304fa2fb4055805d000a0f740e983eb07c60fa411982bb1c02309c25284a31036005c0df80af0e92208c38480730b4e0984075845703860c740e08eb280e7154c40d8bc91a36187c2fd83e0800b017423e80ab01a2094407c811508e609f404e8005037e02bc3a480731a4208cc6ae801080e71d248b54011870e0db424c84a5072e0ed42258375077e08d409f800b02820b0c1c1827f26dd001623e80ab01a2045403980050466033c1c782a320f204aa002c07300ba11cc03c80c10b4e0984050883d000a0f3c1e6861101960044209840a819718bc3b284d50a7637fa050c0790e662b2461383cf152e030c0d6816f1c9a027c1b1811d031a052405040c180e6017423e80d104a203e408a847304fa030406581b51d6608046a480b701fa0e34002861102560a34129841a81fb3acc4208c270c26077c3f240cb80f208cc068809d037a04040658841071a126c07e4011822e1d9c268800b06de06a40748eb30022066208bc66d0e02118c1128f3d1f6e1ab43e58465035202f207ec96d0cda3032065c55320d50306239805d00e619b423e87331592309c06581b51d66080404f822f0d521a9c1b085950b1603040d3864e81971c24119866d17da03e408a81cb0202027c095844d20421d0c55d86a680f30e1c1b68499072e12ac8ad83b506ea04e4564407388e619b402e847d015603441288bed01f2045413e809d095201ac0678017020201cc13080791b06027c095836305220a34161823d046e0e3410840798e1232bc09540178cda0aec04b807902ae360c09e801709a23acc1c2811722de0f040658463170d025e203820b0eca1254124822e80e7033c2a9881b0396040414582a10f860a8432f86610aa615dc0398245003901ae33682b5077a025c69280fd1d6608f473c405d88fa02ac07c80e5022a11cc13e80d500ba0f740e983e304661164336812d00f2244c3a186ff013e01aa03cc66d05762b245678dd3070a0e0c09980790dea08ec005849102d1017623e80e501aa02ac07c845908fa035413e8b7908fa027413e84730366035424e816d01f2035424e82330cda045402e83cf079a09543a18fce80bb027407c80d117da094405580d5093a126c23b8709013e12b40da805d06e112b61198fc1170a0404226867f0cc2197c06b8ec2893b2de4096c66d070e04b424e839b073238f412a800b078204ec11d84b50e0e0dd416144ab870e12641b987f889530e5c0964097877a025a252cc27072e0db424c83b506e604ec03441578eca084c4cb815689470aec1de82f5152e4d5224ec7670eca127424fc39b001504b61c3866d093a38f4096449d8ece1d94005813f05360dcc379917081fb349407e8eb3109a08f46b9449b903a3c5a01fc71d007d01ce2a984691f8500fe01f80730f110e4e3128b471f223c5a12acac9072504b61c3825506e60dd48b78069025a04ec0874255961e095223bc387108111ce23e80e501f211dc08a827d00f611cc07c4499872e0e1c247c36d077511f623e827d013a123c5148b6b1399123e691809d14562dac4e74483828e0bd223fc343139d11f613e8a59098a292223dd22914b111de36a812a88e700ac648812a88e3137c03e446fa7b24d44753412d86e204b20fec2a503f911b650e897d139110362ce859f09261034a2c44638ce6136437f43d987b204fc3ae445d8ab2458222cc91f015d11564e289f113e638d44f04453a07604220f5c28b0a2507060e081ea84632b644a7402d84622b4c01683ca88a33e447938846828b0054753814500fe37f4016444f92f204aa226c329154a04521e1c8531a3e27e419f89c2849b0804126429381a2154c83642598202072c8698232809f00ac67f404d8dd200ac068804f015e02ac02686db025605c667f80e4809b1ba4227804f015e0e1c0688553184e1cdc04e86110bea013431d854b0a86039412b83c304b205c2026c6e9089e1134119804f015e309c39b8611070e1e9c3ce82970e861d8408a83c3009a0a4c2688258809b03540d9804c889f11340de81cb070e03442a9809d10321ba413887c2889b309c39b8d5a809f1fa4331838701a2154c04e88190f86309c39b8f59184e08cc151804f019d097641d883f04ba0eec1da8af92961112e1be83ba888f00ac08480e5015633fc06844458cea2ac221ec3810456463c14b872f0c921102211c3730e090fb61d8833d1b060ae4005813f19dd0f6609d83d31b7a05021e9c3750ce61bfa1c4c7c70ce605041c443c98b8204f46c18eb306dd0f1e2e0836e852317042688eb305d20a421dbc74d12ed0cf6336876506790e4e37f837300d10dbe268856e86d717e421a40fb84ae19fa06cc00b047203ea06bc0d901ae011a1b0c5050a990d7667d8232867b0df437f431780d204ec1da431184560dc4187c37d07320eea174c5c106c10af61b983ba85030b1c19e804284d73334080404d8c360132132c09d0bf615c212ac387084500ae01583ec84a70d0419d81150f5e033a109ceb129da0c5a0c1c29927a904b60a083b4805700ac10940bd8c62162c32740618256) (ReplayFast.packedGroup 6 0x1f845808f25267a1f0a05aca1702e6293a050c3870142037c74c80b5139628c417388a6816b3d6406580df1d32216c06c80b5242a311a06cc85b13de27ac4e286cd1135032e06f8a53142e235c4f440b596022982036c97d139d00a600281cb0052074c036810101be033c15080d1013a02ac06580af0cb63d64119849b016a154c7b040b58202037c06782a1016a0792065c0df019e1cac08a875b0cda00fc3808233093608841c7836680db00a41388109103203440e58005013a00f40de80cb01aa2c4403640cb837a20646384029800a00a406f828b019627f451989e505423d6473481628197001401480df10b60a2c0334029800a00a4039c72b0eb619b438088ad049e200a014c073007a39a401489fd1416282442d905a805301cc01480b5007a4a4473481cb002e0a2c06588f9145628d45188a1313ca28cc3a786b3172e21447aa8b0b03ee3c3c30f862111b1032e60a828b252239a42be81cb013a216c1a68b9310d201ac2368895071e187c31082d906a202cc40740b5870e02861b6839704b901ce01e8e690052072c0398004812316d4365407381be0a2c03982fb140e28044f08d6b13fd01ce145807310b617545158a3113ca35d45cb8a2903d21b6c24685230d5218c48aa407385164a4404e8b930a261abc2d38c1505162d8417e83510f8a2d62036c0df070e0db41cb8499076a01b421592e680db366c4ad406ba20e27ba033c09d110900fe336875b0e56360c14e8c27108645bc2a48216805300a442d8a3105ce27f445289ca805300a4002803d1cd200fc5bc80538626298201fc3870936152c41f883b169e05943298617066900f67ac8004806b04fc1cd83b48053027426f80170516144c26f82dd0516072c42d8a3111ca279200bc0df000900462268b92800b001413e806d002e00d408a80f9002200a401f81bf015e1d241fd80cf007a1062014c011006a0ca408a4011806a03e408a800500da005c13e8029007e06fc0578749083202ac01f80af0cb6034407c8287094202741b280111036154c01e80cf0f86206c3a482f9048e0be46d682a5103604d4406832103f100f615d803f0b7a0ef407e80530416313c3178aaf0b3a03ac1868eb3036e0bc2014c03501f20454002801700da09f40e98101007a08cc0148ef7015d00a624d81cb109208cc08081cb0e862aec014403d806a04040e981cb01f20014036801704fa004440d8849022a1d0c3a480af00d600a405a80ce806b00140368017050e09f401a831f007a28ac74c8aa5007e2a642dc89af01d602446a48327038a2b240e0403d806a00f4002801700da09f41a180671d3200fc4eb87e10e9201cc69089c880e7004440d8b0701f9019e194803480bb0db41cb859c807f00fc02e876709a100a6246802880bb00fc5ed8b98807f19b401f405381fa014c20384d080a703f4204840700162abc29f848901d614bc1ea8240807f12346358f751d66134455e403d946e2e2c01ac28704fa3112008c4a50e66004200bc1b3006a017408a80f904663f3c02e80d5006a06cc03680f90e9202bc3368743022a08cc1f1827d16f20e1c00b83fb019e019c1e78329152e04ac1a080b6802f03e43a6874b04fa04541c98797114208cc7c8861707c62de43a48743015601b401e8101002e1ddc20f81511d16068201ec38700da02bc33680f9022a001413e809d02da04ac0da828d06e231ac10086a702b612c401e864e802f03e43a6874b04fa04541c98797114208cc1f18b79070e0edc7c88749015e19b43a180d102520014250809d00a60a340b68067002e052c384803f1abe107c0a985ad0341014e080823307c604a402985811d85014e4408551029e1c741c8805308d219fc2bb86830cc2218405981da80bb09f40398a5300ba2982039c27d00e6028451b407384fa01cc533917d155501ce143827d1112226c03940679592095403387f880e711fc5554035806a01b6002806d00e60364065411186da2af206cc27d01b20a1ca3740d98fc209f408b929101b23c9c51a8a370fc20d4481d83dd028e061455540d9a522036408887470fc234841a8903b07ba051c1a240d98fc2288c690837f091a1d0c51187e12522114430b8abd17323acc0668b1318d60d0c63c8a0c80e706cc036827d00e6045403d841880e706cc036827d00e60364362811794623ca42bf40d9813a2e4c054d3d7068648c2036c06d04fa0a1c111946f022a03040844079803a0b6a036c32b000a01e405481bf06fe01b413e80d9021240ec1ee80fd03a5036606c8a7b02231f840bb40d98fc240ec40c83dd20c603f41108925283102a61de82b51ab636ac054901305de11bc0888ef5155e3cd4a0f8eb28153356c6d583bd056a02a412d84171fe212641e581e280db0cac53e8a8b0cba28dc07c8079000a027406c80850ed20dfc542806d141a03f4203840911722fec268800b099611d429f852e81fb0ad424140d99ab60a1c545881900f2001413e8dab01b229f4545865d1a1203e206cc3bd056a404c177846f02220d2c5cc861706ad01e603c80cb04fa027406c8a6714c21b1494440d984fa11ec06c922914a5036613e86c528dd032e08a810901f2030622780aa80e709f40394079877a0ad40d9827d00f203e422983dd03a6418c17a8ceb264101e613e8079146e28c4050c2e725fd00b61de82b5184e)))) (q (q (q (ReplayFast.packedGroup 6 0xa6002827101a2035405b80b9015603dc0c8920921da04ac19d82df01ca1b6c2a5804d0f4a1e7414b829517761cfc01485090466130c15d83fd0016159401e404d83221d8c20281ab119e0e6c134810b045500f609f84391d7a08aa016c0051502229c4ef400f801e032c0028191005a2a0414789d4805b00140c888a704c6277a007c19113de032c45389c48013003c002c009005a001408b81ca805b00b400481cb0fc200f405b81b3000a32ec5618e4d169236e464f403d80121f8406880090fc2033c0958c1b015500b60df8008804f0004842401785022c82004c0270012447407e8109103e09c404e801701a2154c1fc8009004e00b404e8005223a0a1c138802b01563404046402d81be0022013c00901be00b2004c005004e002401680ab019e053c0954009800a009c00480ab04e2042401580d1019e04ac002804d007a0cec05b878300e500f6084812b000a013404d802983ae0a8c7788c2f01ca1e0c05b4009826a206c004802913aa27644e289cf0cba04e2014c00905f20a2c01489ef14f6294c01e8f591439010e15c800b035610ea01ec3f11c6a29e401e80430b123d5c52140438b96010a01ed0ed137232dc35785890a96358c2638a6080533d640028f07001200a40d882f90516206c01e8a2107e2229c2d382ad290e03d430b80ec807b0be460a8005005206c4145803d03ae04cc50b8e3514aa229c2d380431c9a3b0c02c82da808700140d887830a961b6c07a8c2706063d7201ec2f9051627a44f1845507e222945cb85b50b5607a44f389eb040a00f2014c0431eb200a2021ca5703ce27ca014c2f9182a43b4145802902664dd44d98e351ede055c52a8a4f0a961b6c263402993d226a42dc88a480133c1c0028153036200244ea89c70086273c1a78c0b0f0602444e64009800a054c0d8800913de281c5298281069e302c3c18b33148500267ac800502a606c4783800914ae27cc5058281069e302c3c18091148d0026366800502a606c47838165063e0a2c1408fd7181627a44f1815b0f06154c4f3846704ca257423380050f0606c414f82af0562336400585430ca6149432e800500522c2c34280b50012257c22190a282cb00140d888a70b4e056c0b28a01069e3f5c60587830ca2134426f4165826616d42d58c150546285499e8163869e151a0adc005036227844f4834f0b6a302c3c189e682a7206c0a989d513b227144e7865d0aa6407c7ac909c82a7032c783815314f6295c4de86cd1245054e7ac80cb1e0e054c4d989a9137226b4151813282a7032c8768f0702b627bc52985530b7202e40a98cb70b120bec53081ff08ea31d400c415b819643b43668157114e169c0c885b905f627a49168a550cba2fec93a847508b6232a0abc0cb04c2229a0a7c14f01f105460a8810882a7410c3fe406d80da294a099c1d70d9a19740998b2082a302bc3318292829f39c4084414b9fda02da0a4c27101f703ec0554145867e30f209ec1ab080a10fa09ac135000904e62a98c7c826b104439b8b4f07462fca096c9390425047613d81b91a91036649c8aac81430dd40c3406f88960ed409f800a807f29642da8a48805b02740168005014200fc0d8834f197603ac7268aaf12723ce430291da807f00fc01680a1000a04744278613025a03641fe82bb00dd04b600290bb0692026425e411d807e0bac42c802d050e04740658b92823b001485d808d0692090c3d78e6d035e4f6206cc0cb05d621643f08e4f01b216e40bd89a8814300fc00287e10322062c0d8834f10b2090c4588e4f0b5602844f540cba8be010a016c09d005a04b404280cb0516369453e8a0d15162a1486689da819704b40428005019604747448da4825b02740168287007e04b41458da505160a1c53e8a0d1516276c52c89f50cba075c15081339ca22d12096c005013204761aa81b10485036642c87e10339032e5068a8b150a38d44ed403f805a0a1c01f8a7d10b22a6201fc09d01b200fc0658005022f09cc046403f813a00fc42c81eb007e216400b8c4d007e216497f4017800a005c83840cb93ea0a0406540fd800a0e1c5e740d990b240f2065c09d02f100b60138004802f184c0028027005a005a01fc03f14f902860bd8a188113074416b40778b12347a039c3d701c901867ec80e4807f283445289da807b1b6c24686aa8053197438a8c7e802f0ef441e4005807a005c1198017000a02ac06f8061019d005e002801701be00fc0148073007a01dc5188a331426279474c865b0d660a8c4e581d701122d1203bc00500e6037c0504073800a01cc00b4029800a037c0658029000a032c06f809d00ed032e002801701be027434c8e99169900fe06f809d1456216c74c8a53007e3b8452a403f94a6037c4f48a2b007e235c50b40b58e122d3c33f814b0041005e0028773002e00f405a88f9145628d45188a3314261acc06f89e51d323d5c5858f551e1e2c843c085b910ee22cc00d89cb03ae086a03bc85b00ed02d600280df002e028642d835280ef144c03b82c0805328c45198e991879005e0148005002e049c05080b5145628c44f28e991ad628a205ac127013a216c2c49288814300a40028017024e3d6404e85890826061404c8d1e802f00140508f592522005c05a8a2b146a28c44f28a130aa61974151901e816b02847ac809d016a3a642a9885b2522) (ReplayFast.packedGroup 6 0x3dc045800501ee196c5ee80cf00a204a402081cf00ea155c2aa87850112000a03ac0091985014600480928083001400484a10cb603dc094835b00ea2f743c088770fee05d40bf810102c602dc05c8c2f021a075c0204023800a482405580cf008e03dc3e082a1054a0a9c080805102d6058c05b80b90aee4df4010802307560b52028c005019e02ac07b805101171c9c1d581d91b89014600280ab2412033c0238005241202ac0678051022a03dc6a585f50bf200a2028c00500120a8408082a7054a1f0407b8163016e02e42bb80930041011e00280af01ee03542a8804702d60144045842f10fe1c9c02ac08b10fe01544158088811702cc7a7882d271d015643f8021105215c2028c00501ee04a415282a700aa11840fe808b00a20236393887e811711a42308785003a414a023c00901aa15440df80af0cb63d341ac807503ca154409482a1054a0a9c43380470b0e118477580da80eb002413340558aa23bac05b87830bea3622025c0550eda22fc400853708be11e42534017802e294c0078a5500960014359893f14b9012e14089e8803704ec5e883d8802f005c007801b208600140468a8080530e5c77240178036003c014801710a60014904800f003600a4347808a802f00143478a4d0b6a005a014c00f20860014904800f003600a40258075011b0a0449f4075800a0024544865b011a05aca438163072e28442a98074811b1acc045c2811725012e002801b0502003c904808b127e1acc53185ab0095022e00d8281000a003c54482bf187900a600d800f0052214c04586b31375022e065893e8053001401489c280d716f42a58ee50cae17642684029800a16e40a28a888037001400789f900d6214c00d8e4313cd006e002800f00d6006c4fc8029051624fa014c00500d627e401481631d3224fa03cc853204d00a600289a90b7227e4429806b2471006e00289f910a60f7a007c02901a2033c007801b00ee095c045828b00ee022c08080050156482403b80e50256075c77886cf000a197c33080f70542041c0eb8caf0e4a01e2045c0050012170407b80eb1c9a024465d85f902d633a408a401b8052034406780ab001e03542a8801b01160a2c080808d000a040406880d50b52039407b812b016a122c17340b5800a04ac3ad866d0a961b6c07b878300b2370469a879d052a0f4478981611c5e08cc0879018811b001407b82710671022e002802901a2035400d85a901ca1b6c07b800f011619b43ad809b17f243542438be3019233640b58426811700140048029019e02ac007812b01ee482401580f51c5e08cc04681cf0019006e002802901a20354067800f2412037c00d8257016a0a2c08082a10256001412b80e501a2154405580f70d9e0b7c07f86610cbe041c045801c820f1c9c65740ff800a039405586cf01a2154407b92091a36331c41780fa816b00143ad80d50aa203dc07f8ed9016903fe002800901ee05ac08a8abf19d21c242fc802c816b39342a881b1069e3f5c08d80e7001615c42fa836a8037001406f802901aa033c055800f241202d4145812b000a040406a80d101ee04a400d848b0229006e0eb82a10db612843ad80ff0f0601646e085f51e9e0a0c07e887b10ea006c10a8c4103fd03f6004919881bf001401480cf0156003c904802b04e2037c14580f501ca04ac36780fa81eb001400480f7025605743c1808d0bea0d7206fc005005209c401580d1019e02ac007920901be03b6223812a81bf002406a8551036609ac00280f7025638bc119808d022a05ac0028009157e03da046c783069e041c1fe816706f100a601489e9000a023205ac75b0cda026c26e8e76805b0cf41e98497019231ac016409b8eb619b436d8e77118e121c10080c9005b0dc45714029800a003c014802d0b6a026c03b8a4d1486214c90a89cc813700142d582bf14c2214c90a89d0805b00a4140802c81230e5c1b6859e805b351c0148281005900a600780290b5616d44f589e700ef3bd436d82e50ec60cb2014c00513f2214c4f788651389003e01480d1019e02dc007810101564224095400f805202dc068800f024e039406783a1015500a600280770052023652e885314a601ce90a89ce8053001403b8029150226e4429814c805300140078073177e0984014828b2412023442981ea811b00145df9209011901ce0028029051648240488a8100e626e2048c005001201dc014828b001e482404880c70136169c130848d00ba214c614409b800a0a2c0489209009502460048005241228443b582a1203e153c2a98397157a02360488a4c80ef0014014828b241227e44f489a900e7214c2dc8512809b0e5c0884029801e049c1308005024e48240658076801f003c14580290156033c06880b7020204ac150902e80530014007828b03224824014804b150100a60028029001e0a2c0c892090096013202cc75b0cda1b6c2a58dc11a6a303c14a8069045606bca428435093d01360c8804d000a482415583c2809b001490b4029800a003c14581911a8e27e2007c005001e00a408a80f70156033c06880b7074a0cdc05c8c9d025500a600281911d3248240b58512801f00140c89209001e03dc05580cf01a202dc06a80b9025600a419d82df0cda1d6c07283071cee1b6c2a58939090e231c86a879d04020c6c5e88037026206ac0cc85650735)) (q (ReplayFast.packedGroup 6 0xe415980ff0a961b6c1f385cb069600c41ed807f03521ae40738d99023e193c05f85f5090e2fe406381648073214c001817b007200bc0f340f58db61d8c2cc8dc101ea0a5414b80690016142426141ab83560e6c13441278db6066a01cc17b10a600cc093803883d33da471f41e7813235120f2c0030db60acc1a483db0cda2fe41838031090e00dc184403380060acc1f38032807f00fc8138a5880ab0e7c02a41e3955e2ea20eec00303620d542e08122811f02041cc808f05350766001834900ca06bc1c588bb086a24e20ddc0032322472a0bdc1d900e6024c359817b013a06ea0bdc09d03ba019c07f81d9012601cc0598003187a05ec2dc808d005e02d20efc003072e06c41aa85c1087a19420eec003013a0764049807301661acc03380ff02220d240ce8923016905f600181d1069205f2078c0f100520e2c5e841db81fe2212078c36d0b7a077402e80910eba1224242936f01e10766821893e83af1c2478680c683a3000c1b685bd03ba523c02e417d887a05f20e7c2c70005072e1b881b6838f1b4c02841c5a19203420dac1b5038703dc12541a786da0e5c11581a7062d018e1fa80628383241402841bb8266347a0dcc36d072e466a0dbc035061e002a0dac62507ea2f0a0d3c36d057906861cf85ff27bd06762a391ca82b310240ac419b8a9616f424691ae81e7521c0d88c1909a10316040863103ba03cc06241998356152c31885bd0ca9063e07f820e81c7038c2da94ca831b02340598b3300a105fe2fa817d86da0e5c18783bb12d20dd42d280f322ae03c20bdc6bf19a105e61fe8cde80c718845e1400980120962002c00500c505de00283d082eb00245e64013800a004a006c009001905ce0048d7e82df0014a86416d800a25420b5c005125905a6004851082cb00246764163800a07ba0afc00906b505760048b4682b700142b34157800a09b20a9c0051bbd053e002819a829b001499b4145800a35a209cc005184503be00280ee826b001492e4133800a0afa098c00903c900960028024822f00143ff4111800a071a086c0050375042e0029270820f002494a4105800a49fa07fc00502d50256004809481ef00245c240f5800a3d2a06fc0091e9903760048da881b7001460840cf80122252065c00910a103260028a108177001407b40b9800a28ea05ac005138502ce0028a5c814f00145494093800a2a22046c0051499022e0028a6a811300241b34075800a1d02039c00515010156004883680a300144ef404b8e4e09da023c01b070a12d415c837b06fa061a020c00512fa277a01dc589125d007e1ba8706803b524c26840178a961b6c05340078a961b6c3ce4003800a000c00381bb000a000c0e38003050e0074002828b000e02ac00180f901a2033c904800501ee1c6c8648016803b001400181c700060a1c00280070156000c07c80d1019e4824002800901ee1c6c09480932192005c00f81cb02020a840bf83f70039007e0048bdf17361e0200ec0090fee0edc0828dec802f001400480f70e362dd44198233071a001407b8017025622340844007800a000c00389e914a6297452c885f00e5001e0028003000e482414380051d32360200bc15f06e2374c11e8231287d001e002800700064824140801714fa0a1c6d24017800e000c00b8dfb0e3e276a00bc005038e00ea007c2871725001e0028003038e001400189f513de27e4003828b001e16e42d589a913d6324c19989e2801f001400f89f8800f00144f789f9000637ec4fa4003802e033c0688003000e0a2c00780e504c216a406a91cb07f5003e0038017019e0fec002801d000e005c06880cf0156003c904812b00120c7c057865b067602dc2a381e4803b001c00b80cf07f6005c06780070516003c00282a304660ff4164854b063e03dc095833b016e333c0d88b5b02ce10ec8b984fd003a413c13c401d840e0872003c005000e005c00180ab01a2033c90480410ada0072020c005001e005c05580af019e48246a1812a803b328c0954007800a005c00780af015648240018023019e001c0048005015e0074068856901ee2c5c1668836803b001415282a701a215b407b87270cfa00841d682d4800f033c057865b24ea075c0954003800a005c055800f015e196c06880cf2412001c07282570d6a0104001828b05a6153c2a8855301aa0e5c8cd80b7067604aa001c005015e1ad432d80f702521dcc0df80470aae155400e8b1903a2000c02581d900a218043c2404b875a4e3a00ec0050ee604a407b80470aa6154406a83970aaa155c2a780b9016e0a1476f810112aa02e405d87270e4a1e0400e889703ea0c0417e817d01b9011e35a865b1a3610bc33f85770c021c9c05983231632074402540418d6a196c02082c90d09010606887c10aee1ad416882cf1b75001e002800f002e02bc06880cf015648240df8007063e0a2c02080750a9e15442a980d50b7a0e5c0ee805d01223b7c2428489016e03c400583371ee2100c08a4041815e008c00282c9054e0a9432d80d101ee1a14020808d0041010600287c105964df407b4007802e003c05780ab01a2001c011c6b70255001e00281bf015e033c05580f72412011c011804102d6015400383ab03b20b5a02ac005085e03da003c00501ee01542a98397290e3b9405b85f50172001c028c557004215ca020c005019e) (ReplayFast.packedGroup 6 0x2f44424049805e03fc0248063154a351201fc003056a00fa031c049004a00bc07f805f20862a62024c02f01fe01e40178aa500c601dc024893e80fb059400bc709002e031a024c0490b5645a2024c9cf0d9a294a01fc01b007e012203cc025005e03fc0dc80bd00ce017e02f800280e300bc031405f8db60f9c02f4063813a01c202fc03108121ae2024c371010e06dc1b98930808f0e5c247403f8006006c11e810f0cea411c3968422805f000c012809d008e0a1c088802f025e024c5c9402f8006011c1438025022204bc017803f009201f42da805f1bf6290a024ca53009237ea023c003004a0284023812f0125011e00180250142011c726858900c604bc03c8048814302740238e4d0b12347c031c003004a0ec426f81b103ba30640748142808f000c012812f005d00e6001836d07620ad4023403780060acc1044025800600e40128aa5030a00dc0318413007200dc0128287022202a2041c47f1455018e046815b06861a8a02fc9cd066227fa024d309139d00960018037022200e4143802501b6026454c4025800600dc0888025005e11c40018037004a00bc04f8e4d0072024c18f804900be06c404e81110b82089c17481dd024a0c9407480630006002c4b281810a620bb421b4063813e020c24a8113023241a413a80d302da43aa012c1bb006e0a1c08880630049023e050837d011605bc077808f0621018e01b82870222018c54c408b8eca0df45eb40638006012401c831f056603640dd84df0a7e07ac01b818b0b4e143c04181b1013a04443f080e101162404031408b8b560a22031c09d03423f04031824b0fee294c025808a81c307a432785f502d2358438480a08093000c01b813501c2051410c804902a5038609a82870222226a06dc1331a820d1c351407d822201f2045c39d1ac206842fe8780809304444c64037807200dc5528003009200dc01c8e89005e137c04988530b122a62040c003017e038408f4049800600dc01c831f0fc23a240178e4d0126214c0d885c1024500de01c8037009202040c280bd011a1f3407f87e10116036a05cc003056639941cc837d062a461c0b0408b80060f9c159831f0db6172c183803107b62ab40d480e707ba047c05f84872a361a92040c003006e0acc0248039063e08240c240378006012401c831f018a022c126809921da04cc42980b90033000c0f280f50102101418488bb006e11ac24380188117012401c831f018a00cc0f784df1c9a16240b1808b210a033408d410590a6045a062c003056606740628761092a18bc6358eb305c6064a06dc5891d09031600182b3025902e62c48116809300e40248aa5009203fc01c831f030a02e405e817b011902f68b285ab08fe0b9a05cc0030566047413d814701d6170498082ef09a2103c0c4949f0b3e168c0618105018a12cc06d80bc811b02e41a18050809300e4024808d026702d41a3805081971d745e887a2819316144d28dbf019502360248039011a024e064833100a10236024809300720c7c099808d037607bc22e808a8267000c017809d036208643c181ef0166022c099814d0bea42140668aef171d01260018039031a0124744802f02a901260fa818d009205520b1c4df030d055634784df0f9a214c813893a809301243c185f503622f9c30b80390f9a1f8442981751ac2000c002831f03620acc384816302ee13f40aa843b080a1d74224870282ab000c21290c50e861c0c79e815482ef000c00282b3231e22ec0bb84451272030c3ef8ceb05ed05d679c83dd03810126001818d00720c7c3f081f91d1200bc0d888531c9a00ec884843f231e0f740248549186e05d201dc003052a0a5c0f4822b007652fc0e641f980720c7c0f781f5831a06440fa41f7800607bc0ec82b3052a0a5c0f4822b00d209a40d5843300160ddc7d1829a83eb410c0c341ef8006040c0d88fd703d2194c1c0822b231e0a5c5db41e98732127a0e0c7e1240506360018039063e1f840c68e89005e17040d888531c9a048e09180e902860a54220843f231e0f7402488c0831b00e418f81bb10a606340cd826102d5066e00181bb21da16f40cc948f1196066c0028507231e05dc28f8b888337000c2de8199291e06ec87688cb1dca08a426889391ee222ec2358958831b06ec0e8826110a605aa0c3c7cd0a2d016e001893900b60c247b8946082c3061c1dd81611b3905ee3e68ad4823706c4059811b015a053a01cc03902f601cc09988a700a105ee0cd8039022205ec0c6812780ee049a0cdc09d0072066c0e080a6833700e40cd808d00a20274495419b807205ec36d80b31602022c03b819a83cf21cc69e40558bfe01520cac00306920acc1ed837116be3ac469983b5073607a20c9c00306920acc18c8b5f0b4a10146f0403b80060d545db81b1052a0a5c21a843b0016064c1cd811b039a030ca3a403990a600e401d40a180060d2415980a1067a0362050c00306920acc19e89390612055475882131a66080403fc00b06e200dc0ca80a0807300e40888287125d00e6001803902f603fc0f3803902f601fc03b870901fe351407f87cd05ce25c40f5407f800605ec01c80ff03ce05ec01c807f0a961b6c03b8e6901fe1f840f782e705e607ac7468283191a383a0f7c0ff1a8907ae77f8a16802f19b43ad80170e0101fe001803901fe05ec0f3800302f6))) (q (q (ReplayFast.packedGroup 6 0x76007802500520354025815d0fed004600780af000203fc00a81150022006c08480d502ba037c00e92d90fed0076007802501a2027400e8169004a00a430086030f010076012800f022a4bd40554015801e000407f8115015e02ac04e80150256034401480250cb61adc2fc8bdd25d6258400e802507524f7a00ac00f0afa004400080ff022a02bc055865b0036005408483eb07d2421c313802302bd005600780af00361072008c00f002204ac04e8001002a02aa008c00f0256000408a8233002207c200ec0b10ed90056068800f01fe04541198157001e009401480af0d6e196c5ee80d525d625843018781002a189431187f6802b06fc7c84011801e009404e8001002a0454119801101e203440f090d10e1205fa00ac025001e0344009c11504660e540c74011801e00940df81828003003c05580af007a000409586b7002a0044084801300a1004600780d50c3603444a580e5002604040a580038022152c03180710082333ca438043000a14b429280031b3a01940aa4015801e00f406880ab000204ac00a80e5003a00860278108803b003c01280d10aa617e4055806700c60074008804123b2150c0214015801e02bc055812b0d6e018c07990ed002a042402880bd033500562de81990a96018c008801d00d6002c32a8005091206bc034850711950006007803d015e02ac32d809d04660344095806d01aa186c4a580e50042000400a81bd0261000600780d50c3602bc05586b701a2154c0df80b703220fcc0138d6709024bac82681ed0001009e00780af01aa186c0df80ab013a0fcc32d87550eae04c41578026802b152c6679487000a0052010c00f004a02bc05586b701a202740df81090056054415882af12c2398c02a8020802b024c00a8cd90eb9005605e8093002a2f440b38f13014224e4001807d0a4a250200ac0bd03623f5c0498177014a08fc4838f3d002a016c08b8087025e4f02036c00f025600f411980af037e01b408083f103e62e5c18f832f060a02dc06685471c9a0772036c00f004a02ac06885530bf202f40cd81bb00cf003c15480d0807b003c05780ab007a006c08480670202433409540678036018c03880bd04bd00f600780d1015e02ac32d809d0466019c08081bd025600f406a855102e500f600780af01561adc01e800f07e2077c21640678052003c11980d1015e02ac32d809d037e02f40f78067021200ac14c812b0d6e01b406a81910aa20324312862318c248ec3a282b1026101b600780ab01a207440b84067817a07bc08181d902de2f440be81ab03ee032a028ced5020100f676a81088053003c09440258176003e01e8051001e214c04c8025030a3512012c00f00a2026442980251d123512012c02500a200a4357800f00e202f45c083db0235014e0ae887280a3410c014403f81c201c40618383027651ea00dc03f00da006a023c66d002201c40238175036e2d4c115808b057100a6014803d801e02d405985b9007a01ca00dc07100362ebc01f403d80a204cc4534039880200f2014c8530052003c01c404780c60dc411e810f1ba60e9c4a782b88073026454c4035817a0312017c13f0db6454c291941f090e0502014c029022224bc00780da8053061c014800f0322014c4298046805300bc0638187001e09840c880290bea214c0b2402f801e00d4088809d0072003c01a8111005d00d600780350322041201cc185110900d604e800f007200d2029c0ff001e0614497403990a6009401c8047813a003c442816b063e3a240cd8260806b06140ed402f804a004c74480668027018c0bc8ceb028d00461ff823b02b5003e008800f014e071c007802f0022027413e808d1725003e0088287002600bc008827d1136003c017801104fa014a009c00f005e004413e8083056d003e3e6802f002209f400780130b8200440128071009201e407181fb01d605b40ac8e4d1752048426880ad0b46125409a81530b6a053a009c5c1004a0e5c1b6840d004a00bc008810b04fa059400881b902720214017836d072e00942e087cd04fa01c42fa8047006a194432681ad09f2146c0708069001608b41f787e70025042e03887090216069c11a806d02f60842007caa5001d05ee33a838880071114001417587da000a0b7c43d000505b613d800282c70f9c00141038206000a0adc2e1000505562738002829b2edc001414795f6000a0a2c3690005050e45d8002825f14f4001412d8612000a092c227000502fe05f800282473edc001411f828e000a04cc099000504760d2800282370b8c0014119839e0eba08bd2c70005044e8c7800281df479400140e39a92000a070d0470005034e8338002818733bc00140bd8692000a054c3c500050286061800281270acc001408785de000a03ec2f7000501c615a800280db0ee400140638762000a024c34b000501061aa8002807f08ac01f4011805e03fc0088073011a0102008c09d005e03fc02485890022012401780ff0b1239340318a9900060d2c2d384df03463524075827b00d9018e001834b0b12009415a87e100c6170419381fb01d609ec0ac83dd09a2168c4b48b031532383c58780e280db08046f08e4a809300bc07f8049010e00bc038807d154a17e40364087805e03fc012805f00f2018e821802f00c62a6203cc00306960ad46a481fb01d605640f14063813a) (ReplayFast.packedGroup 6 0x44477c4005801e002c001800501820452002c001001200940078111038a001400080bd001a087410083fd01a6018c0bc91cd039233ac0a087fb20b201f2006c00f00020024012800d02220712006c00f046603440068001001e000c0128029022203540d981b4801b003c001800b01a202ac00680608017001c00781088013001c0638024800f00040078025000602ac38d8111038a0004002800f000600940038071015604ac0888047022a00241ee80d12a2617d4005820b089a028c1c68011183a07a4037823d06e1002e002876506fa2c3c0054011800a1d9c002800100e219b46c1823b096a007c383814106e6015c03a40098002003c001802502560a3414380ab00121d0c83a4009800a00fc1c080710cda3024435823b0395001e000800f004a000c055871b0222034486480010006003c01280d10156001c04f82330e360274088801101aa06cca8985f5002a004c0044015804a000c000800f04660a1c055871b022204ac7e080e501ee034404e8101037a0fc407d865f0cc232f406b8305041a0bfa009c001000a19b404980bd011e24e406c819480230004002809f0cda0db409287ca800f0004001800f004a0344055871b0222001c8648010800f000c00780070049004600780d10466003406a81b30022040400080250052000c08880dd0385004600080050cda024c05e808f127203640968eb1049a34cc03f400d809a0012005c0050cda022c1884009a6360452003c11501561a8411940058002003c08640038002003c07c4001801e000c08a800d0202002c07f8011004a003c001811501a2002c2fc809d263200940078001000a034400585f9013a00ac5df8016800b003c001800d001603fc0e983b3004a003c001811501a2002c2fc809d2632003c006800301fe000404c85a7022a0404384802b0eb6033c30b8005079204dc2064005801e009400180d10026002a001c025001e000c068800b0bf2027400b800f0016005406a861b000600340688553008a003c00382710a960004005801501aa0034068809d00821e0c0028b5b01fa2eec0de837900c6010a003c00f0016005406a861b001a0404068814b00021d6c003872f0db6051469a80ee8007003c00a80d5001a034400580010b4e02642d480410362039476886db290e001430b80031776166400381970e8610ec03180088007003c00080990082005406a80d10b5203942a585a703623b445ad94870db60034005875b000634d41628142802b003c01280d1001617e404e8001002a049c00bc2571f350056007802501a2002c2fc8553013a00042d38099024e095c65981b10002049c02091f6801b0054006800b01fe009400781c4802b0094007800d01a2002c2fc809d000200ac00b80e504ae006c00c80148037003c01280d1001617e404e800101323e6a00cc00f0092047c04b8036801b003c00c800d01c9006605e809300021b6c01983db21da0062006c00f0036042400680ab004e034200dc025001e034400585f90aa6027400081e51c9a095c7cd85790b4e02640568890801b009400780010056079412b80e501a2002c2fc809d001a005606a85a9190d003601a80008017003c01080d5004602dc0058101003a2ffc08a80ff01a202ac80d82330036042401c800c8017003c095802d088e003c00e811501fe008406a81b301a2057401681090156002c0f3800d804a00a497a809506be1db2005c00f004a00a41ee801d022a03fc00080d1005a0054119802b021202ac04e92f5001a05a41af887d071a17d4287830b018610c4675802f0406002a016c00f004a007408a8021000203fc055801b013608cc016870927d900b6000875b0059009e67f812a8047003c012801d01fe045404e80010046035401381d3006219b43ad801b046600ec1108af10e0100ee012800f022a08cc1ca81bd011100c6007802501a203fc08a80ab0212012c300860325ea00a401d4027801e008c013801d01da00040b1804901261d6c00d80b91c9a2ab410f80e7035204745c7831917a208041e980be804f009400780230366007407f81150156000400b80270062042401e804b804a02740b4403d801e009406880d50c02180c0078029004a045401c92f50ed900ee3b68039801e03fc08a8053084100c60078025022a027400d931b0465009e007802500021b6c0a285cb0092058c02f83db006208cc0d4808127aa121c3b74023801e0074055809d000201dc0dc836d0b82039412b812b00ba02443678495092603a43869459078e1a74011810900563972011c0010ec6006c9b78239081609ba00ec00f003a008406a8023016e009c09580390036111a01cc00f02020cbc2144027801e008c05b802101aa007408080010db6016409590ed028a0cbc07a8039046606f46784023804a003c01080ab013a04ac01180e51c9a1b3c01d814d0152044c2a48381039a0e6c0eb80cb0291008e020854b290e1e0c5ad81e88043003c000812701ca04ac05580d1004200041b683970cda1d6c0b0837502461f2a00ec00f000202f40ec80c5020607bc12681f7025643b409e80cb0032111a00ac00f004a0f94055401198260352000c00f002a004400080af037e003c06a80ff1226003c04e80ab01fe045401292f50eaa1d5c0118d6127be0ea400e4023804a00a42ff85fd0f02003c06a861b033d)) (q (ReplayFast.packedGroup 1 0x24001827101560274088841501a204ac1438bdd0d020754007800b000e00040128029015602746a681070c060462001c003001e002c00080050202) (ReplayFast.packedGroup 0 0x3c00380010016001403d81110842001c0078001004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472829 : (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) p2472829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h63 h84 h106 h112 h114 h122 h123 h125 h128 h173
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3078 u188 188),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z939,(R Z4066 u106 106),Z939,Z939⟩,Z1563,Z2346⟩,⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1158,(R Z4151 u114 114),Z1158,Z1158⟩,Z1763,(R Z2563 u178 178)⟩,⟨⟨Z528,(R Z3917 u106 106),Z528,Z528⟩,(R Z1346 u155 155),(R u70 Z1944 70),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3992,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1471,Z2177,(R Z2881 u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3123 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,Z4085,Z1004,Z1004⟩,(R Z1613 u160 160),(R u63 Z2398 63)⟩,⟨⟨(R u65 Z405 65),Z3469,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1220 57),Z1799,Z2636⟩,⟨⟨Z577,Z3935,Z577,Z577⟩,Z1376,(R u71 Z1994 71),Z2767⟩,⟨⟨(R Z761 u48 48),Z4010,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1492,(R Z2220 u123 123),Z2908⟩⟩,⟨⟨⟨Z164,(R (R Z3209 u122 122) u125 125),Z164,Z164⟩,⟨(R Z1053 u69 69),Z4104,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1639 u128 128),(R u112 Z2468 112)⟩,⟨⟨Z453,Z3746,Z453,Z453⟩,(R u121 Z1260 121),Z1847,Z2656⟩,⟨⟨Z625,Z3955,Z625,Z625⟩,Z1392,Z2043,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z830 65),Z4029,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,(R u112 Z2256 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3277,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1116 7),(R Z4125 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨Z501,Z3901,Z501,Z501⟩,Z1296,Z1892,(R (R Z2695 u84 84) u114 114)⟩,⟨⟨(R u70 Z668 70),Z3974,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1426 u84 84),(R u121 Z2106 121),Z2838⟩,⟨⟨(R Z892 u84 84),Z4048,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1537,Z2311,(R u63 (R u57 Z3000 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z948 u84 84),Z4071,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1572,(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1176,Z4156,Z1176,Z1176⟩,Z1777,(R Z2567 u178 178)⟩,⟨⟨Z537,Z3921,Z537,Z537⟩,Z1351,(R u70 Z1950 70),Z2753⟩,⟨⟨(R u71 Z720 71),Z3996,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1479 u125 125),(R Z2196 u171 171),(R Z2885 u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3172,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1027 u5 5),Z4090,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1618,(R u112 Z2409 112)⟩,⟨⟨(R u65 Z412 65),Z3501,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1229 57),(R Z1823 u164 164),(R Z2644 u123 123)⟩,⟨⟨Z590,Z3943,Z590,Z590⟩,Z1380,(R u71 Z2002 71),Z2776⟩,⟨⟨(R u112 Z772 112),Z4016,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1497,Z2225,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R u63 Z3233 63) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1077 6),Z4109,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1673 65),(R u112 Z2476 112)⟩,⟨⟨(R Z472 u106 106),Z3817,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1271,Z1851,Z2660⟩,⟨⟨(R Z632 u69 69),Z3959,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1402,(R u112 Z2051 112),(R u63 Z2811 63)⟩,⟨⟨Z840,(R Z4034 u84 84),Z840,Z840⟩,Z1522,(R u112 Z2266 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3318,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1129 7),Z4129,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1710,(R u57 Z2505 57)⟩,⟨⟨Z507,(R Z3905 u84 84),Z507,Z507⟩,Z1307,(R Z1902 u69 69),Z2700⟩,⟨⟨(R u70 Z676 70),Z3980,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1451 u157 157),Z2128,(R Z2853 u127 127)⟩,⟨⟨Z898,(R Z4052 u106 106),Z898,Z898⟩,(R u63 Z1543 63),Z2320,(R u63 (R u57 Z3010 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 (R u57 Z3106 57) 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z4075,Z960,Z960⟩,(R Z1585 u127 127),(R u112 Z2369 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1191,Z4162,Z1191,Z1191⟩,Z1784,(R Z2618 u179 179)⟩,⟨⟨Z556,Z3927,Z556,Z556⟩,Z1360,(R u7 Z1965 7),Z2758⟩,⟨⟨(R u71 Z727 71),(R Z4002 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1483,Z2203,Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3179 u190 190),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1035,(R Z4095 u114 114),Z1035,Z1035⟩,Z1625,(R u112 Z2415 112)⟩,⟨⟨Z425,Z3545,Z425,Z425⟩,(R u57 Z1235 57),Z1831,Z2648⟩,⟨⟨Z607,Z3947,Z607,Z607⟩,Z1384,Z2011,Z2787⟩,⟨⟨(R u112 Z784 112),Z4020,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1508,Z2232,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R u63 Z3237 63) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1093 70),(R Z4114 u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1681 65),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,Z1277,Z1879,Z2664⟩,⟨⟨(R u6 Z647 6),(R Z3966 u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1408,(R u57 Z2067 57),(R u63 Z2820 63)⟩,⟨⟨Z854,(R Z4038 u84 84),Z854,Z854⟩,Z1528,(R Z2273 u106 106),(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3324,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1744 u106 106) u114 114),(R u121 Z2529 121)⟩,⟨⟨Z516,Z3909,Z516,Z516⟩,(R Z1318 u122 122),(R u6 Z1921 6),(R Z2722 u181 181)⟩,⟨⟨Z686,Z3984,Z686,Z686⟩,Z1456,(R Z2138 u170 170),(R Z2858 u127 127)⟩,⟨⟨Z905,Z4057,Z905,Z905⟩,(R u63 Z1547 63),(R Z2327 u125 125),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u63 (R u57 Z3116 57) 63),Z35,Z35⟩,⟨(R Z974 u148 148),Z4080,(R Z974 u148 148),(R Z974 u148 148)⟩,(R Z1608 u160 160),Z2393⟩,⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1210 u84 84),Z1795,Z2626⟩,⟨⟨Z570,Z3931,Z570,Z570⟩,(R Z1372 u123 123),(R u7 Z1978 7),Z2762⟩,⟨⟨Z735,Z4006,Z735,Z735⟩,Z1487,Z2211,Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3204,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1043,Z4099,Z1043,Z1043⟩,(R Z1635 u128 128),(R u112 Z2462 112)⟩,⟨⟨Z437,Z3610,Z437,Z437⟩,(R u121 Z1252 121),Z1839,Z2652⟩,⟨⟨Z613,Z3951,Z613,Z613⟩,Z1388,Z2038,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z821 65),(R Z4025 u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2239,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u63 Z3269 63),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1100 70),(R Z4119 u106 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1687,Z2488⟩,⟨⟨Z493,Z3897,Z493,Z493⟩,(R Z1292 u154 154),Z1884,Z2678⟩,⟨⟨(R u6 Z653 6),Z3970,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R u57 Z2076 57),Z2829⟩,⟨⟨Z863,(R Z4043 u84 84),Z863,Z863⟩,Z1532,Z2304,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3353,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1152 71),(R Z4147 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1749,Z2547⟩,⟨⟨Z524,Z3913,Z524,Z524⟩,Z1322,(R u70 Z1935 70),Z2738⟩,⟨⟨(R u7 Z700 7),Z3988,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R Z2142 u170 170),Z2868⟩,⟨⟨Z919,Z4061,Z919,Z919⟩,(R u63 Z1553 63),Z2335,(R Z3074 u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3098,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z942,Z4067,Z942,Z942⟩,Z1565,Z2348⟩,⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1163,Z4153,Z1163,Z1163⟩,Z1773,(R Z2564 u178 178)⟩,⟨⟨Z532,(R Z3918 u106 106),Z532,Z532⟩,(R Z1347 u155 155),(R u70 Z1946 70),(R Z2750 u125 125)⟩,⟨⟨(R Z709 u143 143),(R Z3993 u106 106),(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1476 u125 125),(R Z2191 u171 171),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z4086,Z1013,Z1013⟩,Z1614,(R u63 Z2399 63)⟩,⟨⟨(R u65 Z408 65),Z3472,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1223 57),Z1800,Z2639⟩,⟨⟨Z578,Z3936,Z578,Z578⟩,Z1377,(R u71 Z1997 71),Z2768⟩,⟨⟨(R Z763 u48 48),Z4011,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1493,(R Z2221 u123 123),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z3210 u122 122) u128 128),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1054 u69 69),(R Z4106 u114 114),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,(R u112 Z2470 112)⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,(R u121 Z1261 121),Z1848,Z2657⟩,⟨⟨(R Z627 u69 69),Z3956,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1393,(R u112 Z2045 112),Z2806⟩,⟨⟨(R u65 Z832 65),Z4030,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1518,Z2257,(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3279,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1118 7),Z4126,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1704,(R u57 Z2499 57)⟩,⟨⟨Z503,Z3902,Z503,Z503⟩,Z1297,Z1895,(R (R Z2696 u84 84) u114 114)⟩,⟨⟨(R u70 Z670 70),Z3975,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1427 u84 84),(R u121 Z2107 121),Z2839⟩,⟨⟨(R (R Z894 u84 84) u114 114),Z4049,(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,(R u63 Z1538 63),Z2313,(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3102 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z949 u84 84),Z4072,(R Z949 u84 84),(R Z949 u84 84)⟩,(R Z1582 u127 127),(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1178,Z4158,Z1178,Z1178⟩,Z1778,Z2594⟩,⟨⟨(R Z551 u140 140),Z3922,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1353,(R u70 Z1951 70),Z2754⟩,⟨⟨(R u71 Z721 71),Z3997,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1480 u125 125),Z2198,Z2886⟩⟩,⟨⟨⟨Z88,Z3173,Z88,Z88⟩,⟨Z1031,(R Z4091 u106 106),Z1031,Z1031⟩,Z1619,(R u112 Z2410 112)⟩,⟨⟨Z417,Z3505,Z417,Z417⟩,(R u57 Z1231 57),(R Z1824 u164 164),(R Z2645 u123 123)⟩,⟨⟨Z596,Z3944,Z596,Z596⟩,Z1381,(R u71 Z2003 71),Z2781⟩,⟨⟨(R u112 Z775 112),Z4017,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1499,Z2226,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R u63 Z3234 63) u191 191),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1086 70),Z4110,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1675 65),(R u112 Z2479 112)⟩,⟨⟨(R Z473 u106 106),Z3823,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1272,Z1852,Z2661⟩,⟨⟨Z633,Z3960,Z633,Z633⟩,Z1404,(R u112 Z2054 112),(R u63 Z2814 63)⟩,⟨⟨Z845,(R Z4035 u84 84),Z845,Z845⟩,Z1523,(R u112 Z2267 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3319,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1130 7),Z4130,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,(R u57 Z2506 57)⟩,⟨⟨Z510,(R Z3906 u84 84),Z510,Z510⟩,Z1309,(R Z1903 u69 69),Z2704⟩,⟨⟨(R u70 Z677 70),(R Z3981 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1452 u157 157),Z2130,(R Z2854 u127 127)⟩,⟨⟨Z900,Z4053,Z900,Z900⟩,(R u63 Z1544 63),(R Z2323 u125 125),(R u63 (R u57 Z3011 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3110 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,Z4077,Z963,Z963⟩,(R Z1586 u127 127),(R u112 Z2371 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3415,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1193,Z4163,Z1193,Z1193⟩,Z1786,(R Z2619 u179 179)⟩,⟨⟨Z559,Z3928,Z559,Z559⟩,Z1365,(R u7 Z1967 7),Z2759⟩,⟨⟨(R u71 Z729 71),Z4003,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1484,Z2205,Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3180 u190 190),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1037,Z4096,Z1037,Z1037⟩,Z1627,Z2419⟩,⟨⟨Z431,Z3546,Z431,Z431⟩,(R u121 Z1246 121),Z1832,Z2649⟩,⟨⟨Z609,Z3948,Z609,Z609⟩,Z1385,Z2023,Z2788⟩,⟨⟨Z786,(R Z4021 u106 106),Z786,Z786⟩,Z1509,Z2233,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u63 Z3265 63),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1095 70),(R (R Z4116 u106 106) u114 114),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1682 65),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,Z1283,Z1880,Z2665⟩,⟨⟨(R u6 Z648 6),Z3967,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,(R u57 Z2070 57),(R u63 Z2821 63)⟩,⟨⟨Z856,(R Z4039 u84 84),Z856,Z856⟩,Z1529,Z2276,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3328,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1146 71),Z4136,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1745 u106 106) u114 114),(R u121 Z2531 121)⟩,⟨⟨Z519,Z3910,Z519,Z519⟩,(R Z1319 u122 122),(R u6 Z1924 6),Z2729⟩,⟨⟨(R u7 Z691 7),Z3985,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R Z2139 u170 170),Z2859⟩,⟨⟨Z907,Z4058,Z907,Z907⟩,(R u63 Z1549 63),(R Z2328 u125 125),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 (R u57 Z3117 57) 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z975 u148 148),Z4081,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1609 u160 160),(R u63 Z2394 63)⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1212 u84 84),Z1796,Z2627⟩,⟨⟨Z574,Z3932,Z574,Z574⟩,(R Z1373 u123 123),(R u71 Z1988 71),Z2764⟩,⟨⟨Z739,Z4007,Z739,Z739⟩,Z1488,Z2214,Z2904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1045,Z4100,Z1045,Z1045⟩,(R Z1636 u128 128),(R u112 Z2463 112)⟩,⟨⟨Z440,Z3613,Z440,Z440⟩,(R u121 Z1255 121),Z1841,Z2653⟩,⟨⟨Z616,Z3952,Z616,Z616⟩,Z1389,(R u112 Z2039 112),(R Z2801 u114 114)⟩,⟨⟨(R u65 Z824 65),Z4026,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2243,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u63 Z3271 63),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1102 70),(R Z4120 u106 106),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,(R u57 Z2490 57)⟩,⟨⟨Z495,Z3898,Z495,Z495⟩,(R Z1293 u154 154),Z1886,Z2679⟩,⟨⟨(R u70 Z661 70),Z3971,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R u57 Z2078 57),Z2833⟩,⟨⟨Z866,(R Z4044 u84 84),Z866,Z866⟩,Z1533,Z2306,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3372,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1153 71),(R Z4148 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1752,Z2553⟩,⟨⟨Z525,Z3914,Z525,Z525⟩,Z1339,(R u70 Z1938 70),Z2742⟩,⟨⟨(R u7 Z701 7),Z3989,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1465,(R Z2143 u170 170),Z2869⟩,⟨⟨Z924,Z4063,Z924,Z924⟩,Z1555,Z2336,(R Z3075 u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z945 u84 84),Z4068,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1566,(R Z2351 u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3380,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1168,Z4154,Z1168,Z1168⟩,Z1774,(R Z2565 u178 178)⟩,⟨⟨Z533,Z3919,Z533,Z533⟩,(R Z1348 u155 155),(R u70 Z1947 70),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z714 71),(R Z3994 u106 106),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1477 u125 125),(R Z2193 u171 171),(R Z2883 u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1019,Z4087,Z1019,Z1019⟩,Z1615,(R u63 Z2401 63)⟩,⟨⟨(R u65 Z409 65),Z3489,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1225 57),Z1802,(R Z2641 u123 123)⟩,⟨⟨Z579,Z3941,Z579,Z579⟩,Z1378,(R u71 Z1999 71),Z2770⟩,⟨⟨Z766,Z4012,Z766,Z766⟩,Z1494,(R Z2222 u123 123),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u63 Z3219 63),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u6 Z1069 6),Z4107,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1650 1),(R u112 Z2472 112)⟩,⟨⟨(R Z469 u106 106),Z3757,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1263,Z1849,Z2658⟩,⟨⟨(R Z628 u69 69),(R Z3957 u106 106),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1394,(R u112 Z2048 112),Z2807⟩,⟨⟨(R u65 Z834 65),(R Z4032 u84 84),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1519,Z2258,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3282,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1120 7),Z4127,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1705,(R u57 Z2502 57)⟩,⟨⟨Z504,Z3903,Z504,Z504⟩,Z1301,(R Z1900 u69 69),(R (R Z2697 u84 84) u114 114)⟩,⟨⟨(R u70 Z673 70),Z3976,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R u121 Z2109 121),Z2844⟩,⟨⟨(R (R Z895 u84 84) u114 114),Z4050,(R (R Z895 u84 84) u114 114),(R (R Z895 u84 84) u114 114)⟩,Z1540,Z2315,(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3103 u123 123) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,Z4073,Z953,Z953⟩,(R Z1583 u127 127),Z2363⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3386,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1181,Z4159,Z1181,Z1181⟩,Z1780,(R Z2615 u179 179)⟩,⟨⟨(R Z553 u140 140),(R Z3925 u114 114),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1354,Z1952,Z2755⟩,⟨⟨(R u71 Z723 71),Z3998,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2200,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3174,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z4092,Z1032,Z1032⟩,Z1621,(R u112 Z2412 112)⟩,⟨⟨Z421,Z3519,Z421,Z421⟩,(R u57 Z1232 57),(R Z1825 u164 164),(R Z2646 u123 123)⟩,⟨⟨Z599,(R Z3945 u84 84),Z599,Z599⟩,Z1382,(R u71 Z2004 71),Z2782⟩,⟨⟨(R u112 Z778 112),Z4018,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1500,Z2227,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R u63 Z3235 63) u191 191),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1089 70),Z4111,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1676 65),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z474,Z3825,Z474,Z474⟩,Z1274,Z1860,Z2662⟩,⟨⟨(R u6 Z642 6),Z3962,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1405,Z2060,(R u63 Z2815 63)⟩,⟨⟨Z847,(R Z4036 u84 84),Z847,Z847⟩,Z1525,(R u112 Z2268 112),(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3320,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1139 71),(R Z4133 u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1742 u114 114),(R u121 Z2525 121)⟩,⟨⟨Z512,Z3907,Z512,Z512⟩,Z1312,(R u6 Z1918 6),Z2707⟩,⟨⟨(R u70 Z679 70),(R Z3982 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u157 157),Z2132,(R Z2856 u127 127)⟩,⟨⟨Z902,Z4054,Z902,Z902⟩,Z1545,(R Z2325 u125 125),(R u63 (R u57 Z3012 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3111 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z972 u148 148),Z4078,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1587,(R Z2380 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3422,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1198,Z4165,Z1198,Z1198⟩,Z1789,Z2623⟩,⟨⟨Z561,Z3929,Z561,Z561⟩,(R Z1370 u123 123),(R u7 Z1968 7),Z2760⟩,⟨⟨(R u71 Z730 71),Z4004,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,Z2207,Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3181 u190 190),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1039,Z4097,Z1039,Z1039⟩,Z1630,Z2421⟩,⟨⟨Z433,Z3548,Z433,Z433⟩,(R u121 Z1249 121),Z1833,Z2650⟩,⟨⟨Z610,Z3949,Z610,Z610⟩,Z1386,(R Z2033 u48 48),Z2793⟩,⟨⟨Z792,Z4022,Z792,Z792⟩,Z1510,Z2237,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u63 Z3266 63),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1097 70),(R Z4117 u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1684 65),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z484,Z3895,Z484,Z484⟩,(R Z1290 u154 154),Z1881,Z2666⟩,⟨⟨(R u6 Z650 6),Z3968,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,(R u57 Z2072 57),(R u63 Z2823 63)⟩,⟨⟨Z858,(R (R Z4041 u84 84) u114 114),Z858,Z858⟩,Z1530,Z2280,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3351,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1148 71),Z4137,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,(R u121 Z2532 121)⟩,⟨⟨Z521,Z3911,Z521,Z521⟩,(R Z1320 u122 122),(R u6 Z1925 6),Z2730⟩,⟨⟨(R u7 Z694 7),Z3986,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1459,(R Z2140 u170 170),Z2862⟩,⟨⟨Z913,Z4059,Z913,Z913⟩,(R u63 Z1550 63),Z2329,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u63 (R u57 Z3118 57) 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z976 u148 148),(R Z4083 u114 114),(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1610 u160 160),Z2395⟩,⟨⟨(R u65 Z402 65),Z3443,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1215 u84 84),Z1797,Z2630⟩,⟨⟨Z575,Z3933,Z575,Z575⟩,(R Z1374 u123 123),(R u71 Z1991 71),Z2765⟩,⟨⟨Z745,Z4008,Z745,Z745⟩,Z1490,(R Z2217 u123 123),(R Z2906 u128 128)⟩⟩,⟨⟨⟨Z161,(R (R (R Z3206 u122 122) u125 125) u128 128),Z161,Z161⟩,⟨Z1048,(R Z4102 u106 106),Z1048,Z1048⟩,(R Z1637 u128 128),(R u112 Z2465 112)⟩,⟨⟨Z442,Z3689,Z442,Z442⟩,(R u121 Z1257 121),Z1842,Z2654⟩,⟨⟨Z618,Z3953,Z618,Z618⟩,Z1390,Z2040,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z826 65),Z4027,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,(R u112 Z2254 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u63 Z3273 63),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1103 70),(R Z4121 u106 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1695,(R u57 Z2493 57)⟩,⟨⟨Z496,Z3899,Z496,Z496⟩,(R Z1294 u154 154),Z1889,Z2681⟩,⟨⟨(R u70 Z664 70),Z3972,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1422 u84 84),(R u121 Z2102 121),Z2835⟩,⟨⟨Z868,(R Z4045 u84 84),Z868,Z868⟩,Z1534,Z2307,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3373,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1155 71),(R Z4149 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1754,Z2560⟩,⟨⟨Z526,Z3915,Z526,Z526⟩,(R Z1344 u155 155),(R u70 Z1940 70),Z2745⟩,⟨⟨(R u7 Z703 7),Z3990,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1466,Z2170,Z2874⟩,⟨⟨Z935,Z4064,Z935,Z935⟩,Z1561,Z2337,(R Z3076 u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z947 u84 84),(R Z4070 u114 114),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1571,(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1172,Z4155,Z1172,Z1172⟩,Z1775,(R Z2566 u178 178)⟩,⟨⟨Z534,Z3920,Z534,Z534⟩,Z1350,(R u70 Z1949 70),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3995,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),(R Z2194 u171 171),(R Z2884 u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3169,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1025 u5 5),Z4088,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1616,(R Z2404 u48 48)⟩,⟨⟨(R u65 Z411 65),Z3491,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1226 57),(R Z1820 u164 164),(R Z2642 u123 123)⟩,⟨⟨Z580,Z3942,Z580,Z580⟩,Z1379,(R u71 Z2000 71),Z2771⟩,⟨⟨(R u112 Z769 112),(R Z4015 u84 84),(R u112 Z769 112),(R u112 Z769 112)⟩,Z1496,Z2223,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R u63 Z3232 63) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1076 6),Z4108,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1670 65),(R u112 Z2474 112)⟩,⟨⟨(R Z471 u106 106),Z3816,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1269,Z1850,Z2659⟩,⟨⟨(R Z631 u69 69),(R Z3958 u106 106),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1395,Z2049,(R u63 Z2808 63)⟩,⟨⟨(R u65 Z837 65),(R Z4033 u84 84),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1520,Z2259,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3317,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1127 7),Z4128,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1707,(R u57 Z2503 57)⟩,⟨⟨Z506,Z3904,Z506,Z506⟩,Z1306,(R Z1901 u69 69),(R (R Z2699 u84 84) u114 114)⟩,⟨⟨(R u70 Z674 70),Z3979,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1450 u157 157),(R Z2112 u106 106),Z2845⟩,⟨⟨(R (R Z897 u84 84) u114 114),Z4051,(R (R Z897 u84 84) u114 114),(R (R Z897 u84 84) u114 114)⟩,(R u63 Z1541 63),Z2317,(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3104 u122 122) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z4074,Z958,Z958⟩,(R Z1584 u127 127),Z2365⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1187,Z4160,Z1187,Z1187⟩,Z1783,(R Z2616 u179 179)⟩,⟨⟨Z554,(R Z3926 u114 114),Z554,Z554⟩,Z1356,Z1958,Z2756⟩,⟨⟨(R u71 Z726 71),(R Z4001 u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,Z2201,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3178,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,Z4093,Z1034,Z1034⟩,Z1624,(R u112 Z2413 112)⟩,⟨⟨Z424,Z3524,Z424,Z424⟩,(R u57 Z1234 57),Z1828,Z2647⟩,⟨⟨(R Z602 u5 5),(R Z3946 u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,Z2005,Z2783⟩,⟨⟨(R u112 Z781 112),Z4019,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1502,Z2231,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R u63 Z3236 63) u191 191),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1091 70),(R Z4113 u106 106),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),(R u112 Z2483 112)⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,Z1275,Z1866,Z2663⟩,⟨⟨(R u6 Z644 6),(R Z3965 u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1407,Z2064,(R u63 Z2817 63)⟩,⟨⟨Z849,(R (R Z4037 u84 84) u106 106),Z849,Z849⟩,Z1526,Z2269,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3321,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1743 u106 106) u114 114),(R u121 Z2528 121)⟩,⟨⟨Z513,Z3908,Z513,Z513⟩,(R Z1317 u122 122),(R u6 Z1920 6),(R Z2721 u181 181)⟩,⟨⟨Z682,Z3983,Z682,Z682⟩,(R Z1454 u157 157),Z2135,(R Z2857 u127 127)⟩,⟨⟨Z903,(R Z4056 u114 114),Z903,Z903⟩,Z1546,(R Z2326 u125 125),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3112 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z973 u148 148),(R Z4079 u106 106),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1588,Z2382⟩,⟨⟨(R u1 Z373 1),Z3424,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1204,Z1794,Z2624⟩,⟨⟨Z569,Z3930,Z569,Z569⟩,(R Z1371 u123 123),(R u7 Z1976 7),Z2761⟩,⟨⟨(R u71 Z732 71),Z4005,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2209,Z2898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3183 u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z4098,Z1041,Z1041⟩,Z1634,(R Z2434 u127 127)⟩,⟨⟨Z434,Z3602,Z434,Z434⟩,(R u121 Z1251 121),Z1837,Z2651⟩,⟨⟨Z612,Z3950,Z612,Z612⟩,Z1387,(R Z2035 u48 48),Z2794⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,Z2238,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u63 Z3268 63),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1099 70),(R Z4118 u106 106),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1685 65),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z490,Z3896,Z490,Z490⟩,(R Z1291 u154 154),Z1883,Z2667⟩,⟨⟨(R u6 Z651 6),Z3969,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,(R u57 Z2074 57),(R u63 Z2824 63)⟩,⟨⟨Z860,(R Z4042 u84 84),Z860,Z860⟩,Z1531,Z2303,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3352,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1150 71),Z4138,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,(R Z2537 u114 114)⟩,⟨⟨Z522,Z3912,Z522,Z522⟩,(R Z1321 u122 122),(R Z1926 u166 166),Z2736⟩,⟨⟨(R u7 Z695 7),Z3987,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1460,(R Z2141 u170 170),Z2866⟩,⟨⟨Z916,Z4060,Z916,Z916⟩,(R u63 Z1552 63),Z2334,(R Z3073 u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3122 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z977 u148 148),Z4084,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1612 u160 160),(R u63 Z2396 63)⟩,⟨⟨(R u65 Z403 65),Z3446,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1216,Z1798,Z2632⟩,⟨⟨Z576,Z3934,Z576,Z576⟩,Z1375,(R u71 Z1993 71),Z2766⟩,⟨⟨Z751,Z4009,Z751,Z751⟩,Z1491,(R Z2219 u123 123),(R Z2907 u128 128)⟩⟩,⟨⟨⟨Z163,(R (R (R Z3207 u122 122) u125 125) u128 128),Z163,Z163⟩,⟨(R Z1051 u69 69),Z4103,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1638 u128 128),(R u112 Z2466 112)⟩,⟨⟨Z450,Z3696,Z450,Z450⟩,(R u121 Z1258 121),Z1846,Z2655⟩,⟨⟨Z622,Z3954,Z622,Z622⟩,Z1391,(R u112 Z2042 112),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z828 65),Z4028,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,(R u112 Z2255 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3275,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1105,Z4123,Z1105,Z1105⟩,Z1696,(R u57 Z2496 57)⟩,⟨⟨Z500,Z3900,Z500,Z500⟩,(R Z1295 u154 154),Z1890,Z2690⟩,⟨⟨(R u70 Z667 70),Z3973,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1423 u84 84),(R u121 Z2104 121),Z2836⟩,⟨⟨Z876,(R Z4046 u84 84),Z876,Z876⟩,Z1535,Z2309,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1156 71),(R Z4150 u114 114),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,(R Z2562 u178 178)⟩,⟨⟨Z527,Z3916,Z527,Z527⟩,(R Z1345 u155 155),(R u70 Z1941 70),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3991,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,Z2175,(R Z2880 u184 184)⟩,⟨⟨Z937,Z4065,Z937,Z937⟩,Z1562,Z2339,(R Z3077 u188 188)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472829 ok2472829)
