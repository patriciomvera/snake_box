import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2453387 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 98531217821735768159698950) (lf 1071985919098699946)) (node (node (lf 1319057) (lf 117659958689846) (lf 1319057) (lf 1319057)) (lf 12416606373) (lf 114912791199888) (lf 1071986469257216176)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 139103053766861) (lf 563017030879117372)) (node (lf 1351717) (lf 140200686117039) (lf 128108474179749) (lf 3162443))) (node (node (node (lf 1220741) (lf 14362001425) (lf 1220741) (lf 1220741)) (lf 15906218155) (lf 58829979639883) (lf 130307900350637)) (node (node (lf 10268876947) (lf 128655343566906) (lf 10268876947) (lf 10268876947)) (lf 4353710855362368127014) (lf 4353854988144777773078) (lf 679987)) (node (lf 1286173) (lf 855787295844155546) (lf 69825364418591) (lf 572022031244836926)) (node (lf 56627600613411) (lf 35738356228129) (lf 128108608413863) (lf 12482723845))) (node (node (node (lf 630801) (lf 17046683665) (lf 630801) (lf 630801)) (lf 16040452267) (lf 5167996997) (lf 69826438324271)) (node (node (lf 84023517546404981246148614) (lf 786504) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 855784546461073558) (lf 53332287348761) (lf 7986667575)) (node (lf 3468267126628559306774) (lf 12685107357) (lf 436900847076180000) (lf 17249067201)) (node (lf 8486285992611741450374) (lf 141300197695665) (lf 66527500738633) (lf 16644087928))) (node (node (node (lf 1302673) (lf 100066832859176) (lf 1302673) (lf 1302673)) (lf 1466419) (lf 14027448523) (lf 140203773452495)) (node (node (lf 1253401) (lf 125358956118106) (lf 1253401) (lf 1253401)) (lf 16711622839) (lf 122610245001371) (lf 1153058409375531192)) (node (lf 106113677910173) (lf 35738356211743) (lf 15772442787) (lf 3260685)) (node (lf 128104447402121) (lf 1613893) (lf 61030211084331) (lf 589831)))) (node (node (node (node (lf 1204359) (lf 10200743953) (lf 1204359) (lf 1204359)) (lf 129205167022243) (lf 127008023109831) (lf 59930565189677)) (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (lf 12685090981) (lf 14832836805) (lf 974965)) (node (node (lf 120407194837147) (lf 139653412798566) (lf 120407194837147) (lf 120407194837147)) (lf 4501284810151336230938) (lf 1135028616763637916) (lf 141304224522429)) (node (lf 11342749859) (lf 140200551866551) (lf 1044961022799544484) (lf 3252619))) (node (node (node (lf 188423) (lf 786449) (lf 188423) (lf 188423)) (lf 12684992677) (lf 120410282221763) (lf 15906676941)) (node (node (lf 10537345173) (lf 12885491776) (lf 10537345173) (lf 10537345173)) (lf 4353710854812276670486) (lf 122610110881991) (lf 8389599349)) (node (lf 12684861595) (lf 35738222026797) (lf 140202699612367) (lf 141304358756543)) (node (lf 56628540203047) (lf 292768064398032928) (lf 1071984270166999238) (lf 14362001413))) (node (node (node (lf 1679505) (lf 102264782405656) (lf 1679505) (lf 1679505)) (lf 8781505959783715651750) (lf 13758980293) (lf 17114718443)) (node (node (lf 100615985504407) (lf 16643981384) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023607) (lf 66526963769417) (lf 545000433883217976)) (node (lf 14966595743) (lf 12953559213) (lf 1859683) (lf 17249018049)) (node (lf 26940786663461) (lf 9445602264933595480224) (lf 15638257893) (lf 1187847))) (node (node (node (lf 1433735) (lf 117659019165736) (lf 1433735) (lf 1433735)) (lf 3959840803) (lf 13893198023) (lf 17248936173)) (node (node (lf 3246879172297385738248) (lf 138553095848026) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 101717107875993) (lf 120960977551514) (lf 8389615675)) (node (lf 864779649745649808) (lf 34638576148527) (lf 4280131071041755430980) (lf 3244303)) (node (lf 128105521225897) (lf 11953832472922519257092) (lf 131407546245291) (lf 14630469639)))) (node (node (node (node (lf 1597587) (lf 12214255633) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 44535120453701) (lf 68726792429613)) (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 103366442500260) (lf 14765719748) (lf 958515)) (node (node (lf 102815008776339) (lf 138555109113976) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648923) (lf 69825498701915) (lf 140754468700348)) (node (lf 15369281699) (lf 140200551833759) (lf 4353927054535982596166) (lf 1106053))) (node (node (node (lf 1237127) (lf 15435874321) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 129206509461699) (lf 139104127590605)) (node (node (lf 30238247673875) (lf 125357211287616) (lf 30238247673875) (lf 30238247673875)) (lf 101717107859607) (lf 122060287959238) (lf 8121147495)) (node (lf 14832378013) (lf 68723570860061) (lf 1144036915530088654) (lf 140754602934462)) (node (lf 100617059377319) (lf 106115691421857) (lf 1071983720075411622) (lf 1089632))) (node (node (node (lf 1417373) (lf 119856968712216) (lf 1417373) (lf 1417373)) (lf 11879702701) (lf 14832771277) (lf 16040911055)) (node (node (lf 118208171532435) (lf 14362083414) (lf 118208171532435) (lf 118208171532435)) (lf 35737953443865) (lf 16711885015) (lf 141303956185305)) (node (lf 12819095703) (lf 139101174472861) (lf 15504023779) (lf 3195139)) (node (lf 3837174995301750308872) (lf 5033730115) (lf 15638257833) (lf 11274616839))) (node (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 1466531) (lf 16040714439) (lf 17248936113)) (node (node (lf 88520954912905) (lf 15704342624) (lf 88520954912905) (lf 88520954912905)) (lf 12953526425) (lf 53332555816989) (lf 8255266907)) (node (lf 12013838499) (lf 69823216672799) (lf 4280131069392286416932) (lf 3162391)) (node (lf 8560118005452542083208) (lf 15369609413) (lf 131407411962059) (lf 15301640199)))) (node (node (node (node (lf 172037) (lf 12885426193) (lf 172037) (lf 172037)) (lf 7315365933) (lf 3837319124235667931144) (lf 15906726093)) (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 103366442385556) (lf 120960776175764) (lf 1007699)) (node (lf 837756402579759250) (lf 105015911211163) (lf 69825498701903) (lf 572024230805094494)) (node (lf 15369347237) (lf 9371810785588751483038) (lf 4353927053985891008550) (lf 10201636888))) (node (node (node (lf 684626317392527492) (lf 16643981329) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819243183) (lf 1053955576194228418) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 138551351017536) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552530086) (lf 122060220711062) (lf 8523800663)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 1144036915261587614) (lf 17249067261)) (node (lf 127005338427555) (lf 106115691323553) (lf 57731273498665) (lf 15436128358))) (node (node (node (lf 253969) (lf 128653061865496) (lf 253969) (lf 253969)) (lf 11879686313) (lf 15906611405) (lf 140203773485287)) (node (node (lf 7895918115861830975622) (lf 136353804124246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11511308765289750265880) (lf 136354006220952) (lf 140754200363224)) (node (lf 53330676293663) (lf 1564735) (lf 15772475619) (lf 3350935)) (node (lf 128104447402149) (lf 13624729795) (lf 136904835899561) (lf 12482723847))) (node (node (node (lf 270353) (lf 139649252048936) (lf 270353) (lf 270353)) (lf 12282388627) (lf 53331750412361) (lf 17248886961)) (node (node (lf 7969822190145161576596) (lf 126459138850916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711622809) (lf 68725987057693) (lf 68727329366077)) (node (lf 15235080355) (lf 140200686117051) (lf 130307497681093) (lf 3178809)) (node (lf 102816082665643) (lf 56629748359235) (lf 1071986469458690250) (lf 15704342535))))) (node (node (node (node (node (lf 1204357) (lf 16912539772) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 118211393151171) (lf 1941613)) (node (node (lf 1450129) (lf 119858981978166) (lf 1450129) (lf 1450129)) (lf 12685041829) (lf 6107619411) (lf 1153052362329948336)) (node (node (lf 50031738740763) (lf 128658296356966) (lf 50031738740763) (lf 50031738740763)) (lf 9150449853405433495704) (lf 139103053766813) (lf 4612235521360850026556)) (node (lf 55528088969251) (lf 140200686117023) (lf 130307497435301) (lf 3342673))) (node (node (node (lf 1351813) (lf 14362484822) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 12175256455500821782594) (lf 139104127639757)) (node (node (lf 10537312403) (lf 136351925076026) (lf 10537312403) (lf 10537312403)) (lf 4353710855362368126998) (lf 4353827965996922093590) (lf 4501537042519412064306)) (node (lf 4093911069) (lf 846779546229620890) (lf 122610245099727) (lf 4686022498755334094910)) (node (lf 56628003282983) (lf 2398355985748246003744) (lf 131407143526567) (lf 12483338298))) (node (node (node (lf 9887797121271134814212) (lf 17046839422) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 7315529805) (lf 69826438291535)) (node (node (lf 84023517546408279781031942) (lf 15301640264) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1515577) (lf 66526426882121) (lf 2039929)) (node (lf 10805829787) (lf 16980091067) (lf 436900847076114464) (lf 17249050873)) (node (lf 8486322021408760414342) (lf 7121298999747529801888) (lf 66527500738601) (lf 16912523388))) (node (node (node (lf 1433745) (lf 102265856147496) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 14027448519) (lf 140203773452463)) (node (node (lf 31338296188951) (lf 126458467762266) (lf 31338296188951) (lf 31338296188951)) (lf 106115288719529) (lf 122060556427466) (lf 8523849851)) (node (lf 106113677910169) (lf 69823350956087) (lf 8634112179769926238370) (lf 3326221)) (node (lf 101716705222821) (lf 55530236715075) (lf 4501501009324950700106) (lf 1105992)))) (node (node (node (node (lf 1335431) (lf 10201735192) (lf 1335431) (lf 1335431)) (lf 837765199746654370) (lf 963883583311200390) (lf 68726792478797)) (node (node (lf 5570224147) (lf 128655075131446) (lf 5570224147) (lf 5570224147)) (lf 12685090965) (lf 14832836757) (lf 1007733)) (node (node (lf 102814874558611) (lf 136355146301546) (lf 102814874558611) (lf 102814874558611)) (lf 4501284809600976371738) (lf 1826911) (lf 139104127525053)) (node (lf 125905424130211) (lf 140200551866543) (lf 1062975421309026468) (lf 3187075))) (node (node (node (lf 319495) (lf 1187936) (lf 319495) (lf 319495)) (lf 15906218149) (lf 129206375243971) (lf 15906676909)) (node (node (lf 1253525) (lf 117660629778496) (lf 1253525) (lf 1253525)) (lf 105015777091763) (lf 122610110881943) (lf 8121131109)) (node (lf 14832345243) (lf 35738222026781) (lf 140202699612319) (lf 140203773386943)) (node (lf 96218610196643) (lf 292766964886405152) (lf 1071984270166999206) (lf 14362386518))) (node (node (node (lf 1286277) (lf 105563317338136) (lf 1286277) (lf 1286277)) (lf 35737416605737) (lf 14832738507) (lf 16040943823)) (node (node (lf 118208171548823) (lf 16912449608) (lf 118208171548823) (lf 118208171548823)) (lf 31339772715033) (lf 53332287234073) (lf 4464643554372395663416)) (node (lf 10671579287) (lf 12953559197) (lf 6913040483) (lf 1157564759124410560)) (node (lf 26940786647049) (lf 9445602264933327044768) (lf 136904835916005) (lf 1187975))) (node (node (node (lf 1695879) (lf 119858042454056) (lf 1695879) (lf 1695879)) (lf 3959840787) (lf 14966972619) (lf 17248936169)) (node (node (lf 3246879176145877778440) (lf 139652607492186) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 136901614297257) (lf 122060489179290) (lf 8523833451)) (node (lf 864779649611399312) (lf 69823216705591) (lf 4280131071041755430948) (lf 3260687)) (node (lf 6789194545579406164104) (lf 13758931139) (lf 130307900334283) (lf 14630838362)))) (node (node (node (node (lf 1597603) (lf 12215001142) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 48933166964805) (lf 13429788191944442740780)) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (lf 103366442500244) (lf 14765719700) (lf 1007735)) (node (node (lf 120407194820755) (lf 139654620758136) (lf 120407194820755) (lf 120407194820755)) (lf 103916399583387) (lf 53332690034719) (lf 139104060407996)) (node (lf 11611218085) (lf 7084410014100092207262) (lf 4353927054535982596134) (lf 1187845))) (node (node (node (lf 1368199) (lf 15436226662) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 129207314800843) (lf 139104127590573)) (node (node (lf 47830433718291) (lf 126456722931776) (lf 47830433718291) (lf 47830433718291)) (lf 105015642841255) (lf 122060287959190) (lf 8121147479)) (node (lf 12684861589) (lf 68723839311917) (lf 1004422578034032798) (lf 1153061708313116862)) (node (lf 127005338443943) (lf 141300197744829) (lf 1908841) (lf 15301640197))) (node (node (node (lf 1679517) (lf 10201333784) (lf 1679517) (lf 1679517)) (lf 11879702697) (lf 15906513101) (lf 16040911023)) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023593) (lf 14564384921) (lf 141303956185273)) (node (lf 14966579351) (lf 16980091053) (lf 15772459235) (lf 3219847)) (node (lf 97318121824421) (lf 13356277955) (lf 136904835915945) (lf 11275395112))) (node (node (node (lf 927837191354318982) (lf 128654135607336) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466515) (lf 16040845519) (lf 17248919785)) (node (node (lf 119307817394325) (lf 16643981408) (lf 119307817394325) (lf 119307817394325)) (lf 16711688377) (lf 68725718605901) (lf 8255266875)) (node (lf 15235063971) (lf 106115691405495) (lf 4280131071041755185188) (lf 3227927)) (node (lf 8560118009301034123400) (lf 1026932878448541828) (lf 131407411962027) (lf 15301927012)))) (node (node (node (node (lf 303109) (lf 12886089792) (lf 303109) (lf 303109)) (lf 11879686315) (lf 3837319128084159971336) (lf 15906726061)) (node (node (lf 1243008891726479364) (lf 12483035194) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1499191) (lf 1761367) (lf 1007667)) (node (lf 981871590655615122) (lf 102816351084699) (lf 69825498701855) (lf 572024230805094462)) (node (lf 8412490009117514285188) (lf 9371810785588483047582) (lf 131407277777123) (lf 11275378728))) (node (node (node (lf 756683911430455428) (lf 16644186232) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 1053962173398221003) (lf 61030076833871)) (node (node (lf 47832446984211) (lf 139650862661696) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530070) (lf 1777753) (lf 8523800631)) (node (lf 1302559) (lf 106115557187741) (lf 53332690051153) (lf 141304359002305)) (node (lf 127005875298467) (lf 141300197744817) (lf 66527500755017) (lf 15704342533))) (node (node (node (lf 385041) (lf 136349643374616) (lf 385041) (lf 385041)) (lf 12953460909) (lf 8707854109071898132676) (lf 131407411994799)) (node (node (lf 7896026202252887867526) (lf 138552827412566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953526455) (lf 1794139) (lf 140754200363192)) (node (lf 53328528777241) (lf 35738356244535) (lf 15504007363) (lf 3178765)) (node (lf 101716705222823) (lf 15235342531) (lf 16712016041) (lf 12483354682))) (node (node (node (lf 401425) (lf 102266795671606) (lf 401425) (lf 401425)) (lf 12550824099) (lf 53331750395977) (lf 17248690353)) (node (node (lf 7969822186296669536392) (lf 128658162139236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 14832853197) (lf 563017031416119388)) (node (lf 12013887651) (lf 106115691372719) (lf 125909316706469) (lf 3350935)) (node (lf 129204361732267) (lf 47834058006599) (lf 1071986469458690218) (lf 15704580202))))) (node (node (node (node (node (lf 1335429) (lf 17046683655) (lf 1335429) (lf 1335429)) (lf 129204361715875) (lf 127007486173379) (lf 68726792478821)) (node (node (lf 1712273) (lf 12214599734) (lf 1712273) (lf 1712273)) (lf 12685041813) (lf 5839151171) (lf 1153052362061512880)) (node (node (lf 87421711769747) (lf 136354877866086) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 16980353229) (lf 563013732344234044)) (node (lf 55528357437477) (lf 105015911309487) (lf 1062977070778040516) (lf 3342701))) (node (node (node (lf 1613957) (lf 14630469649) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 120410416455883) (lf 139104127639725)) (node (node (lf 1220755) (lf 138550948364346) (lf 1220755) (lf 1220755)) (lf 4353683833214512447510) (lf 4353854988144777674774) (lf 1859763)) (node (lf 10805813403) (lf 855786745484361882) (lf 140202699612375) (lf 141304358887647)) (node (lf 56628540153895) (lf 292768064666533936) (lf 127008828350631) (lf 12885991488))) (node (node (node (lf 1286289) (lf 92369177608216) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 7315628109) (lf 69826438291503)) (node (node (lf 100615582834835) (lf 15435874376) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 48934106505241) (lf 545000433883349080)) (node (lf 10805829783) (lf 139100906021037) (lf 436900846807679008) (lf 141304224751809)) (node (lf 8486322024707295297670) (lf 9445602264933595545776) (lf 57731139051561) (lf 17046683653))) (node (node (node (lf 1695889) (lf 105564391079976) (lf 1695889) (lf 1695889)) (lf 3691405347) (lf 14966989007) (lf 9372022478413690945710)) (node (node (lf 48932092846103) (lf 128657491050586) (lf 48932092846103) (lf 48932092846103)) (lf 106115288719513) (lf 122060556427418) (lf 8389615723)) (node (lf 106113677893785) (lf 69823350956079) (lf 1876069) (lf 3162383)) (node (lf 128105521160357) (lf 55530505150531) (lf 4501492001575335968810) (lf 14362001415)))) (node (node (node (node (lf 1597575) (lf 11274616849) (lf 1597575) (lf 1597575)) (lf 1053937981860438178) (lf 1035941177349128326) (lf 68726792478765)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (lf 12416491669) (lf 14564237461) (lf 958563)) (node (node (lf 120407060603027) (lf 138554169589866) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 53332690034775) (lf 140754468831452)) (node (lf 11611185315) (lf 140200551866527) (lf 1062977070777794724) (lf 3219847))) (node (node (node (lf 581639) (lf 15301640209) (lf 581639) (lf 581639)) (lf 15906349229) (lf 129207314784459) (lf 16980484301)) (node (node (lf 1286293) (lf 119859653066816) (lf 1286293) (lf 1286293)) (lf 105015777091751) (lf 119311441649815) (lf 8389566565)) (node (lf 10805813397) (lf 68723839311931) (lf 140202699579599) (lf 140754603065566)) (node (lf 100616656707747) (lf 106115691421881) (lf 1044962122311188646) (lf 14630469637))) (node (node (node (lf 1417349) (lf 10201137176) (lf 1417349) (lf 1417349)) (lf 11215908654132681342992) (lf 15906480331) (lf 16040943791)) (node (node (lf 118209782161559) (lf 17046683720) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 66526963769369) (lf 545000433077911608)) (node (lf 12819095707) (lf 16980123837) (lf 7181475939) (lf 3162371)) (node (lf 3837174991453258285064) (lf 9445602263833815416992) (lf 128108608659625) (lf 10200743943))) (node (node (node (lf 1433759) (lf 11275075624) (lf 1433759) (lf 1433759)) (lf 1499315) (lf 16040714443) (lf 16040927441)) (node (node (lf 3246879176145877762056) (lf 15301640288) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 136901614297241) (lf 1810525) (lf 8523833435)) (node (lf 11208532131) (lf 69823216705583) (lf 3984965149814424109092) (lf 3326223)) (node (lf 8560118009301034123428) (lf 125907840311491) (lf 130307900334251) (lf 786439)))) (node (node (node (node (lf 873787397950718084) (lf 12482723857) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 57729796874309) (lf 15906726117)) (node (node (lf 12013756563) (lf 12482838586) (lf 12013756563) (lf 12013756563)) (lf 101167016476820) (lf 14497120404) (lf 974947)) (node (node (lf 120409073901723) (lf 139654889193596) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276715) (lf 69825498701911) (lf 1153060608667254972)) (node (lf 125905692598437) (lf 9371810785588751548590) (lf 4353900032388126785574) (lf 1089553))) (node (node (node (lf 1630343) (lf 15704342545) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 129207314768067) (lf 9298226494919463764140)) (node (node (lf 30238650343447) (lf 128655746220096) (lf 30238650343447) (lf 30238650343447)) (lf 105015642841239) (lf 118761685827734) (lf 8121147447)) (node (lf 14832345237) (lf 68723839311901) (lf 1144036915530088606) (lf 140203706269886)) (node (lf 127005875314855) (lf 106115691389105) (lf 66527500755045) (lf 15301910628))) (node (node (node (lf 1679533) (lf 125354526933016) (lf 1679533) (lf 1679533)) (lf 12953460911) (lf 14832738501) (lf 17114718415)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023577) (lf 136903762043033) (lf 141303956054201)) (node (lf 14966841503) (lf 16980091037) (lf 15369789635) (lf 3227907)) (node (lf 101716168335525) (lf 13624713411) (lf 16712016101) (lf 12214255623))) (node (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 8781650092566125297862) (lf 17248919729)) (node (node (lf 6789122479188201341064) (lf 16912449632) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416524441) (lf 68725718605853) (lf 8255135803)) (node (lf 11476983971) (lf 106115691405487) (lf 128108474425541) (lf 3277079)) (node (lf 8560118009301034107016) (lf 1630279) (lf 131407411765419) (lf 15435874311)))) (node (node (node (node (lf 565253) (lf 589841) (lf 565253) (lf 565253)) (lf 11611234469) (lf 3837319128084159954952) (lf 139104127639781)) (node (node (lf 86321931657363) (lf 125356808634426) (lf 86321931657363) (lf 86321931657363)) (lf 31339772698647) (lf 4353854988144777773126) (lf 811091)) (node (lf 981886983952629915) (lf 855787295844221098) (lf 69825364451415) (lf 572024230804963390)) (node (lf 1368103) (lf 9371806279240076607646) (lf 128108608643271) (lf 12214255621))) (node (node (node (lf 237585) (lf 16912449553) (lf 237585) (lf 237585)) (lf 11745452199) (lf 1053962173398212802) (lf 61030076833839)) (node (node (lf 47832447049751) (lf 14362001480) (lf 47832447049751) (lf 47832447049751)) (lf 828762948696850582) (lf 53332287348809) (lf 7986798679)) (node (lf 4228128799) (lf 139101174472891) (lf 53332690051105) (lf 17249067257)) (node (lf 127005875364007) (lf 141300197728441) (lf 66527500754985) (lf 15704563818))) (node (node (node (lf 647185) (lf 138548666662936) (lf 647185) (lf 647185)) (lf 12953460905) (lf 1695823) (lf 140203773485263)) (node (node (lf 7896026205551489900678) (lf 139652339056726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416639145) (lf 122610379350219) (lf 140754200232120)) (node (lf 53330676293661) (lf 35738356244527) (lf 15504007331) (lf 3195149)) (node (lf 128104984289447) (lf 15235375299) (lf 1117020816129425576) (lf 12885426183))) (node (node (node (lf 663569) (lf 105565330604086) (lf 663569) (lf 663569)) (lf 12550824083) (lf 12396576851988690042896) (lf 1153052362330144976)) (node (node (lf 7969822190145161576584) (lf 136354743648356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184553) (lf 16980353243) (lf 563017031416119356)) (node (lf 15235113123) (lf 106115691372703) (lf 130307766132933) (lf 3178821)) (node (lf 102815948431523) (lf 56630151028807) (lf 1071986469458493610) (lf 16643981319))))) (node (node (node (node (node (lf 1597573) (lf 17046757502) (lf 1597573) (lf 1597573)) (lf 129205167055019) (lf 127008023044291) (lf 59930565189709)) (node (node (lf 1204243) (lf 125356540198966) (lf 1204243) (lf 1204243)) (lf 12013838485) (lf 5839151123) (lf 1153051262549885104)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 4501284810151336230954) (lf 16980353181) (lf 141304224653533)) (node (lf 95119098552483) (lf 105015911309471) (lf 1062977070778040484) (lf 3285391))) (node (node (node (lf 73735) (lf 14630920282) (lf 73735) (lf 73735)) (lf 15906250925) (lf 129206509478091) (lf 16980484325)) (node (node (lf 10537345173) (lf 139650460008506) (lf 10537345173) (lf 10537345173)) (lf 4353710855362368028694) (lf 4353854987594686316566) (lf 1851570)) (node (lf 10537361557) (lf 1548349) (lf 122610245099679) (lf 141304358887615)) (node (lf 56628540137507) (lf 292768064666533920) (lf 131407143297191) (lf 1089608))) (node (node (node (lf 1417361) (lf 100065759117336) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 14027432139) (lf 16040943847)) (node (node (lf 118207768879251) (lf 15704342600) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558553) (lf 66526426882073) (lf 545000433883349048)) (node (lf 12819112095) (lf 139100906021021) (lf 436899747296051232) (lf 17249050817)) (node (lf 1384489) (lf 9445602264933595545760) (lf 66527500509225) (lf 17046741118))) (node (node (node (lf 1302663) (lf 11274879016) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 16040730831) (lf 16040960233)) (node (node (lf 3246879176145877778452) (lf 136354072559706) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 136902151184567) (lf 999920078253801626) (lf 8389615707)) (node (lf 725166411895472272) (lf 69823350956063) (lf 59930430971941) (lf 3211535)) (node (lf 128104447385737) (lf 55530505183301) (lf 131407546245323) (lf 14362402902)))) (node (node (node (node (lf 1335443) (lf 11275477032) (lf 1335443) (lf 1335443)) (lf 1053944578930204834) (lf 1035945575395639430) (lf 68726792429645)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 12684927125) (lf 14832672917) (lf 958547)) (node (node (lf 120409073885339) (lf 139653681234026) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 53332690034767) (lf 140754468831420)) (node (lf 125905692565667) (lf 140200551833775) (lf 1892455) (lf 1089543))) (node (node (node (lf 1122439) (lf 15302008932) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 120410416439491) (lf 16980484269)) (node (node (lf 1237015) (lf 12885688384) (lf 1237015) (lf 1237015)) (lf 105015777091735) (lf 122609976533143) (lf 8523817079)) (node (lf 12684894365) (lf 68723570860077) (lf 140202699579551) (lf 140754603065534)) (node (lf 127004935774371) (lf 106115691421873) (lf 1071984270166769830) (lf 14630821978))) (node (node (node (lf 1679493) (lf 117657945423896) (lf 1679493) (lf 1679493)) (lf 97318524526761) (lf 14027432133) (lf 17114718439)) (node (node (lf 100615985488019) (lf 119861129461846) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136281) (lf 66526426767385) (lf 544999333566283832)) (node (lf 14966579355) (lf 139101174472877) (lf 7181492323) (lf 3187075)) (node (lf 3837174995301750325256) (lf 4765294659) (lf 16712016103) (lf 10201653272))) (node (node (node (lf 1695903) (lf 125355600674856) (lf 1695903) (lf 1695903)) (lf 1532083) (lf 14966972615) (lf 16040927409)) (node (node (lf 101715094462613) (lf 15435874400) (lf 101715094462613) (lf 101715094462613)) (lf 12953526441) (lf 68725987057755) (lf 8523833403)) (node (lf 11476967587) (lf 69823216705567) (lf 4280113054993776934948) (lf 3227925)) (node (lf 8560081976655523119240) (lf 15369543875) (lf 130307900137643) (lf 1106016)))) (node (node (node (node (lf 1089541) (lf 12483436602) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 3246987285079943315464) (lf 16980484331)) (node (node (lf 801725406134829203) (lf 117660227125306) (lf 801725406134829203) (lf 801725406134829203)) (lf 103366039732372) (lf 14765555860) (lf 974899)) (node (lf 120409073868947) (lf 105015911276699) (lf 53332690001951) (lf 2089087)) (node (lf 15369314469) (lf 9371810785588751548574) (lf 4353927054535982366758) (lf 1187973))) (node (node (node (lf 40134926082057) (lf 15704662122) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 981897982156300482) (lf 1957999)) (node (node (lf 47830836387863) (lf 136352327729216) (lf 47830836387863) (lf 47830836387863)) (lf 105015642742935) (lf 999917878962077846) (lf 8523800679)) (node (lf 14832607389) (lf 12953559227) (lf 1144036915530023070) (lf 141304359002361)) (node (lf 100617059360931) (lf 141300197744825) (lf 57731273498697) (lf 15435874309))) (node (node (node (lf 918828892453732484) (lf 126454038577176) (lf 918828892453732484) (lf 918828892453732484)) (lf 106114751766697) (lf 15906480325) (lf 17114718383)) (node (node (lf 6715326495144419672198) (lf 128657222615126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279021593) (lf 16711884953) (lf 136904835801273)) (node (lf 8191210140627843104918) (lf 9298023808194401632412) (lf 15369789603) (lf 3326211)) (node (lf 92919941079177) (lf 15235326147) (lf 15638241449) (lf 12214919222))) (node (node (node (lf 139273) (lf 138549740404776) (lf 139273) (lf 139273)) (lf 12282388643) (lf 1712209) (lf 17248886993)) (node (node (lf 7969714099905612644488) (lf 17046683744) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622825) (lf 68725987057741) (lf 2072701)) (node (lf 12013854883) (lf 106115691405471) (lf 128108474425509) (lf 3178801)) (node (lf 1400875) (lf 47833655337027) (lf 129207851638955) (lf 15436144742)))) (node (node (node (node (lf 1122437) (lf 1187912) (lf 1122437) (lf 1122437)) (lf 12684992683) (lf 1663051) (lf 130307900350669)) (node (node (lf 10268876947) (lf 126456320278586) (lf 10268876947) (lf 10268876947)) (lf 2287648496959042666518) (lf 3468384250458863616022) (lf 811059)) (node (lf 981886983818403986) (lf 855787295844221082) (lf 69825364451359) (lf 572024230268092478)) (node (lf 30239321546787) (lf 1581121) (lf 128108608643239) (lf 12214902838))) (node (node (node (lf 368657) (lf 16912621692) (lf 368657) (lf 368657)) (lf 12819226795) (lf 1679437) (lf 69826438324303)) (node (node (lf 84022336846697872777953286) (lf 14630469704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552431766) (lf 66526963769431) (lf 7986798647)) (node (lf 6375612447) (lf 12685107373) (lf 436900847076180048) (lf 141304358969537)) (node (lf 6715398561535624495238) (lf 141300197728433) (lf 57731273269289) (lf 16643981317))) (node (node (node (lf 9961593105864873607174) (lf 139648178307096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7084346957107568115856) (lf 7449862223) (lf 140203773485231)) (node (node (lf 7896026205551422750854) (lf 14630518874) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639129) (lf 122610379350171) (lf 136904768684216)) (node (lf 53330676293657) (lf 69823350956091) (lf 15772442819) (lf 3244301)) (node (lf 128105521160359) (lf 1017924579749298371) (lf 1925227) (lf 12886007872))) (node (node (node (lf 1187977) (lf 12214403126) (lf 1187977) (lf 1187977)) (lf 12685090995) (lf 14027448525) (lf 1153052362330144944)) (node (node (lf 7969822190145161560200) (lf 138553766936676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184537) (lf 14832853149) (lf 563017031415988284)) (node (lf 8338730055520019054755) (lf 140200686117047) (lf 130307766132901) (lf 3342663)) (node (lf 129204227498147) (lf 56630687899719) (lf 1062978719843958954) (lf 16644104312))))))
set_option maxRecDepth 524288 in
private def p2453387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134436e49c385e61b6a4e0c379127126fe28584b2937b09b416d82ba9377149c25c49b984ba0f324dbc43509d526d617e89b384ba07ca4d8c64f0e5926be1a78056935b09b416e82bc93570fd425a49a985ee1b7a4d3c5250971269627786fe934709e413b801493430b9c36d499f8e761c324cec2e70db9266e2e586d893331874387499785e626563a486da9327193c3424991869a0f324c7c26d05c20af24c6c54b0ad5262e1a480569303112c4c0478189a212ca3bec7810f161df24c4c5890b0e115c315805692e311c44b84987841218024c2c6470c0125fe357871a92f3153430285e292e3091c039496d8e7a1cb249fc55d002917a62f488f10dca23d437588f712e224fc4b6897f12e217a447886eb11ee1b9447a86f111be20ac3f787b1068e0d1402b898509ce10944bc8734930b17a4478896d12fe1bac47b830f0e6925b62f488f10dca23d437588f710561bc446f897f0fde25b41c5897692ff17a447886eb11ee1fbc41586f111be25fc32b896c930706942c9497f92e217a447886eb11ee1b9447a86f111be20ac3f7897f0e4e25e423684e7061e1c424c0c44d0e1925fe2f488f10dd623dc37288f512fb1ce43984979871a0e2c03949718bd223c437888df0dca13f447a49518aba1a9a498c5570d4d06a639c80bd8caa1cb205dc0bd0176069c0d485f5926200022f4c5e90bea23da4a6c38d0a5e1cd22f4c97111ea17a44a682070412080441587ef0f621bb44a888df086a10cc216801500e6015c08b827d0a0625d22fac97111ea25342f485f5040e20ac3f78979071a01cc235897b8e721cb24bcc94d0bd225c447a85f512ef1ce439749718bd225341038209040220ac3f787b10dc61b9c47b88df086a10cc216801500e6015c4b8811704fa0e3409b831e92eb0c7c0aa84e492e317a44a68207041220ac3f787b10dc61b9c47b88df086a25b400a896f822e13924afc0b90545253e0d282a08ecf02e425045e9929a081c100882b0fde1ec42f4876711ee1b8c37688f511be045408b810f00e6251c31180570bf2140423984e28ecf17a44a68207040220ac3f787b1129e23d437388df022a045c087896d0ece251c02b84e312bb11642fc494f8bd2253418c895e8bd325bc4a6895d129e13ac46f86ed11ee1b9c47a85e912e21c1c396497192ba253c27588df0dda23dc373895b11e925be4a784eb11be1bb432488f68bd325bc38985e90e6925be18a87130bda1a9a4a7c94d0402081c4a788df0dce23d44ae86ed11ee25bc4b889738c2e17e24b8c5e90e4a1c3a4b7c6a50bda1c3c394831e92d70c54353494f90561fbc3d884e912da23dc37188f5129e140c02b495d929a081c41587ef0626257447b896b11ea1b9c46f84eb12db14ac294807292d7257447b894d061a257a4b4c5590d4d257e39c86490e5d25764a68313040220ac3d886e30dda23d446f834712d1253e28084e8929b20ac3d8894d129e1a94191895d12be23dc37186ed11ea237c1a3834512d313a44b1c50100ad257e4ae894d129e1a94191832510561fbc3d8838d07161d9c03985fd12ce23d437388df0a5213aa4aec94d129e1a94191832510561fbc3d8895111ee0e341c58073084e10cc4ae494f929a20ac3f787b1129e23dc4b487670c02258c191832104f609f44af801492c71fbc415894f11ee25a43b386010bf625343d8896712c623d437388df086601cc1c58953064925a64a788f7129a20ac3f787b1071a0c84192827b04fa00544b185ff12ce23d437388df0a5613aa4b3c3470c45258e41587b1086a10ac4aec8df0dce23d41a3834500ad253e4a6882b0fde1ec437186ed11ea237c4a7843512a20c8c4a9c27b04fa00524a8c6e311ea0d1c4a9494f8bfe188c28184e8929b20ac3f787b1129e04a44a68115022e251c4ab876711ee1b8c4a988f50c4625424abc5fb0c0208b42268056929b253c094882b0f62237c4ab86e71299253e41587b1129e045c08588df0dda1b9c47b88f50c46256e39c870e929f20ac3f787b1128e258c08a810f129e005413d831d12b617ec3008623086623d403986e312b9258e4b1811b0256237c37388f512cb185c389496391be1b9c47a86ed11ee1ec43f789471056041c3118958929f20ac3f787b1022a043c4a484350c46180447a86e3129d2586121817e92bf20ac3f784350862237c03986ed12bb0e2c47b495b829a20ac3f787b1048e01cc32e846d11ee254437186ed11ea237c087862292af237c37388f512a220ac3d88129068a015c225895692b319242fd495791be1b9c47a86ed11ee255639c870c92a720ac3d886e30dda23d446f8345085a015a4a8c82b0fde1ec42ff85fd0abe158400a81170222237c376894f91ee1d9e32f865d00e51d763b3875380861d4c3ae494d8c4623d24a5c1b304911d363a680009293157c21a85fe928f157c2b08014928b0004021874d0f161d6a4a1c62f00ad250625d86c4927f1ce438846238c4a188c02b493d886624ee29484e2927309bc19b831e926f1a9449149358d760dac38d49338d7a1642498c05f0ea21e343b3492f8ece017a496c2c90d8d24ae13186a292530f5c1ea85f88d9f1b3c34486cc924f0fd42ca4925819a12d2491c1b50b5924862d282c0923f02ac24a491d90fa246e16988609233246446884c91179246625f84c31181245e43f84c31101) (ReplayFast.packedGroup 6 0x16cc2e181f5101d2b2e57e832715d22b2c301848b15ad2bbe2b186a6959720ac1938ae916160264577828f069a206c0af881f09762b2c58a880e961720dc3798343102d2bbe1938ae90e86072c41b854d15de2c1e2d9856a95df207c0e588370a9a2bbc2b54b0587fe2bfe31c859095df159404280830b6e20cc56c8685159a18dc570884295d320dc1d1883e95c3145438c43a38d5a2ba20e5c4bb03022bbc41d8aff160e206c5858b05101e0e8c1378295052202641938b191046135c40582d1162202bc05c81cb10250e8e0c08b050746135c40543a39036203c40b8b0d01322c64411818109760b445888ae1015e02e41488813064e072e15d8359161e0b4407681cb07452c6625d84d51056207c4058b1782be2c5601b8b1385a203b2586c181010201fc14a829904c209b41938813058a0d6c15182a1015e072407a83a3161e202a585cb0710362bfc577883b05860b8417c881310162c3440b835b04c62c2c1514b118976039c587c15f10552c36577883b160e206c13782f910160bdc40786d70daa0b0c0c085650976020c415881f02be00dc0768099052e0d0c54d4b0b81722bf2583caef10760bcc577883b160e16cc4ca4b0795de20ec4ca818115de20ec58285650106020402480470da20f341e5834d0c6a173c5834b0984c60a8a583caef10761b444078aff106e1534042808300ca018c41986830c6e19942c9837f034a204a582c08300fe176c0fa4b03864e2c06170826d05212bfe577883b0aca2b6457ec4d110452be63558af38d622be2577c4bb15de206c355818115f62bcc4198af98b6a1b12579c6ab15e61b2c16182c905a62be44094af38d56020c03f85b30b862bcc4074afb8aca1abc358884310662bec36785b315992bee35a88130d6220cc16182d315f3203c041807f036a07aa57ac6390b252bc616d83cc95df0604578882315ea203c2e18aef0d5e1ad44218813142603344058af785ae1b3a57ac08300fe2bd435886b51066204c0da82e303d52bd6355808300fe1b142d98af383ea0b0c3644af18d56020c03f86b315de203c36285b3158207d2577c6ab0b861b12574c6e515d12bb61f3856887c70f8c1fb841895c309841368ae110252bae040807f00c21f2c055829501ea09cc13680de95d3181437e4ae7834a1652572c27104e60052571c5cf0e861b6a570c35b12bd2b7e042808315bb180c3434adb959a20ca56cc6b90d7a210c41985cf15992b5e3a1870c95ab1bcc495478d817203aa3a8c78d0ea12b4e0ae875d8eba017a568c4ed159f142c2a04acd810a020c02480470c9e264c31a86809597020c03f86ab1076176c564c2f703e92b1e0af854493270214041873913251d6e3ad8042958b153404280830c061a1c32785b30b2220ca561c3270dfd2b0616189dc957f0de41e44abd83e606d44094abb85ae203a3a7c2d50d911d363a7874c95730ffc24e4ab786fe0f2a55ac54d156718142b442b182da0ac414a49c98e8e2ac44d7862d13912ac6388870f0a0e2852557c09301ad2ab61718aab836a07ca4d7c351135d2aa6229844f0b092a9e32981b90b552a9617182b89547260421b4a71881229c2550c013080e16a42d68653037d2a7e3298684953b193c4194a9b808e012404286350d0d2a6646685c512012a5e2a88588869f0d3c317862d12c6015c54ac3510e210d3e386870f069e258a549c03701d92a4626888dc951f2a3c46285c510e12a3e2db85b910cd258e2818962951b11b4230868495170e0432b873295130dfc3984a87869a0a4a542c2d30d9d2a0e26984b4950306740e64a178986285a53fc6ed0e39250e0988459128529f612e83c484af095c0fa4a7b835a0af253cc6b114ef16ec3624a758dde1c72539c5b30d8929c632885a894df16cc3634a6d8c6e1c62535c4bb0d9d29a62e386ce94cf0dac4f44a658f7618143d94a638b861b1a530c2f90db5297e0ce82bc94bb135436f4a5b86c60a8252cc64912d9293e35d8a4e94af175436d4a5586c627a2529c3ff0b29294617c86dc949f0d8c38e4a4d832e175c2c34a4b86be1c72524c62f148f0d4c3874a3786aa0d4c51b4a4587fe1642521c5530d4d29060528117012d28fe35786c4947b065c2eb8a3b8aa618542c34a398d5e1b224f1c2ef13c526e617789b8946f18b402b4a3584de0cdc148476d85de09741e1475980be1d643b64a3386b227a2518c3590e3928be08b84ea945b0f4c2064a1b8d6e286a515c2e10dbd28a60af80ec944f0d0c3894a25822e0c92511c62900ad28862de86c6943f0d343884a1d8d5e1c7250dc6430e31286630a8680942f1acc3624a158c5a250a509c37f137928462a58590941f0ffc2b9c54b0b2915b62b6868d0ae5283628a871c93bf0dcc4ef4a0b836a16aa504c27507120c7a503c52d140b19843964a03836a26b2500c24300e527fe277854093fb173c36c49fb87ea16424fcc2e10db927de19683a693eb0bcc36e49f3864e0e9a2ccc6390b3127c613182a093df142c38e49ed8d6a27924f5c1550735117e38e845f0e3527a628a89e78d721c724f2c6a90d91278e12e83ca93c30d0c18f49df84ea0aea4eec6b30d91276e28e871c93b30fc402b49d784da0b8415d49d5865a1bfa4e9c523086613aa4e8c3eb0921273e3198056939b193c39749cb880e12e24e4c5050e19271e26886de938b)) (q (ReplayFast.packedGroup 6 0x20c3428b8d8b662e1e3598b8c967713b4385882315ba2da45c1881b107e142c0428083167620ec5c38b8f0d092e1e41f8649171e20fc41b86e50d522e1a59dcb3b0c6e193c5b988331722203c2ed8b9297231b040d28b9117271b6425d84d710162cac4154b918b66164a59dc6c1010a020c34285b316752e0e41f8085010602045c183cb079a1cac1bc83270d06205c30186e90e012e3e2d986c10d522e363628b8b8986207a5c1c2c305e60bc45c14705810a020c37f87050dca180c5c2c8370c921a0a5c1c83b10161aa45bec4c713b92dce32786491066153c41b4b698e16019403084fd0a652cee2ed85cf0baa203c419881f105e06945074add8e16019403085388e172e0c3858b7d138a20ea385cb8316762dcc3858b69107e210c28584ed05862e1456e883a97131b8c5c3c08501062dda56ec6a90dc6021404186c70df616cc56e4b859026134436c8b850baa20ba077c0610f9603bc04680d6970b1ab4371808301021c74527835910362b0c1e44b8396761c2c5b4850b16fa20ec41f87491026210c3718b81949e206a5bfc26f063d2df64158b3b10262db43858b69107e2dcc5bcca6f13c92db6040807f05860b3c40584d316b12cee385884316d220fc3718b730a1613b4042808300ca018c3e5879716da20ec3548b790586249c40d8b7b16761b142d986ff0df60c9c301868104da0a4c35380a5127e251c3324b7b8dc6020c0408a3107952de63858b69107e2db441d86a910861b8c5b984ed010a020c4f286c70b662cec5bbc68716eb180c37d4b3b89762db441d870b16d21d2c4158b3b099a202a5b6c50b09da13445b6880b05c21b744158b5d8e922d7440f4b738e16210c28584ed0d5e1aec35b883b102620cc268881f16da202c41584cb0b9e1b645b8c74916df2cac40d4b6d810201fc0668b6b85da03f25b4c06500c213f429b4ab78106020439d8ab696cf09dc3534b658a9e16424d5c0af13552d8e13a831c95b30fd456c4b618996151a5aec81b16ab057c265854096a3029414b4927810201fc16182c905aa204c40580cd09a603f2385c04500921494284882b010a020c39c892712b61a1c5aa85b30e16206c5ae8b5110761aac41785d7103e203c26482d30d992d7e0668a8296bb2d7441d8b5189a217545a886dc96bb29cc537c4c9103d249e02280490a4a142439c882b124e20ec53786b50d62204c41989930c9e17442d9872f103e203c1bf8b5b89922b6e542881a94df011402485250a121ce458f86030c4e20bc493883b15b61aac415808100fe1c2c40d8a6f0e9e202c5acc0ab01fd1d3e266874e95b71aac0e58ada94df0b0c02280490a4a1424313882f124e20ec3558a6f13262d5e41985b50d8d29be161883b0d5629ba5a5c0ab0605249e02280490a4a142439c8b1f09a21b7436c8b4b0cce249a5a5c4d10db2199c2e7872f10662d2c35f881296ab1ce404280830d06193c41986bf0d62204c41d84d113f12d4e1f0849496a301243cb827f05161a9c24a83d707e5249e41b86d90b9e20cc2a785db101e16cc36e82c30e5e0d645a58813034a249c25a8b4f815e0a9a5a6cb330d4d249e4938832969701943e582af055612d435383db08191c2e0248525008a142439c882b010a020c0408b4b168e1a0c39785b30e16189c1ac837f06f20f344178813102e0b0c5a68833168a20ec40f86ab09921b2a5a6c26305860bbc4a7880e9697149402280490a121ce404180810e560d341e445f38be60c925a4c4d514a12d1e04280830d0a1c1c3404b45810a020c3a18b438b9e1a125a0cb0d105d2cfe3018568967b152c3514b3b810201fc06682e501f92ce62ac85f8966f020c04082c30592264440d4b358d7a2ae2599c00f0022158a598c5b315892cbe55c881e965b06944074b2b82be150249fc7cb0f2e156c49f4b29810201fc16182d501fa202a593c6850d0e193c31388330b6a20ba592c8130ecf1b043b34b2385f203fa590c6dd075a018c030834313f20e4a58fc0850106192430b8682963720dc37580850106012402387430e3218d431b8680963318142b54ac5958a207a56fc1730d4d2b6631b8590959713f42714ac5839620dc2a68ac50ad620dc042808300ca018c3018acb0da2173c3328682958b2b7c2b28ad9039620dc04280830e7a1b6c2e7883307fe263430186830c6e2b1256fc1cb106e153436a86d715be15aa574c2eb05792b2e3028adf0e8620fa55ecabd101612ec26b84d31076208c40f86ab0d6617043624abd8396159425d8085010601240238ae9159620fc31a8abd10762c642d98b1b0d0d2c7617b86da9637134441185b31056021404186810e7a18dc42188370dca159456c8ae0963320dc2a681cb107e2c3e356856a961729144194abd907e1ab441b854d15b6210c2b586af0d5a16cc2e185b5101e20cc364808300fe0b0c1678abc95b720dc2a685650ad616cc2da8ada95972c2c39c8acb161d2c560dd85b0962306ec2d64b0b95962c2c587c48b0e212c2e42184bb16152c362e0881e95d32b2c25d88370c06181441f895b10862ba4585c7430e8e20ec40d86ab0d5e1d3a57dc43909d52ba65658603106e1814387883e959720dc25d8acb10762c2c302883f051e0a2c5748afa96172b2c41d81cb0d5620dc2a6828f05162ba42b54afb8d560d3440d82d515f61b2a574c08300fe) (q (ReplayFast.packedGroup 6 0xb1c55689f7102d2ab65c783250d4e17dc275493f9046249c41d870509a21e0425880d3127d268e2ea86de927f1f2c0328aad080e24fc4d186a6955b10341ed8bac924f208c041807f1682210c3578bdd107e1aa45b68b9517c21b142d989271786206c4198aad101e2f8e2e3881e97c32db45ca8b41108620fc51cc6a914712e5638284bb0966033440584cd10552db6409883f16da2d0442186a90d5e2e544154bdf814a0a4a5eec4fd06792d1e57c883292a71a9c2fc85fb086a05ec4a94b41867a13f441f86a90e0a20ac5a08b4697b300440488afa9683021404185b3178620cc327868117b218545a04bd9959a15445ec8acc968f2f7435a86b1102620cc327873506fe206c4938b4697bb1b1436384bb099a2db42598bdb901603344094bd98d4e1c1403180610c9e172439a872d0b561d045b482b307252f5e375871a97ab17dc1924bd3832e07aa5e8c061008a2f3e04a811893471e5c3e589a2979b15445d64bc98022101c06b84b8976f19643964b9f8d621b125c6c7970f962b943534b5b85f60f0a5a3c81f16431324367433d96b620bc590883b0d562f244158705067a27ec42186af103e2c34597c4c90d8927ee39c89b0867b2c8441d882b104e20cc358833d1046120c28684bf165d0cf65e48b8d168e18dc590883b10661ac45ad882f0a9616d419e870513f612c25c6c833173e2c8441d86b116b620bc3558bc910560cf441387050e121ce43a38843103614445db8b8d10452ede41386ed176e1c725cfcb21107620cc5e4882b104e2f344218b2110761ac45ad882f0b6a1aac5e4882b0e0a1b1c3628b9f097e208a5e6c6b10dda144438c8bcb810a020c31b86390d06185c41b4b2197920cf43828bcb179a210c39886d90e5a199c590870e979b2f2441588270a221bb45e5833d179a27f441986b70e312cb62d985db16592f3604280830c6e1a0c5a28617106618e441b4b3d89062cf25e5c743179129fe2888a7e979301140248508978f1bec04280830c0618143408647106d2f160d785aa96b701140248b5b0a112f0e2dd881e97830ecc1484bbf8c6e1c6a5dec35905712e9e1378a4296e7133c3674b5b96e62ecc41d8ba7168e175c3a385b31056207c5ad880e977713245424bb98906143425f849c976f0d64030804506c60d7c409881704ea0c7c08d809109652e9e5b9808501062e9a596cb2d0b252ed613786a692a7254c1054ba184e61a9a5b9c637104e2dcc3248647108620cc5d0882a9767189c04280830e862ebe2ea86869743144435b86ed0e312dce3138637104e021404188370de22dcc2e4864f0d0e210c3a1883b10561abc5ccc5110e312dce03180650cca20ac313808501061ce434385d51076207c26485d7101e16cc4ad834d15b52c962a881970b9a1622585c35f0e352646041808105e626423b4c76900bd2ae631b864f16e62c2a366c5c90b090cf625d8827010201fc022804910561424245833d157203d426b82c3103e20ec3668ba110851b3626b883b09a6208c37684bb0a1a1acc38c8637168e16cc3664ab990561c144058b991076134440f8823090614345d78b2510861ae425d8ab910652c963a1850d090612ec2e786db05c22c925d7c4d11046207c25d87370e5a193c59a8832974b189c4ad4b27810a020c2d98b2697332e6442187050d8612ec40f8ba509b12e66405882b097613b4288881f010602042a0815f10361d1c1a683cd13720b0c534880e867b02bc5cc8843175e0cf25d8c48309412ebe28884bb09a62eba19ecb9910861bb428880af09760cf45d7c82309061ae4250433d901612ec27684d1067a1d1c5b7433d907601843e5833d175a2abc3534bad84da1a9a19ec8430d5e1e5c3e5833d01a624fc4a38833106e2eae31c8718974f189c341433d90861abc03087cb1026035c0078091067a2e9c40b8ba986d61c725d3c6a513c10cf6352806300c2011c1cd839d067a0c8c38785ed04192e6625d87051732134440f883b174b2e7c5d04ba38d5615aa5d0cb9d0d9d2e7e5b6892710262e6c40d4b9d8b6616ec4c98832973301843e58823090614345cc8b9d0d661af441d883309ae1cdc06c87310e5a024c15786a70b361b6a5cec823015e12ec2504b9b8e762a225ccc8230a1a120c05784bb10261b042504b978d822de6241850d09412dde5bb883296d320ac41f8b690712204c1bc881b0e4e1c144b6883b0d6a0b245bc4b9594de1b225c7c011022e2bea5b4cb690e0a2e3c5c9c6490e692e3e5c78b9184de0c725c7c063008e08340be817b0d4d2e0e21a8949063613aa5bbc551105d2da639e8709107e0c9c41d870509da1cd43548649106e2cee37286fe95d713b44ea4add810201fc17c84d716b12b0605784a493bb120c3b3470b901602ac17880fe8e0b2da441f8add0e16208c382873d0e8220ac41d881b097e277440989ed859227b24eac6e913a927765b48add0e0a1cf441d874110561c2c41184bf0e4a1ca44ee883f0d522b024eec83f0d52206c41186b30e9e202c41f86a9104612fc04280830f9601240238797171a277434082d3101e09b457582bb0d4e065c06289470c691c165b4883f15ba1c2c411850b09da2e0c40d8b3b10262ddc41d8b930baa20bc3568705064e0b844fc826d09160a4a5bbc83f010a020c3548b8f0c9220dc3728b770d522e325c7c6a9010a) (ReplayFast.packedGroup 6 0x5201ac035002900ce0198014805f00bc00a406b80d60052018c0310029010e3bd804280031dec000405f8f0e017a3abc7870ead1d563c487548ed71e243b947638f121dba3b0c78b0ee1017e3b5805e80871d8c021475f8ebe010a3abc761008500063ab80008eab1d5400049878ac2261a596c6bf16592a860068aa0817700a405d49438102250a60dc03518352d3604a8b4c979300345e4434f8e8e0d3a1b8c6bb06e1307e35d8c1e9847154c62e4c1d8d8230725aec6b916b928de3138a36856309dc1584a9b81062a6a533c6ef14cd16662a7859898231abc3634b2784ee308a553c2e51821278613789e095171ce459349858e822a2a200c55d154d030601480c0849b01ec126409b8ab2261200cc0190135030e01480c2817f00a405f43e9805a100200ec01d07d111f603e847c92f31b944bc4c7b85e628d2618c2ef1861114e04284529433172450c4a2d806a28b258fc739163d2abe0188aae881700d4205440f806a103a206c035081900ee017803a89030214240425f8106097a0b5c08102d500e6017803882cf02040b34971806a25c206bc03101ad036601880d881bb00c406e40db8062036a0dfc033037d037e01880de82d302040b441c38066070a0e2c0330389070601981c087e700941f9419b8046066a61ec08118792f1e2248bc698f309d46174a338dc628ca63bc43309c52ae61ff851d09062ae263ac6170e1d31ce23984650d0931c633f84670d0d31be26686ce98db1b8c4bf4c6b8dc61c6a634c51d0e31319e17e8c3698cb06542c34c63824a0f1a630c6a50b55317e26686c898bb187c2fc84490b09316e0a7831e92871c3c4a1871098b3186430d805698af080418e47658eca017a62ac4270bf1314e110820c96cb0ffc5b2437186e2314628d871c989f05bc18e4c4d8906127261dc2fd1875312e2ec86de98931b8c37e47518ea20002623c17702ea0c72622c6e709de1bea621c21d063931061f0856e987f149439a4c3d828604940b34a77898629da61dc7491873176c36d4c378bb21b6a61ac5db0dbd30ce21883de9863065c51a4957864a0c740948956944718ac5114c2f836a0ae2616c9350e3630ae1af887c985330a435d86c111b930a644086b91121309e35986b51101309648486b911a9308e0dd82c0984313f4388839789ca138c11681291302015a1cac39700da0e5260fc3710a43148438e4b118aba2c4260ec0b9098a128a60dc40b08c611c43404c198482083260bc5070a0a015a60ac3bd07660ae2609c155073130461be80c90575303e450832d11693036012858888a7114c2404c0b8a9e164a604c263180f0d6c15044138bb62c72208c413082214fa602c1810399300e0c585869803098c5ffc6bf129d2ff601b841897f7175459b4a01806628025fcc65717ef0e2c3974bf58a5a06a25f9c021004a12525f8c4d109252fbe1c8852f0e612fb63ff807297d7054425c4be989061a8a5f3c54b0a9a240a5f2c12909d12b563608ad48ecb1e2c3b24bc787aa10e25c4c0210266285251bc7b5146d2e1e1ff8b7b8a1a2ae25bac09901d12dc60108025092d2cde26886d8955b2ab42f5883b105e1aac2f88b8710752ab64198b3710862f7441785eb10761c14042808300c601842d985c3101e193c56686850e6a15643a085ab036a2ab259bcb3710552dbe35586c4966f2f742f5883b106620bc35585f10d6613b425f86c5107e1b8c41d86ab0b662f1a55bc73b05862cdc55b881296370e241604ac5862e046255cc6bd093926460d28596928f1d144c845eb867a13f4415883f0be22c6c41986bd0e0a13b42f584bb09ae202c40f89470b661b5c36885d5105e1ab45628a59108614545bd8b6e928f20fc55c88430a2a2dc404280830d0e2e244a386ad105d2ae639e896d0db61af455c85bf05ee203a2f5c33d10562c6c2f8870509da17ac2ea8b7510862f8639e86d896eb13b4382833d0be22c6c41585eb0baa20cc41f86bd010a020c4a386810c6e2d724a3c6bd0c2a20dc31c8b5c8bd720fc41789471066152c40f83ff0d7a17ac2c849f78dca27da5aec6e315c1254e37186fa928f20cc2db881e8bd720cc31b896d108618e441b85150dc620bc3568063008e1e5c3e585eb16ea254a2f5c08501061e5c3e58049128e157c1f984950142023c40584eb0bd62d743414b6d87c215a2572c7970f962b9258dc5cf1636156419e85f10e0a1a9c5b6855909361f2c032840b17a3191c2d44b6d8ab210d42758bd10636261250cc0850106191c50c4b3186361a9a58dc5cf166220dc2f88b6d107e1b9436c882b0e7a210c28a86b90e92206c4f48a5516360d7c4098551102e2f6613a86a6972b0cb43804b6d8e861b62598c5f117ba20fc5b685cb105e1ab45984b6d897617c42768b6d1056135c405873d0e92210c40d851516552db65ee8837107e1b9404280830d0a193c421882b0be21ae404180850d0a18dc5704afd82be0e9a493c6ef126917c619e84fd0be2249c57e883a96d31b9441789f78c0a1bea49fc74913f917c619e882b124e20ec3828823096624fc03180610f9601940248add1016035c557809113ee210c3538bd909d617c439a872d0e7e2ab65b4839293ef12cc048881300ca01244fb835906d62ab440b49f78966024441f89f716831d244fa49f790261c5c031806100ca012440d839b02be)))) (q (q (ReplayFast.packedGroup 6 0x33ac4c54ccb8d4a332a6dbc00b001a00c26dac6470b5536ce25a846f14591b361f886cc9b3b0f846ce4db184b61a0a6d7c5c70fbd36b61e983f29b570f64234840a939f18c44e74aff8a9e2bfa6d4c5cf0dbd369e1688d7e87d3132c1f4433189f20cc437f424d839e073410a824c9b4b06944f84da387aa368622483f29b3f0d7c57e4d9387fe12921fbc3f71b25367604c84969b37134c2494d9989fa124a6cbc3e10831365622484e89b27121424e4d9189a2363e2e586de94eb0d7c53a4b6b819a13545b54d839b06138a6c6c6150b09362e2e485510c4e161a6c4c90b0a9a23f26c3c2771b0b15843534d83829e13a220ec1bd0b610fa601b841b07d210726c0c61d0e25151e03e80790a8d0db61b7836d125d0fee23c83fb08351fae30887ea9a33098c68c4d7f86be35ea6bec5bd0fbd35ee1968afc9af312fc46e4d77899222fa6bac00b0ef535ce00587ce9ad322346b4885a9ae302bc075447b89ee11ea6b5c4d31ad535be252849d011602fa6b6c639120935ae06682bb15060afc13b827909220f4c0194d698a16145469688d89acf13444108d078a2a341a6b2c4d109ae213a6b1c44709013586264881c9abf0fbc2484d5d8e221c3c31989629ab718e44784d598aa6161a6abc175041526fe151871d015e26fa6aac8bb06b622426a7cd4f116d354e6a881bb0972148c6a44d51837610246a441d180ee01ec0e84d4f90761f041a74d4d8ac207fc2fd4d4b817221126a4c00d001200ca6a0c5510c2a35026a3c5530c42162a6a2c0370839350e2a88d418b92161a69fc5c711950e5e38883970e193086311870e930313f4388870d045a2dc461089810c3a18c402b8129026613a424b8be588d62f1a4c0c4fd0e221c341168b7118422f940998057130213a40478cb697cb08b427e8b71092e115c1f9805707aa2f9269ec8af0ff6221269dc2790d4d34e628580af0f010fa61e783e89a6f20c43fa875c9a6b171c4614d33899634c601b8d2f82be03aa696c4d31a57033425941a1834606842fa447b88f614fa694caa90901349e06682ba9a4b069457a4d238baa2682690c67d1a3f11dc29f4d1d8a9e2b5268dc2ff0dc134661b582a29a2f11c42054d158aa2172c2d44d1387de0f7a688c4630901343e1b7836d0eb9343635282ba9a17135c17686dc8eff135c3bf4d098b9e1b6a683c07d00f21512682c6170e190d461a885070a0a188c4d7870e9a0723b4469850d11c1209e413800d0012002c3b84d018dde1bd447543518e1a1c441a8862299ff09dc0e0477f85fe1b72000c0010efd33f637786ed113133ee3778c2a996332c467d88df0a3a234267dc5110a2a233a658c8f711ba14344754c2b985632c267cc1fb0bf933de24a83d3096933d647984ef11cd33ce296852f001933c61ad832d074933be104895699db1f3c3ed89ed0fad33ae056834b052533a605c84a499cf339c43082d7108d339e16782cd108933964458605110d338e43684c910cd338636286af0d6a224266fc8f709de23aa66ec9010b8621e266dc14902cd3366511805719af0fc42c54cd5848209140bf41b9837216c2669c3a3121533461048c590bf5333e62c85f8999b01c42358ccb8c021ffc1054cc98dd21b944504cc7984e1b12662c46f08d60f7a661c035006212d2660c15301b932fe37386e511c92bd62a786b715e932f66588c2b19561adc4444cbb86be0dac43e4c2b8e3a32ac6154cb5996a32e64878605120132de0a78118996b243c656890099672af44174ab397ce2aca658c893149e21ea657c7af0f0e32b62a68568981b008c6064cab8d762ea2573c90110f22424448854b0d7e2b9a654c06d0a71329e0118021052932962b0853584e21a9a298c53500de14c2651c06b00ce14e2650c66b0ce617e264fc6e90dc6229a64ec55f0d4d326e0a980d89903320464ccc990992133c4294c99918213344264c8191e6216c26588c898bb320462e4c9782a6037a64ac55b0b51324e13886a702e60a42648c293053209c40cd403b80fe00ea647cc8f10c20b1c4224c8f85a20b144234c8d91da13bc4704c8b90a202e44414c81990223442638852991329dc284849094ef125409a84908e0b1c1427d8a76990f034c15d4c858dce1ba444c4c83843617ea640c4bf099a213a63fc7d3097e005263ec77109de1f4a4a7c00f04e6253a62ec8f311b2130442d4c118046008414c4aa1806a00cc2d84a7789ba13fc3ff8056929f0294403c295052608a40cd4803886a10b426e83f309211ffe2fc82210c011fee35f87f784c60d6c162894e8fe724a42a983f1086e17e23f7c4c10ecd1fae0c2898c8fcf1ac453b47e38ab62a822ccc6b70b311f7e3548c10802b1eac00a47db8f4a1f7a3ebc79f0fad1f0e3e187ea8fa71ec43f147cf8f821f6a3e5c7c70fa51ebe3de87ce8f231e9c3e5478b8f321e2a3c4c7b90f111e1e3da87868ef71e6c3bd47738f461dca3b8c7af0ee101ce3cb80728edf1e5c3b7402f803e00ba01dc01f007500e600f803880e71e44039400d801a01ca005c00b00e500260048072802b1f9c00a47df8fbe00523ebc7d700291fae40180148fc71fbc00a47db8ffe00523e9c80700291f3e3fd80148f971f8c00a478b8f9e00523c4c7f700291e1e3f980148ef71f4c00a47738fb600523b8c7eb00291dbe3e5801480d301a400a406780ce) (q (ReplayFast.packedGroup 6 0x1dcc3978bf90e621214324820d029e0c9257ec0070006001400b802100460a5417c878b052e0c9c3d1801f0f4a1ec657e87b09c1f142c5274e0d86860a5a705c74313f938263768511149d381e26984949c0b17442d54e03840e0c92700c247073537e6103838b064937be0a280de9bdb09041924c7f837e16c23dcc63f0ec9009601280230b6616f43dc4c5f89762792606c0250046175c2c64a7d8e8e29f200fc003000a001c00f8c0d0f851e661b582631bc9007e3d8801f0f8e1e7c35d80170042001c002800300461e6414a87cf05860bc43548c5f0f15007e00b80210046007c211c295075a0a5a1dec3d10845007e3a0801f0e5d0ec63a0872c803f1e7c24283b1000e0014001801f0f9e0ef463f86b5000e001400187a3181a31f64f287c2877b0e0c2978731002e00840118295077a0a5a3dcca970f711fbe35a86ca8f5714ac271401f8706001c00280030e7e1cc4285852f02a605243d887ab003e1fbc3c5401f8042007c17f80f48f33005c01080230f310ec624283b107061d0439843b1800e0014001852b0a5e0ec2606c0170042008c1a68296958b13243d847a3802e0b0c653479985e60a523b8c3790e610ec63b884830f550dbe2718c7c82471bbc1b78c5080970ea409183a4802f001c0028003002e1f3c562804b0f460ec43e187470f4a2b543648007000a000c00b87cf059237ba1d8c6f7181a1e8c0258ac5000e001400180170f9e1d2c56a87990d8a0b0c1d84c0d800e001400180170f9e012c3a087a504da1e7c16487a31819304610385fa8f47001c0028003002e1f3c35a8dee8097001c0028003002e1f3c02587a318221abc35a87c70fae0aac3974c1180960b0c606cac5000e001400180170f9e1a9436385b3181a1ed42e087908f47012c1618007000a000c00b87cf004a008460887c70d5e1e8c3cc4b0b8dde2c2a608c04b05862b1400380050006005c3e786a5004a008c32787890d6237b42c58c109bdb001c00180050c9e1e2400b87cf0d622b143528667181a30463da85b50d962b5601280210f452b1600380050006005c3e786a5004a008c35486ab0f861ed4313858a8f4712ec24a4799800e001400180170f9e1a9436486cf0d5616cc60687b48763001c0028003002e1f3c352801f004616cc60687b50b861e62039c155029e0c82025c04d009609bc1368c1100e61f1c3d18357076200940108007000a000c24b84fd0ee214443d847a380e6001c0028003002e1f3c136879f0d6a304400f8023069a1f0c3548bf309761b2467082cd0b661e663cd825d03e90ec600380050006005c3e7879f0d6a37b2039c7a3000e001400180170f9e09b43cf8c11064e012c010801f07622b14296852f0f6201cc32b872f07021e946f182c915fa1e6407a84ab1bf12b161d880070e621cb432786570caa01cc0a887bd881a12e21d8c7a3000e001400180170f9e09b43cf86b504c2008400f87ab07621cc439686570caa01cc1c1814702a21e9407a82c912be1e2a1d8c7ab0f4609b43cf8c110096008400f8003192e1ef4562879901ea378c1d8872f090b195c2424ac5800e001400180170f9e1ad413080b9059e0a8a3dec50b0f56001c0028003002e1f3c010801f0a56052463f877101ea2b123d1c26d0f3e09bc3d18c11000e001400180170f9e0d641ad836b0fb61f1c1a6872f0e621f0c32786570caa1924354878900e61ef4297852b0a9e1eac3b8848315a937fe1658c009bfb16a46fdc5ad0ca606fa4dfc6bb137d37e60258021003e03fc07d8df7819605a26fac1a50d7e164a6f4c3010db9005e6f480169be7152c2b44017804a008400b849496e303fc07d814502d1005e25d84d7002d013e53685a8802f1eac0018007000a2dc400b87c309fa1dc4241878b0f62013c13687670f3d37be13687d6958b27743c544858caa01ca027c007000a000c28585150a1a1f1c2428770802f2dc43d887ab0096013c37b8509002e142c28a87c7090b1cf46f940178f561ec45b8804b009e1bdc2848bf3000e000c00284d70f16005c3d384bb090a1e241ff86bd04da33a43cf49338b6e152c3c7c3ff126512163d584850f8e1e3c3cac63716b91e3e352804b000e000c2d4840b00de11bc23484eb04de0462242c6a50096001c001864f0b52102c037852908d21cd456284ea802f37bc25d86d70da2173c2ed87b5000e000c00287890a961e9c35e85b30d5a1bdc130877b1bea1f1c37186a3090a121c28a86e30a960ffc50d86bd0f2a1e3c00b84a50b2a02dc0d04df5809a012c6f985290a5601cc32b8bf90e5e0e041ab8c109be7001c027896d14b21cc432b8655087201cc6f8c14d09d537be3528025004637ba4cac2e7132937be2ea85889bdb33ec3d14deb88d613a26f4c4d117e5379e1638de58d82257a6f1c14902d1188628a8cfa8c3f188430f80569bc30be46efc0ab0525377602980510c69128e35e84a29baf1af46eb4ddb87fe30726ecc35306aa015a6ebc3ff1bab16fc2ca4dd3821e13a26e8c0b910bd373e18f821f064937365bf8323047e314a6e5c1970b0d3726170898f057202341c380d89b8f0e2418e401d888200726e2c6e91b8717a444d4dc19056002c00487d2977b06745de4bd18ab22f426dfc2e1057136f629686610e6936ee0a580d69b73156c2ae87ae9a471d2469149d98926125409b89d89317) (ReplayFast.packedGroup 6 0x2b347408acd1c8620ec3548049092239ac721883b0aa220cc3588b1997861b12566cacd0aaa155c3b78b191046317c40580a116d2125a3dac083010201fc03182c301ea031440981c5059a0b2440787b51035317e56685550aae1dbc721883b0d4a317c16182d7101e065c052829498bf2b34721883b0aa220cc3588c5e96d3390c41d855110661ac42a4881f0b760ffc2c886371d052c660328b69159a1554721883b0aa220cc35885570ede12ec3548b1910161b242aa85570ede1544721883b00ca0b3c40980d30f792b3625d8e43107620bc5668b478ab22d1a58cc0c70f792b3637b8acd105e390c41d86a90a9220dc0e58b18959b20bc721883b010a020c03f85b30b6a170c419880f0ab22b3473e8a9b0d02168c0f982ef0e952dde35282e305752da6721883b103e2da42dd85c116ed2da640f8b691cfe210a741c0850106012473585750af21a02740c81f1c8620ec02484cf1016124424980a107ae39ac2ab876e9cff390c41d86af0d521b14264882a96d31bdc5b48e7d1ceb20cc73a881e9cfb011c02485590aa218d273ace43107616ec354882b09922e7a566c5590aa22b325b4ce4310761aa473a881f1cfa20ac73f88330ab215445b488369cff390c41d84c90b661aa45cf4e7d903e39d42d98e4310761aa473e8a17104525064a084909cfb018c03080650a4a209c277882a9cf7130c59a4e75810a020c34087250d0d390e721882f0aa2154c2ea8e750af2155c2aa876f0bd639e605284969ceb0214041806300ca1a04343873d0cc9390e72185eb0092159473a8cb30ac2157c052876e9cef06742ca4e759cd6125a721c5eb009212441eb8e4307e52ace3568ab29c8717ac24883d70926018c0308065009215442a985571066103421c876f103e023c050808d09d2202c25a88271046120c721850d105539ce33286809ce30d8c3904e6f822e13a2736c1c503dd2e1604280830c0618145c24e6b87ae0fca55fc08301022afa734c3d71c31399e041807f036a0ba40f9433d87de1dbc05284931b320cf2732c0ab0925398e1ec85f89cc30b6c1494e5f84de09b443e832d10f5397612e867e9cb7176c17586da9cb30d0c5c84da19252368272bc87b114e34944504e55857a008c15d4e538d6e2f5a728c2090bfd392614a829102663922727c26f0522393619f834100ad392e1388557052a0a442c385890266115c724c22d00ad28ee2d98a3a92c315842f3822b12c2255a723c27b04fa1f5a722c5d31351390e2628b349c83155c2c54e3f89a2124271ec459026e015a71dc26f1bbd38e61a2870e9c6f1c443868347142938d62e88e33836616aa576c6ad0c1e2bb23f5c6ad0fd538c63a48e31078e058402b4e318e9238be12d83c49c5b14bc715c3830e6138a633183810e5d389e409800b001200343eb4e258d521bfc29ec53d074d388e13882731c25301e45c88a5180e223a710c2730ab209c4550826d04de332c1ec85a90b62387e2e881be9bd737ac2724e1d9016002c00680090f150a8e0a880d88543262c36082a10546069405c88569317235460088968007000c4c54dd9800637626dbc0031b6d273e00189ce8c3f000c30f4c21800630821a8c00306a1276600189d8872f000c1cb4d5d800635726b5c0031ad535460018d509a93000c6a44d538006354a66cc00319b133460018cd099df000c6774069800601a2651c0031945333e0018cce8e0b000c38240678006019a018c003006101ae001806a8067000c0194cc38006330a01ac00300692a860018aa09287000c4a14c178006305a511c0031445255e001895698b3000c62c4ab180062ac250ac0031429272600189c8935f000c4d7434f80060d3a4b1c00312c52626001898880af000c02b46238006188a4b3c00312cd386e09b812b0641386622b83f2970f120c5c34c698dda31a2709c0031c25385e37685110e3d385622484369c2713446614c0d82520462108c211045d2f4e10e820a95ab0d343a38ad50c5e1c3a56ac747069a1c44001876f182d2516095811a8f6b0bbc5e947a38ab219642d846e185861b3a0c2c293052e0bdc0cd4021830a060c4a2401f85c60afa00bc0b901cd001e2ed86e080072b5400140058ab2196c6084003803e005c3d180210f6a001c002800305c20b746064e118cb21cba653c14b01b1282e2e88a0a98fb097c60d4c0d8f9e1dec2e186ce97e7149c2594b7b81aa0b0257ec3c70cf20f0a51bc483146d2b161be80d894bf02bc52f4a378a3a12824edc5b30d9d1f1e27684968f830e2439747b18dda276a3d3c48316f51e9639f86da8f3f1cf436d4017802e329a3cdc4e3027f11cc2fc413d827a04fc38e404d856e12e2012c7350cd61cc2011c2430381008601287c1003e005c010802305c20a52012c7a7000e0014001804d0ef600943d18ac50d9d1e5e37486fc890b1d041bf872e809b007c00b802100460b7414a401f802e1e5c0108007000a000c011879f0f462fcc25d801f0f9e1ad402687b5052e12143cd8c0d146e31f2242c0070006001402687b5003e1f3c5f984bb0f460094367404d800e0014001801f0f9e1aac3cf86b517e612ec3d186c8803f01343e3801f0f4a1e7c1b180070006001400b802100460a5417c878b052e0c9c3d187b0809b2fcc00b802100460a5436a801f0f4a1e7c0268007000a000c57e835906b6))) (q (ReplayFast.packedGroup 6 0xdc38588430a2a1ae420c83e11b3a0114417870b1086208c56e880b1056348c40d879505a20cf4022882f0b9616240c0881f006e2a042d54991808a20bc40f84d110460ffc35e8085010617544cd881b0e92348c34288130c6e26424cdc81f15ba202c2f5882b05a2057c1ff84cb006e2cc24a3c045105e268c022882f0baa2b74031c045105e0214041806300ca2f844a3881b0e92266c34386850c2a19924a3c82b0586203c40f880b006e057c17088131056207c26585eb01da03ac04c80b917e2208a3f7c7491a351e4e39f877e83970c0461c40458396202c56e80448edf12fc5bc456782de066a040c0cd14250116022884301021d0440d87ef1076159c3c9876e8f2f08242fd47938f26011442180810e82206c2b3883b0d6220cc59685d115b51e4e022884301021d0440d85671076072c40587930d6a1ac440988331cce2cb456d4793808a210c040874110361e4c2b3c0811076072c4058045108616cc2da85c31066203c73387411026206c35a8b56810320ec0228843010216cc5458a9a810320ec3f781cb1016011442180830102251c41f856714de2afc178879694df072c4058abb103629bc56dca85101d2aee25d8b691cc929be0e5880b05ea2cb453782c9102609b43f781cb10161b1457c86b31066208c0da80cd057929be59686ce943f06b415c499386b62c224a3c83b1056251c41980451086264c40f84c90ba2203c5ee8a1f15b5251e4158a6f0d621b143f7c1cb10161aac56e883a8acf01145c2884283971fbc419854b008a210c41581cb107e1ab42b38947107e1ab40228843170a2c1c54d4567839620fc02288430ace206c3a087ef10661ab45c28a9b0b6620ac55d8b8c957f0cdc55f4567839620fc356833d0ace1a9c1378bdb102d159e3f78833008a210c0e5883f170a1cf441d86b1105613342b38b42973f19243a08b1f86f21cba4a3c73d107615b62668af283971fbc419854b008a210c2b28bdd163e1ce438687110c06207c2db856d03962e7c4a38568973f1aac41d849305161b722b6c7ef1066207c2db804510861ce42b28bdd0e1a180c58f856d128f0f844a34a9b808a210c2b2808501061a143248a9a971b20ec2668b9e96871ab43624abb83021ab4041808105e631ec3cbc3cd102e0c9c3cb4a1f8e76287a556c4cd15f11fbe3f7881e928f124465984968fdf251c02288430e1620ec3f78741103628ce16a8b728fdf0114421870b10761aac32789471056132c04280830d0a174440782d714661fbc4094a338106021402288430c9e1a0c301870b10761aac4a38aad0ad615a41f0826d14652ab602288430e1620ec35586950d9528ce2b2858f155a12444b481ca928f011442185c110761c2e39e8b42808b251c41d86af0d56011440d8a33107e1c2c73f881e8e1720ac040807f097613343854a33808a206c5ee8aba928f011440d8b8d1796208c41580830102251c179883f14660f2a6cecce910252f2e26889f4971b01143a4881a808b01145a2c33d17592cc60768d9d0831086626b8da8842f085c10c83aa965b29bc4154acd81a6025a531c09901d9260e2a5859292ff0cf435347c984da36fa3c9c83b0d561dbe41586c70d8a12ec25f8acc80c305b40cd404785a60122022c8130d761dbc40782c5008e01d4419804500c101d635d854b0b72260a022c047008a204c35d8363168a191c5eb8836808f011c41980450c6e2d1440986bb0ede203c1628061907601263558a62808f204c35d80450ede203c1628bcb0e860182022c8130ede203c1628363073e1c5c0428083107e1b8c0228b310d021a0c2d9874b0da2173c3698833103e152c0d280470c86191435d83630f92020403f80750f26296c153859504ca099c05783f901fa1d5440580b50ed1011e2e78b2d1065011641f88130ede203c16286bb0aca011c0248635008a01864bf883a808b204c41583630dc62cc4030806300ca3824413833d008a2e32598c6bb177d01162f5833d008a004421a84e30c0213a45988cb68edf159419e8085010601fc031804700921dbc31b8e831076176c34286810e8618d417b81f31d0a071471086a69d0b020c03f81f502da07ca741c8130d762d5e164897e961b0f64206497f8d562c34363476f9d0620ec40982c90d561aec1b1806300c20cf4032897f18da1c845eb8b0b0dda20fc2858837102e209c5ee861709c6139421a81170ede08242fd864716ad3a0e40986bb06c617ac5eb871b106e1b8c41f87431a09257e35d895e9d031aa43624e7f810601fc36289e50b6617042e382c3105e203c0cb81f49cfb1b8c38e4e7585920a9a67fc2bb19fe0afa381c3270e052d0e04280830c9e2d0a739c1750649390e1718c2e98bf064414b4bdb8dd20cb437e43a586660e925a3c36312bd2ca621a84e2924717344914acd85922ca416a8bdb10452af61ed840c95771d1c50f47b58582077c15d433d80920cf47358acd107e0cf45ee8497105e124455e8e43107612ec5a3433d959a20fc2aa85570ede029419e857517ba125a19ec33d0f6a390c41d8c5f0d9d0cf6721883b0aae2b3441f84bb16d20cf424847b59c8620ec2ab85550ede02942a886a505861ed414a880b032e2aea62fc5510aa62b3441f8e4310760214041806300ca2a2c3138e72959b2b3473a858f0aa22ab25c5c11706452da65c585f0959b) (q (ReplayFast.packedGroup 6 0x260602289809aa301146a84d53808a354a66cc04519b133460228cd099df01146774ccf808a333a005c045001500260228008801b01140064cf3808a33ca60bc045182d288e0228a2292af01144ab4c59808a31625c4c04517112ac60228ab0942b011450a49c9808a27224d7c045135d0d3e022834e92c701144b14989808a262201cc045007125c6022897080af011402b4623808a188a4b3c04512cd2516191831d029a2512510c6b114413ade47487b112293ad6022833d0012003400580350b5d3ace30b85fc9d63011427f84fb00ad3abe0558ead8262124a263c2d5098e1b3a74ec2df01563a7273fc0451cfd3aae2aa85570f9d3aa60228dd90e1e3a9e11582969ae701140068d7297db0114294852b17d93a963978b4705813a8e22b8459092d3a8602281971b96162422b8e489d3f22140d288ee8387155c2a881c29c9b01147264e9d808a377c14a80031d3708a409b83569d3308b411582989d2f029c1788c909d2b041404b4e93808a188c2fd4d75808a00346ba4b57808a0af42d68b570b55269e27589a709c63a460958be29d1f023406b4c5b82aa316a1fec3fd08f2106a746c4bd16693a2e27d84e88d331a6428a87669d133a1c48a86e711d53a1e37186ed11d13a162ff85f90482082a741c0450016002400687729ccf17e473385fc9cff00e40f54e69808a192466785fd0e5e399e2b08e53847e082a6eac1a51ba9001e17e8749000d394623483d9086d38d600984310419372606982c099ab062c66a4dc7881636ee00880d89b73198c39a4be382962f8a6cec5c90b55363e08783229aaf1ad44964d4981a2019a68fcd1f0d0934de27689529a3711846b14d138436097a552c1b1154933ee27689f699d306bc0f84ccd837a16aa659c3ff0c7228424b0c045086a10b4087811700ae25840344a318dc628c2655c63900e9329e3718718990f0ffc5084c39889610e2616c4eb09c604ac08c4be3812204625eec0450e622d5c3964bd3858e2f0e1ad8d7a976701140048db6975f06c415c4b9d85d60c940ba81c0971b0e3c5c04b858a5a19743964b818cbe1cba5b4c0450016003400487c296af05444b84b47848a0cf6022833c968b01142978cf300160024713803300620b02310c39f0c412c6635b8b3095670b1c58c45df8bbe2aca57fc6b715fd2d0e13c8c868043011409380568037006c01046218d721882598c6eb17552cb62668b2a834300ac0d04b198d722d1a586c2751b912c263db8d36960f0c1467d4ae58dde30b252dc6bb14b50cc637483308d9b18a436643fb897a0fea56ec47319992b6e3608ce88fd716e43f549f78d5a27da569c6391ca52b263298e348f631ae43d84a378d7228da0dcc55d03712a763778caa87a31584728401d87a20072545c2751b8d297e2aa8d12940308f46ab484388d22c322bcc5791cd120fe0b78bd2907702446dd48378ab236e2417c045001600240068788905701140058009001a1f6a40fc091194d206e0228009001a002c550481790ea06d448248138142025a407c04514010cf60058d48839b0b6c1bf82b8810b0dac4f8401782be005a041cbbf0d010116022881e809f03ac52f81cc808b2a74407883f105620ec41b8a8b0e7a210c3718083010a011441785d50d0218dc027881b067a2c2c38d881706c62f644094a9d905620ec41b8a8b0e7a210c19e86bb175a204a415c80f106e013c04280830d8620ac2d98a9d0e961a1a54ec837010a020c2d985bb153a1a02407c045105e2ecc41d882b008a20bc5d9883b106e0cf42d985c71b96203a415c82b009e206c2648837008a20bc19e86cf05a629344074abf84f61a9a55bc15915a5013e02788370e92013c545c045105e02140418bae809f013c55b8a8b10752ade41b883b156e1aa441f834d17ba1d1c38a4ab7956e0d3455dc7470e1d2ade421883b0d5e20ac2648e7f107d2a6e28884ef0a7d2a2e41584c9173a2adc3674a6f892e286614386a6933709d41c482b892ff09b406682df057920de022882f0c4e013e027883e906717544cb45f18dc6295203fc3ef092d013e2f8883b00fe013a2f5c5d900c901fe022882f0bb2020c03f85ea8e17146450d45f18be2013c022882f032e2b94385880b81561e5617a82948e171c2c41986b110561aa440584cd163117c638588330d621aa4022882f07de1e5424d8bc30be22502411c0ab09b11e564158823097e1c2c41986b10d522c62385c04f12fe01144178ae507de2c922f5c197159103be177829080cb135c18086de80c71aa437d404f901e1e540278be31075013e4078795133620cc2d98045105e2864385883710861b9407788131a46206c0278d8f05da018a027c82b101e0cf403284bb09ae1344405882305a2057c35c85150bd6102c02745eb901e0114417881f101600dc2f583ef14c6125a077c7950b66203c4cd8833008a20bc3858843053603bc50c88370dca02140418a6f0c6e1a143a48b8081df17ac415850b0a2a208c5f884d10dbe03bc3c04a6f901e1e544cd8833008a20bc38588430d76286441b86e50e31266e2df881e8f2b2d143ca499184ea290a3cac79510761aa440788130d6a0b34363494782ee06fa3cac80f128e1344411899110661e541fa8045105e172c19e85a90c6e20ac3858b5d10851e564078947132220cc26888231056207c56e880b0996) (ReplayFast.packedGroup 6 0x3c6435786b10956242435988dd0192217c7958f2511760b5479787cb0ab612e425882b70976276c2d64f2f8d5e1ac42558909162216cc064885f1e4a22ec16a8f2d96e62332792c6b30d5e12ac46e8f190d6224241be8f2495ef133c57b4f2b81a612e2794c37d101e09b416d837b17660af2793c00b13613c9625c80d3056e34fc78585b09e331abc35884ab12121acc46e826d1e4a3c6425c4f2584da3c9416085a50d4d3c961368f1981a63c2c3534e439e32233269fc6510ca62eca4bec5b315ed089e342867d044e097a255c26d0d6212ac1c88e4301aa14bc50982c112fa22cc39a852f01aa169c25c497d89560e44721852f12fa09b406a82bb05ba1ac43448d3f10e221dc327894d187e218c435832d134a21b269fc0c90d86320425583911c8614bc3588f251a7e3c7c4774f2589560e44721852f04da035415d82dd058201b477e864f038205e43534d3f89560e44721852f0d6234fc78f889e9e430c9c4d24d3f8d6212ac03683911c8609b406a82c105760b747928d3f1e413c9661f864f038205e45d64f21872214bc4718f1f8c9e1cd278cc5c716e534fe72184ab0d123c641c8852f12fa09b406a82bb058634fc36749778c9e25da78bc64f0e821cca6dbc4351d092fd613682dd185d26c62038409001200d2255cdb7071e0e241ac84ab1426032435886b31362215c46a88b311de227c41782d517ea3c5a4d8cdb707120d642558a1301921acc4d8884f1156234478f8f211d9e236a791c00d0012002c00a4f2185aa35ec44b4f1f85aa1acc44b83590e5227ec6bd88da9b7b0b7477849b19b6e0e3c25589b10e4e1ca46798409097133ce75a881b0b3a12e24d8c9b1095609b46db8dbd057a0b0c509838f07120d64064852d19e637040048e831056002c70e8d7b1d9e1f0a6deca07101d36de13684ab0582284c06486b10d6636dc2858f2110ae235445988ef0a5a149419e8b4711c608f40af84cd0d621a243978739120e36f478f831c9e43142c0de833d0cc214b4294884f119e1cbc39c88d11156236c2778b2c9b6f09b42558db705813c6e0de8d51097136f678c889e818702240614db78e6a27ce32a8b46895703243588e4301a636f442b88ef099a27cc78d8db71166057c789850b095614944718f1f16fe046c093812b09253c7e1a189ff120d3c4e78a8efc9b6f034c13682db12720cdc15c8c3d063a311c1e1823d043600c46db820d19e63c4a78dc9f31b7a390c06980c904da1ac478d88b305b60ae43a08f150e6614b45d9823707970f141e58f1d8696059a78dc6b11b7a23bc72180d313e61ac478a8c3f11c6227c344872f0e72241c78cc32d134927ce3588dbd0192215c057826d06b20dfc15788ef1166057c16a84cd13e60a4c073c09901cd27ce45982d513e53c5e6bd89069e2b195c32a8db69e27197439a4ed584da0b745d74dbd9c86034c7878dbd1e1616c420484af1daa2eca786c6c319021b3a785c55d0ab600c26dece4301a60adc0de8dbd1b6d3c0e70c84969c87032435986b111aa213c13686c31e1a3c2c455837f1c8621a416b8f029e1b22f42d9826d0b82171c46988690aa20b747504f0b8d66032442782d50d863c0e62e86ce9dff118c2054d5389b2124a064c26d05be354c77f8f031e1603247888db71e1a25440354f11837a0e3c15c4f0f8cc2198c5d94f0d84da3c247814f0b9e063bfc16f826d057a06ec0198f098ab61a9a783c137092d3c1667984b89e07354c16f826d0d621acc46a8d27071e0e44417852d1a593bfe6a982df04da003c062809f14260af415d83911e06395404b8eff03ae0a52781c09f018a09b416f82bd036a003c1368bcd100d3c0619683089dff03d409281689aa73bfc16f826d0d621abc35988dd1212349c4bf80cd037a06d40dd8f010066027c04b803b029a03d46a9839902ca0472780c6af0d62242435988dd019a101c5414eff85be09b435886af0d663bfc46e89091a4e25fc06681bd070e35445414eff85be09b41c4899b0576349c06480c511aa06f461781bb067a00c420286610ab63bf43978c950a5211ac77f833f0682046c1928ca104193bfe16f8a8b1412046c02880a7041a0a642fc857f03353bf61c487349df709cc13887ca9df317f42fc817d04151ee632087b89def0e0c3974ef597f21cbc32a8bb29de7029c1494ef1836a0af2777c6790ce608ba776c34b0692015a775c4e509c6043c21680569dd31ffc5004ee789a212c262bc34518ad3b9617586de9dc71ac435a88889dc30b741368e489dbf3b7442582c9108d3b7616a82cf10f93b6e42c82d511693b6637986f111313b3e5588ecf1daf1c3c38685051bb13b561c78db89da706241484ed18e221c34767c62d1bb13b361938d9e840b08140054ecb8cc61cba764c9190d9d3b1e191814d02350ce619d833900ad3b163898ec3868e0d1402b4cd7939e335a760c7391c6d2d2e1488b4b052d345e2d58d170b593afe1af87b0833f0b14132819f14b53af616186c69d77192c3268008934b136c64289a49d733ae443785bd11f13ae62da85c310e138c647f85c310ed01160228e309c7b011471e4e49808a3922727c0451c9d38de0228e369c9701147254003808a000a6ecc0451bb136de0228db6939f01144e7461f808a187a610c04518410d46022835093b301144ec4397808a0e5a6aec0451ab9))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7447b8f81099a217a7e1c239048e0d642d986830e960ecc7c7837b19023e0438e8fc181921aec4464fbd9f7a3efe2b08fae9f7b01b4009800f1eae046402983f29f7709ec121820302fd3ee67c8871d19693ede76f86c69f6b23e456988fa996b32d448a4f919ee23e427d9c879008e22ea7d8cc9f0dde22927d7c247047e17ea7c8cf9112293eb635b86bb11113eae7c589129f4b05540a684e69f430e441c7800a9f3b049c08c4f6d9eda3e747d28fa09f5311b43414fa79232232446c84bd11e53e960378071073a2d9e2ab8b669f4703243624fa180de3db4009800f07e6014c08c8dea94a7309446e890914a623327cfc5b31af31c746bc4f9d9eda01c4037852909c61094236801307e6155c35382770e5a1d041c94f7f81923dfc46c4cc78d52331a74fce9f10d93e6e7768f9985b60a427bfc0c90d7a24127b6c27b126209ec0098f6d07e60154224844f15be3dfa7cbc90f122a177c4804f7f89c611cc6f5830f04f631ec2ed807104be1a0c36982909eef23ec46988f911863dbe1ff8afe984b3dbc61288dc9edb37ac187871306b216cc7b68f770a16148c23583d11af23e447bf85d1184a1c727cac6c51f271aa47c94f7f9bd60c3c3898f7708d60f442d98f6d0a4635e47c8846508e6142c1ac8f7f06e630a438e4f938d5623fa7c8c6e30dd624321dbc3b7076a1a0a7bfc71300e2004c7bf805507e53e3e1788dde9f1b339c3674f8b92162b4c4824d79922624546bc8f8981923a026b6cd6d12153e1e47d863911f13db60098f6d12753e164658e7b11b53e0e3548ce09f03244c4808b6f81922dba7bfc25f1efb1d2c3414f7b85ee3b4a7bcc2f705213dde0098f6d09c53dd648a88db0a2a23d27b4cf6911a53dce477851511a9309635b8c2497cf2f9c47d854f11f13dc637186e5121d3dbe35e8c249edb10941f94f6b91b214544794d7991ee35e44894f698a2a23b255fc55d157d3d9e7b386c10d7e23527b3c8810d7a22227b2c0c9111a1b0446c4f6380ae10b46674d8f84de17ec30c8c591c9a363a7b0c15102960c927afc14b0122037a7aec19705de0a627adc551096a12cc2378abc8b27068c31e85928d2b002c34a4f5984ba17440f94e0d84de38327abcdeb178e13a27aac4fd1aba1c3430e89cf025204cc7a9cdeb09d22f1c24b4f518d0619f411a821b0bae097a779c0571dda3bca674c18919d13d3e2eb8ea09e9b196439a4f4b8d4e09c413980349e931a9414a49db8aa206bc4ed4f478aa216a42d885cd037d3d1676f86ce9e87134c7324f4189a6309c055849308aa305c6ec8ee383260a62613c0ab1c0d1ad606384b88d5f15442e685aa81a304a408e40c98d5e1ad40648891184e3b8c32780d110fa1d04503872f1dee0e047134f3f848606fa79ec8870b8221fa79dc52f1e793a562ae855b0fad169639c8ece81a303242d286b501a2221c43f85c11d2916961cf86af0d6a03244488ee30c9e309c16182d31dbe21842e885a50b5616bc352855d1e1e027c0638097052a0a4c0c981291e7627ec39a830f06ad3cee29784a902d203e22d2c0c90d6a0b4c430839f1dbe1abc4488c271dc606cc0d78f3b0d4a156c2d287d7013e031c04b84b9029e3cf6296833c9e77032435a82d310c23b8c0d781b30ba20e7c76f8c270d5e224432785a9136214bc06584d30965034635a80c91dc6309c35788910c9e15442e485ab0b52101c06882c305a6218475081af04e61f5a068c0d101921ad443f8e9596422212068c0c9184e3b8c35786b51122193c2a885c90b52101c53885ab10fe171c4308ac9035e389c3eb852f01a212cc2e48551164a065c1398989091a3a5279cc14f04ea0c9462d821f04193cde297852d1e6e06f479c86a504ee3c3c2d84f39837a0b045bd84af03713cde13c8009037a372279ac27700cd3cce0d882c09e630e3c1c8800c9e5b00342018f049c0b193c7024f27886a17e2787c40700692dee5bd82c11b923c3c785868900612dee1c88b7a9e4b0ba401d80f696a7171c5904a6b9e4a2d4a491c5511245276e2e685ac92fb29ac25a46b38aba16c4328865300151ac6204837d06f63c9a344c4070b6112ae1b9831e855b08e434140c98d621abc35980c90956217c46e890913b60ab42578a030d1221e2156c4ab0d5e1ac448482ad17ea21e4064897c9c8704b40b34af78b8e2bda4bec85f0d130b5c72142ad8d5e032425589db1e5a1ac448481b5055a1a245a9897d192a16a43e58551129d25f6357885f11ee13344be88789e5b1abc25589db0d122d4c35889090d662374064885f04da16c42d7855b0b661f2c06982bd05863cb2797c5b31e5a217a5a9c15508e6091c34ac009001a1f2a344c9db0d5e1ac425589090d6623740dd855d0d12280c5fa84af1e4a16c2344c6af0d6212ac484855d0376276c35988dd04da21e478c8f2f081212a425782c1057a0554005823f02fe06040c8828d12021a543448b530add3cbe2ae81bb0b623c9459381531a7d3c962398155048e002a78cc5c71199276e35786b10956242435988dd01923c644ed8409119a3c9479788790b8e12ac35786b112121acc46e89db119a032442f8f1908123ca451988ba9e5f06ec16e8a03031205445d982391cfd3c9635780c90956217c78c86b311ba1ac448489db08123ca445d82d5119a133c20387cb01a6280c534887893b7) (q (ReplayFast.packedGroup 6 0x2e8408c5011871e4042814cbcf09d5409e1368296a04b0b7c7cf50119eda401c3534f2f9e5e13aa648c347192240440aa84dd195a4034494847300193e061368f80a04705440a6806704f2025a80cc9071222288443b4d79913a27544584c91868e3ac480c901102aa32446bc853900e21194239901d0731408677682929af340442918155068e11546d68489192212d45d982471fb24064758901d1cd61a9c15a8394992340442859019068e13f47df83590b6635e42d983e106b240641a384fd2022142c7ff845509120554291880f192236b425a8d3f1cd616c280fc3990e960ab612382aca03b1d246d8501b80e20e7280cc34708aa40440aa87290e5614a47ec82ad001a0fca80bc88f1172241c3fd8876a02b1a9c5d0827100d1404e5b48caf801a002c0048caea0230d1c806900f80220f5463b500d868e402e22a83f2a0132d3408c500784ee09e4035500591ea12fc46d50038e8219546d84fff9f2623f435689109fa723f448585df12213db66d08bc7001231da6d0c06f029a2f1c2754c919f9e3ee263bc4eb0e4704ac0a68118868f0d647b68c9118ee1c8c2ba8faf068e0fbc7e28fff1fa63c0403587c31b421f2a7ffcfd30e5625ac2fd4fd389ca0c5c52143479b020d141a3830d00ae11242ff4da18dc617547ff4d9585922882535ce4d052d1c8e63b87230e260d141a3830f1b2a015a391cfd318ee3f5c8018c911f8a142c1ac8da31b4213a431b847314d60c645b486e30bfe156441786b70e453f4e63b8fd719221cac7e9500398ee32441238fd39b4636862fe831909d131de6d08fc5192215d47d7858107e231dc7e94fff801235cc06489ee98ef3f146488da10aea3ebc7b6858107e231dc56e87290e5617ec7ec820b04361a0a63bcfaf09ca31dc08c80511ca617ec3248fd387323e6c1ce4c7798ee00226d0cfff19223f147eb8fd3002200242398da09fa73db46488fc51b4613a408c805300a239ac7424da19b423f4c1f94fff9922091c6d08cac9fa701547334cad848e33e47334c91992232b42ba8fd31ead27be4f787ca9fdf25bc79784e29e0300242358e6e9933338425d8c990142124a656cc9107e20fbc6568f011fde16047b68fff073a01a4800ceed16a309cc5a84fff99220fc478085811f3709b47cd4b059216232448288d90a9e2c127f8c8c710e6240c46b8ff110b13ff64868ffb911e241c69288769caf227c72b88629ff303247e089129fef0dec2d985231fe600245b48d7309763e22656cc9107e23d5c7f78fcd1e0232442c085751eda32b4294872b1fb23bb41db8298931722044c588689eab3bb414b4f019fde32442ba8f01072a0e640388bc71eaa1c4c27481291a7604627aacc910baa3d527fac0c90d8d3d567808fef073208e412380711ea93fc61ff8bfc9eab3f647be4f01992215d47b6835907de3d5c0808cad0e523d543538fbf04c202543ed87c31e021dca7f7c06f178e3e927f6c0f7055e03fa7f5c9150d6e241a7eec071072532b635384e509c602547974c919eda0d647e28c911eae045c18783170e263cbc2718cad06ea0dcc1bc8fdd1f86328a7f3cf910a1635e27eecf910a16148c34a8e270d761c72656cc911eda3d5c08b8f2f09c60c3c38983171f8a0f842d98fdd195a0e6c7e180689fc721dc6ebc1a51bad32b62d9838b127600346564fdd870a0e247ee86a707ae384c6514fdd9f22142c1ac83e11af2142c1ac85231ae603247f64f2f978e0f540354c919f8a0d6464887131eae1c3419381011f9a04a41d98d9902322f8c36880951b46138c28587290de60e641ca8071048614e426982bd05863cbc38e83098d2e032418488a29e5f3cbc4894f9f84da0a52659c8fd1216232446c8cb312093e0616d880699233fac7ee8fbf1f8a0d642d98c91073a01c4123824304723f9c7ec85390d06142c3a48f9f091a12a42698fe30d4a16c47c04f9f9f8a3fba648cfeb1fba3efc7e28f6d06b216cc1bd8fd70a163e7c2468ff10a7211cc23283b71af2176c3a4868304b60ebc6484ff18a463ca24f2c0c913c93e7e2858fbf1fe23fcc7cf899d8e9226727cfcc251f7e3e7a7f9c523001a00246614ff18a1616cc2e78d790a4626c45d984b49fdf3d5c7e684929fd73f147ee83991fce08e412380711fd53fb67c98fb89fd73f6429c86830e962fc47e68f569fd322744588a7512013f9e0388bc709c53f961e9840a9fc73f6434183b707660a4a7f0c90d0c72241a7efcfd90d061b443a54fdd9eda0f842d98f57029a3f5c294872b0e523f64156800d001232b65b487af0f0e18143568cac9fb70bd41494fd9889e12027ebcda309c53f566618ca29fa70c5c3534caf8f5e1e1c3028cae950f09b45434d799f9235e27e8cc0d0e251bce37986ef0dd62282379c8a70de6243a7e4c0c91f92244a7e7c0c9120a1adc4894fcd811e3e727e4c6b911b13f0e1eb86a69f7f332445286f312193ef622786829f77014c02a83569edb3db47e2800b1f7a3eec7df8fc29f77155c2c08fba9f873ef47b68fc500163d5c1878239048e3f247e14fcb9f5a224435f89089f93004c7e48683089e0fca7e4c6d319253f0e7de8f6d1f8a002c1c58f57061e1c4c7c88bc709c6142c13d801307e6113c7e14fbd9eda3f140058fbd0b02203c005823f0aae09c40bf4fc78952102a7e2c155029a13927c0cfab0192) (ReplayFast.packedGroup 6 0x1b3c43b82cd111d27be0a584e6875b02543d585810aea17242eb83f10f3642741d6909f1afa17ec102908509ca1a9c80089ee9afb193475d8e27001620bc34a8b691aea1f3c1668d7ca13f0eb43d585750f3602542e48fcf1fb2427a1d6c7ab0aea0eb284ec7ab0aea1e6c1f880950b923f3c2c0909d1fb23e6c84fd09f0e96426a842d08519b207ec81c509f8c6e19344158e8316161a5284ec7ab0aea3cd4353509b9ea217ea84cc9130d5224527f6cae1161622947f6889aa12f04945e749ef9ff232944f78efa8f3710cc3cd49ef9f621dcc3eb836b13dd04fe219813ea12b20ac7418a750d29424e13682dd052102564aa8094a12323bc52288c0a11f23543b38856a0cb1d9c42c4095812a14ac83250718012043483880569b2b19243994095812a1eac2ba8649127a08142eb85c904221a9c3978741175a09cc3e187cf0ef61e243ed87d70d523652631c12918c502563d58f571f9a124c2ba821120da149426c85d7007617247e686a7179e02540928bad1ebe03d484782710f85423e16182710f121f3c3bd908d8d522882845c3ff1ba9422644b888111560d6c4c5508790fe2cd4444508580a20434034820aa1070f141e482fb187932665e38c990a521cca840c8a310ea241445b87fb111941fe131888ca0fb0234018507b8606201a83cc2ef052941de2fc82410bfd41d644f8a9d111141ce0c3817ea0e3197c0fd85fa8227044c0334f3584f23cd2837c663036616c2836c7351932138a80fc1930521079614981e5052d3f7e13889509b333f5c7ab8fb3092532662368bc6960f087c14b47ab842216cc3d584fd12aa41b480f85d100a611248248fcf09d241a46c189c90a1632dc0488bcf1b32417425d8c991af22c1c45186ab113935e648086ab1225326664c8b070d8a228a64cc6c512252dde449836310f51eae8058fdf0f563ffc6bc82110b6641b480f805300aa112482484e90a1632dc048800f1d0a2ddc64c88a3111a2a7448942058ac208142fd4fdfa0161eac6bc906d203e014c02a8449209213a48348d83196e003c75d85fd0416124c03882531fbd4186084811320c2015a836d0671af12b8645d88ab115e3ec4570506b896a1a9c0698561006141a62718fb309d1419e6d185dd0c8e2ce23d5d00b0f5541961088024a0c3353403347ab842235e483086491b460fcc82485dd0bf213a43d5805300aa14943528fcd1cd2124c3a084d91f763f6a831c8db120e2cd446550618ab238446d18ca0a0bf235c478904113d13ee615d82b9006206dc5d94fb3829e3f326bccfb909fa3f5c2858d790de608446d183f309d2014c4e48cb717c6023c04a905d1f6617445a64fb39ff230ac7fc89011f66244a82ed05d0bba0b7439181d9057d4176353859f0581416e4518a9d111940fe7ff86c69f7341246bc82110a163ffc1f085b31b460fcc826805308aa3a2c65b8be3029e023c04a8fb90ba23f3c82c852320723ccc81f4fb9801e01542d9819b20b63ee44a7829705e23eea82dc5dd0582167c5d04a6d94da1a0a82ccfa719673e546595057912a132444d4fb99ff241347ff8c8120ae228c446836b1f71415e7fc8f94a0ab22941b5888e9bdf03fc4a78def01f5414e4658907148a236a828cce12079413e47e890b156a2442826cfff1969412e44e835f116141266d183f308aa138a823c8a506be22e2822c6391615410e45188b706be3eaa820c8a106be22d281fcc99207b228c446836b1f5540ee12a8682a02714a42958fff202540e60048118a033244443b888f059a406281bcfff1f7e303a804c56302fa002c0bc86570e5e19e41244d79842235e46d183f300a6115474587ab201135e63278da307e61cbc39a805300aa3a2c33c852b0a5204645e7800f0012083c124859f0d4d303e6bc86ff13ee303a1a3c2f3052508461088347206b0f5c5da50159dce405425a50338baa0fca818c38b0a520032817c87f09922212816c2010bfd407e2eb83f2a02b148c5d94da182aa3682806c5750d4d3fce5698f729abb002c7f9434784220d1c806848f08aa16045354c918a4a12c2535c26f14d531de0a88bb2873b258c1a28d5c84230d1c648857504223ebc1ce801305562b740aa800c873b31dc1088c910aea3ebc5d683ad07393fb65ae889698ef08446488575068e3fb463b4ff78e7e27d27f6c4dd0e5617e263bc34704220aac758848f192215d41088bad1f5e160432485f90bf610cc10f8fd905320edc1d6839288cf0b3451043ad8d4e329413980668557004421a8c76842332441f78c910baa08441a38c9108ce05542c08455055614e40388f2f1f360e62155c211068e13f42478c9108ce160422a85231fb2055480f8ff72002108c1388069073908461a38eb10912123c27f8c9108ce05542c0857509da1ca42948fd91fda1b741558381075a0ed4005821085571a9c1558155202a0e4a7f6c72b0e52055428585d71b620ab401d8de30726002c0048dc11ae620ac7f68b2d0f153fde7fb837b0a46002a807c27104e6330a233c347201e119a80dc23903d5404609a8137052d3cbe037901a8e470b747cf446788ce0d1c2478c910b0215d422a8bad072a4004211872304e23cba801c897017221227b6c2470e59119e1a38c910aea40447b68fd908ce19dc3964f6d9d6213fc816838120063db2816cda1072601c45e384eb2057))) (q (ReplayFast.packedGroup 6 0x15d67de85c90cd6043c1eb83d3002608442d9826f063a15d402a820d047a16c2869c88d06c622da2bacfff07ae0f8402b81f9001a2f642918ff91f4e15d27dec10f1f7a1d2c1f58338a19b06c41244fbd842209bc18e83ef07d609bc02b821d0e9603bc2ee49ef83f227bc1174a6d82e60f541eb879b09d2043c6c183d3042229b42e8826f1f7a393419f8337089e4334863491d923a0b241668864a1a3130c45550c7801a097c8624fbd87ae0c7486382351f79431e00990c70419433e18886a6a19b194c865c683046e16c2864c1bf1885431e00690c504360c7413a8947188529b67e7817307aa13a46c183d70f360fbc7c8810f0a160f842d985dd209a431c0068fd904a629b2863d0c507d6096402b50c588ca11cc34150c1916a293c4454fbd83f209047de8056a10b0944117831120191e6e6c1879b20ee003283ccf7712012f5639e8bf889c31a942708bd483bb09ec0ee505d90e218e44395059a0b2413281dcfa71f29402632b874120753fee27184e50892043c02b4fb591160d8c45a4f7d8ba2419a676c27d0d4d310e23784730b61284648488cd11ba22446ed885e93df076412447ab91660d8c44441e9a10e22020eec209064905ce04a821104de05cc22a848f1d6239346218a6a82e7025413782110b6607740f487ab091a134436886d71b460fcc82482950d4e39bc6c1805502e6066c3c880690f0e01ac00a8ca30ba620bc35e872f07fe18dc50847ab83ba173c24980a51cca02540ee81e904de08446d183f320923a2c3d589ef19da328a4f7c523081a27bc41d84b499db07741f08095144e07a47328211092641246d187ab07a2176c05285b3169a275c7cb8bb502e631ec66c8ced0bbe3fea676c8c711e221642658ff099b3221c45883631f691eae2858d8309260294732826f210a14a435389ef0f561e443e987890f1600543eb84cb07fe2b6a3d5c3d12011077604a8a2704de08441f081dd097612343d58da307e64124737805519b225a455f803100d21f0c106905d063a0cdc6764d3d84de0cdc7c74cd9897609bc2d985dd19b234f40c487cf16de1e1a69ec5dd1ffe16cc14a90790e461e5416184d90a4a3f3c82686c71a7933667ff84bb07a23e8c3e74caf9162181445a47ab8b0215b61f88a6a83bb025451383e10b66124c05281dd03d23ffc6d18d830ba2419c5da855d00d215b22bac6c5209d15b63e1806b195d07a6137900c83bb124c05280ad1cca025451382110aea3ffc2b680950b660f841088a271cca124c05680a50aea336422484e31d1630f401c85dd1b06113c137818903560f4449d852308e641345a681dd0eda0a440f48f7c83bb16cc7ff8fcf0bba0cdc1458f7d03ba0afc7db87aa99b33ffc1378e4d00ae0c740fe856d8f9e1e1c3e9878b0ada1e222bac26f0b6615d42c083f119b2393c72682c3063a07f43e7879116e61e2a0d5c26f0312002c10181ab04a60c7414581ea9f573f247ca4f8b91aa21a446b8cab110134f645b8f8b06c622324f7c9d705c227bc7dc47ab911a22dc1b18faa8b2f1eac44d4095812a173c2cb4b4d93de03622cbc0951a7a165c8198da300a6015422a90bf09a2138c2748d83196e14e40078b4d00e2192c8604ca980e232a2861c263215d417e6128fed20be32f431c8f72a183082c2fe50bfa0d2124a85ecc29185542ee0de82b8a17341f472a50b7910e0dac7da50b59ffa2452859d0691eae2f1c858c06f1f9942be165895e8b37142c65e4597812a084485885cb1b460fcc02984550b2e41a435384930b3642ba858c211012a34f46d183f32092014c22a8e8b0a5614a48348cb72072124c5a6865f215f1b4439750ad8fee223a807c86f11621fec4434e7b84da0b847cf86a702e6201a69ec5d501291eae69e886c8b2f13a46c18bce812b025427e87ab0b92165c7e78095091211543d585810aea16cc2eb848f1cf6228c4828875201e22dc5d6909d8fee2232807d0011eaa09c43e74e7b9cf64274354900f177721dc47a88cb177622e284ed09d1cf5403e8078f54a13b3f3c8078ebd0529292e3778515149535f664f86fe8b2f084404a84890f5642147bf8eb10aea16cc6be88a31192241446c83ff0bae21d4856888d034a1fdc45b909d0c6e165a856c0250d4e2fb413b827900d135f6108809509121eac8428f7f1f4e15d42d985d71afa1b1284ec7411b621ccc2328fd89afb2eb46be5085992230fc238840ca07b275445b4ce1961622da04ac7ab012a0eb638983f11bb1025604a87ab0b660eb42e485d7210a4274853909d1ffa1aa481e8f4319023382855c4671121429e4858875120a34944465085812a1eac1d685810b920fc47e785b31f36429c84288a31216241482288b6a10b16cc04a87ab0b92175c842858107e23e6c7e78f4319021b1436786a911720b4c43b50a99142243447888b510e6369c42c50a79f9e429648988cd21322cbe59788f6a10b02543d585c9075a16042d983f11f3639ec82189129cf73e9c7e790850d8a1a3c35488f5120e236c46585151cf542167d390849ed71c747b59040a1470cf45d982be9ed718e47b550a18966427e237840ca13b244c466909911ee132467040ef9dda03ba828c091006140f67d39085207a35f47d39051210935566aa88a6a10b3f3c48990990d893dae44f835f116527be0a989ee9d773dac4894d7d8d52) (q (ReplayFast.packedGroup 6 0xe761ce870c9fd30e1c1c2800a842308447dec4fd144d24c613d8930971709f45c54f979f5e05547b54f8d9d62125a508c26f022e28444b74f8589ca138c087842900ad3df608b8cf712dd3bce1788ef29ed700246b94211974e0842723ceb11dd5304613a8e46965f19346084b05908612e2566c00d17661ef24ddc4330c9617e2108c211119a16cc84c89131f9e2cba108c2111f9e16cc4dd8b050a163f3c48c8acd1d02241a566c6c50d1e1aa47c249bb8bae3f3c04a85b304de309c6408f6b120a21d44858af5034a22344dd8117014a2b327b5cc2717231b1436786a910ee0b5c42e42119f9e16cc85280950b6608446d688231d6206642c58b911d55208e2488823092d2e4627d8eb10332162c72785550aae0b0c3ef87c2944319143b24211812a36b451084e509c6125c1088b909b5b09bc007811712de029450884fb1b3306645354a2184de13ec7588e4d03320a5c2c5848b1441084604a8c27190216cc10885d71f1935f627d8a6a944304fc259421197b215542ab82111e56288267bcdcf1d612e46755858b0332064401084290f9d2bf61fc81a095c310bc0354a2f885e0032510c13f09712846275844b1c9a27be5bf8323047e08324ddceab0d4d0fb61698a208423210c5178034827f15542ab8030812b05cc2e78211027e009404a4125801a04542754095824a13f40b9813f024a084467b8b91012a3df422a8dad07aa13ac0958be3002204644dd814307c216cc7d38afd1dda0fb2494ccbb1aa919be43488d511ae22040d28c0a8aeb40f4451421f8192241435f888c82e704fc108802502e604fc09284550baa36b477390330022368c27e8eb1091e13fc10883e10b6613ac10f8f9107922f8c08c806f00da3f64332901d1b310f26535826f043a15d210fc1730baa368c09f84eb024a11546d68ee7184a176c01d8e6b206613f4758848f09fe122427682111252252483b902d194218dc325866f043e00345f18143079203dc4fc8d7d15c21a3c4f786ad1ed228426bed01312292b866128d7d1fda3dac5704cb58c9224a20b9c21102e604fc0124cb38a9e16520b9c125091204fc22a817319ee36b425846c7918e132447844b78c0a22c21ebc035006212da0b9c12509fa33dc7ff8fcf1d62123c27683e10b6632d40b985dd1f4e32cc1eb83d51ffe3f3c4a4902d043e0874391829905860bd43638fb71d753dae19688a68d8f3f3c7de86c6996b049427e8cf71ffe3f3c758813f04220f842d9817307aa0f5c27585dd1f4e3dac659ccb319693dae12d89491942087c8414cf787de05ca64bc25b067208ba600c21f0bfd2c8e3fb889093df1ab47f443c987921b4c1e1413f93de049422a82110baa176c819803b0022122427f848f180204fc2938cf71cf62d0406b8de31645300639e8f96827f04944f785d508aa13f4758848f091240cc00885db0b9e137c10883e10b6604fc80a8e7b192e2d047b5413f824a27bc2ea845509fa3ac424785db1cd640cc2e784dd042224a44a4813f194218dc3378201043e087429c8149079239ec14c82c32026242443c88a71aaa30044485013984a3fb27e1c89510ce231443f87f71151324644d89d5115d29ce07b830293df410409284fd1d62123c244817307de3f0c1eb83d30a1611541f089ef19222eb42d9904d1ffe416c7fc903f05861b1453985d119b7338c166902e94e73efc2ee819305323bb418849ef9f86049427e904102e60fbc27f83d708aa13b410883e10b663e9c4f7852920263f6480486a704da3d947df8fff0b661b14607891093df0fbc1eb83d300260f842d989ef14e6174477683ed0292336c29c8f8f00e211cc1368c7ea0830844092903589be3ac480ac26f1b9d3f9e488890b1fa327dc47e4fc382e6049426e83d720ee04fc006852b09fa2524758821d0436087c1008d5307de3ffc2478fc90292142c27682110b66328483383c905320b0c36387231f791b1e36389109f7b327c7de88a713aa22ea7decfc9185504960b983d5024a138a7d5c4d71cc9354e2918527001932de268901495af0c7411a83c4824b049456b821102e600441ea812507ae1e6c5c88cb70b9e17541f085b31aa6135c26886d119363dac7cbc5290a561cbc32b800c9ed73efc6cccf9713ae417a6a9c12502e60f541eb879b172217546cc4cb78e9242fc36b84e918c632da5c8d03502e504960b983d5024a138a57ecfff1f56228c488890b11fa22dc127c60517b504960b983d50022093c09284e91b063f42539c3e1209a3ffc7f3904b208e2ad482049ef9f9e0f8482c412593de14a40b983d51b060034292801307ae1e6c127801109d232dc028820f024a41a41e9821107de195c53982530492077c0f081b11ebe03d46a94a739ffe0f842d985dd0b6206f48278f6514db3e9c7ff8a7293df0f841088173049e0f546c183d70f3613a40088c0d196e04941f783ed00a20f4c4f785d10e96431c03886531fb2432a4f7cfbf0a160f842d98fcf06223e5a1f6cafd1ffe16cc82782c3019240fa188cf6b0e31093e127817307ae0f5427490cf0e25093e0b983d509d2043c1eb83111b0614a400683d30422195c12785b1047a0f5427483d7219e2e42127c3ed0cae0fac2ee8057049e39344f743ed87da015c0fc8581210915d6726831c862305cc1ea83d70f36360c2748a6d0aea0f5427483111f85) (ReplayFast.packedGroup 6 0x2cc447d48138a16204c37989c90621204e35585b309fa38dc3398b6487a3084c07782111f9e13f41e88f87102622744e48b0b1161204e71b8673144d0f4607785b3042213f43558fcf09c6368c4a0421381de3f3c40983d10426259430b8095122e2eac1d286770e192eae30b89171d8925964518a751a9d0f4640980ef04223f3c1098bab07a222744e48a7511610f4630b8095122e25940298055085a0e9473783d10cda1e1c2af8f62922f258c26e84df122d2eae2d984fd0d56185c5b2c0951281245e1a28201205a1a941914213842603ba409c0ef0a16084e30b809509fa1394271871316521c3424b842d0cd6008483083451f99048e45e8515118103be7e780ef0246084c86f89108d8f2eac4634213824603bc2d98fcf042243942d98fcf04223e4438c86390d8e3e52091c0ef0422434c7e785b3122e241447e88c91222204c4518d5311b23e9c1ff86e30e3a29d454e8359116e22345b284a480bf13b4758821307fe1b8c50d87190e3a2a74091864500be1dd423d85411ade056c6874d53922e204c45190d31f9e03bc488821111fa3ffc6a98d6a9ae739e46e9864b0c9a3f146b94dd3892e39e4056906918b22b64216843321961f3c2b08f969ad723cc46486e3120a286c41c87fd0f7e1c7453a8a9d06b222dc44682e31ad6320423d81aa943f09dc50f4d5391461b8c2768eb109fe275445b861b0e321c7454e863706b222346a682e316861f3c2af8435199d204e48b89110dc603bc1088fcf0e321c7431b83591aa6045c13e90db1efa373c6548eb11e0242e40a9881309b212426a9ccef1e4e1f3c30d8c59086a3ac46e9491784223f3c2d990e904223f3c2d9891720752d962b980af033a007a48bcfcf1aa63ec407787190e3a0d6431b8f830422434c2d98f950992415c6408a75153a22bc44282fb16ca245c6b586a50e09354e7c182111f9e16cc8718f8301de08447e785b30dc61c6438e863706b23e5467784c91f4e3df43e9855f086a18043ff82071aa6391a878c07d00ee20841ff841aa17305cc6d18dd318b13e0e1088fff1f9e23142a58b3e96cb3e9c6938c8094430bd442d41ab865e42e2077d0d30b6643c4510890b120a18e448886e31f9e03bc4518b0b116e0bbc57a871b124e06741ac888d04da0ae2077c9050c72244437188c90a163f3c5b2871b11b20d6486d80ef1d6241347c28ffb09c6125c08a87cf184e008401c8425035503be1378055067e064c077909320b12886285821114423ac459484e320923e0a510d0f121a6142c87d88a31222084447e89051ffe3f3c10988f3144243f627b860f12a5288641c87fd0f7e288287dc22f1c8d43e631b8b0a845f186c1174a218dc6146428d833121721d6c510871aa1af435c27550f184223ffc7e785b321e2230c36284c911d943c687882111ffe3f3c1088be7167f2cfc2d990eda1da1b12624c33f032609bc148432f8c220cbc62450f780d610e2878d0f118b2186c28582111d624134271812721eb368c24b50f38ac226ec879800a9b6f004c2af8db6a1e7193410250e3a1c623d256cc55f086a0f7c56c8ccea1e3084404a8fcf0b6643be7ca90ed8976247c64050eb8abe10d43ff50e99186438c47650e7885a0f42872c8c511de438e2648f94a1c3157c21a89bb165e0492117c33f04b208040c9822ea1bf24144858639194d437608a8dcf20993c9e67787cf0abe3c9a7bec11704fa3df44e983250a4e081c0044cef8ac209ec67750db84fa3df286cc387070a3daa86bc3d1022e1f3a86ac9d51145434e10885dc9dc309bc7268ee0a19f01e403d83a8a19713945948f9d9cf2125c8308f9c92cb3b0c4b24d75801235d2863cdd90e2542e61988d0e9dc30c7c18e810f1dc1370e3778dc2a15718441998c48a14f1b8c28c851b125e1d4c27c83350dfd068e0d1864513053b8610080569b0300b40158594874b10b422d424b84960e9259fc5b307c22cfc0b94567843a159a671cf29057515fe7708fbb21250d3e16982d5108908462bf834f0422244c2eb887911760b4c2d988cd164223da108c57f20ce189c1088ce30aa6162c0cc819112c63a146c0842d1bb1338e2bf862704220d3c2eb90670b6642ac85384fd0e26125c1458ce2a14f3f3c8538e56a15713f438984971bb20a3c05290690852162c2ab8788a14f2b9431c90a590e6222c3fb88b4a1170d7c56940c5818a00c2842c0a705313ff609584ea922f12ec6958c808aff419c48b86150aa6162c0cc857f03223a147c1c42d19c2015a75ec553175936961b582cd1b4933860568f8c922f175c7e789171226426467085d70b663af46714ce1921221e484c90ab1225245e2bf85d70b66245c483890d1ffa338c16d904715a5245e2bf85d720ce3f3c2d989171f06228c482890b0c72338c16d8ce09f07175c2d987df0586338e1368bad0aaa155c2bb90b91e91245e8538f830fbe339c48b82cd19c5245e6138916a107218c166887aa0cf15f40b9457f842215fc314905fa0be288a255c2750955417e0568a6aa0b73ac46f55059a1a6244a827c10f209b3ac42725013804a14943528823004a404c26f84dd1d163932820ceb1104540fe84588d89e033c044b7492d843e2da47138d7310561aa44964ae195c224ea81ec5290179404e809831ea05f232c1ff88daa03b10bc275501588fe1a0a809c4df0049)))) (q (q (ReplayFast.packedGroup 6 0x1cc22bbc89d065a22c21cec14702a203f210fc2ef20410856216895c82e70e041c18b6881df05cc077839d02e626ec077c173125a232448280ef043e149446c83ff17da195c7bf852b0a52175c43a90670aee29b4485854f1cd2085439745778e8222dc39486791192149446c83ff17da195c45185d710ea16cc542890b0a9e1fdc4468e7704922eb435285570aee3aac10780a5160d25567408904843f03bc4c6892d120a03bc0b9906712aa242c2a788c90bae21d471c8e9d043e22347529057207d3a9649680ef1c723a74446821f120a05cc45185d710ea1d043fb88b69d3b3a7401283911ed53a761c780249d03087c84e4e3981de38e481e4e699baa223271cc0ef0caa01c4037892d122224140b990671146175c43a8741116e38e47bf909d00de00944e984ff1cd21a9c8038bcf203939a62bb8eab014a125481284d89c7322dc47988a3187e0d641c98d2d10b633c61688d7a92ab154c32486151726162c61f8d72925b05cc4aa8cf1073b03bc29585291c722ed4077839d20ce16cc352901317f23a944964e3981de419c394901317690e76313839c99e305cc4dd8954925b0de4004892c937703bc6f889bb073b1ce41ce49bb81de26ec81c90670b662ed48098cf11b5a0de41c5838d125937c6315904f144533c607789bb0aaa155c6d6806a9377154c32486150bf6080472349638aa626ea4aac0ef131a03bc4aa81730bae419c2d9896294db154c32486151cd23e5c2fd8205213636c4804820a92c71494295852901922a144b18907121a21dc4658b6911b6153c1ff865714da12146784a858a4a154c3248705104529b648c8877150a22e24b1c52512b724647c4495582e6419c0778a6d0c4e1ce4243895512b606a44b185010a06089411484810b161a0c2aa8657004a2bec21c8df094db03bc53680249ae706648204d6f889613aa5c9c6490c2a2592536c0ef14da415c06481730bae419c4e9891909fe288c5c98bbb120e243443b88cb11b60ffc2a790b919e337544474bbb819216cc7404b938c922592536c0ef0e8205cc2eb85b314da2eea597c26d1d3929b60b99067019216cc35490ec93a7139424b814d1f9925962a98faf0bf6069e41f858a82e703bc0d381730e723b044b1862f1c7105ce53680ef034e274c5f68b2f071614941378b9302e6115c31a8e4d12c92cbe597867317f12cbe103865707162cbc7be85fc99a709f467b49d381de274c0124b9394da242c48888fd19f6208a4e9ca6d01de069c1c5838d1ed6274c81e43a588660e947fe893c95b310cc6b749d381de29b40d3891113a623f2108c33f0421274e1c5838d1ed619cc4e9890b19f625bc27284e315c2043c18784250422015a4e9c43321c2435a0d3c0ef034e263639c8940890f1ce47c141a794da03bc0d38741090e00945f6892b8cae1cba243ca6d034e03bc1c183811ed61d0481e43a598b226ea14ec92b1119069e53680ef034e087c7bf8525004a415c4518911116e0cb447e85dd19a614941c8838f1ed619cc04a866b0cee0e9421989d31d6217f47e6821d0e45069e53688a3122222dc19688fd0746069a10ac391071e40f47b541a794da228c077890b0c922b647c1872f14da03bc5f685290a16415c46c864911e622dc4888fff11fa241441c87fd0f7e16cc1c78239047e22344648cf91f4e0ffc59a83f70c06316423d8573094a121c09081a7053a1d34678898d042a1d6a56cc0ef14da242c324890511fa2b64292872917da236433c85b311920ffc2b9819d049207ec75890de95b303bc536890b172629b448888b711e6242c33980ef15b2025433b8649074a177448582ab1d6235343e78095032609cc0528795160b136424a43a58f360e947ce84e495b30254077864914da228c48288fd0a9616cc61f8359160a43cc6708d73184e2b64758885b0f9e35ec5d08273014a0b0c7a48193100d437e339809510453bd613a8ea587123bd475250d3801600343c350398712009267bc4df19ed3d4e24b8807052a06347584017917223d444788db002e2172536cf53128229b257dd039001a2bea85cd03d2171432e1c7872ea1731cb401290918cae0e445b44a6d81de3d4c53690578a4a3c9c81e80250cae2b34582c52502a2053458284ea9ea73d4c0775043811a03627a9c7390ce63d4a81dc38b19de01a27ebcfd71f7b13947e6849694db03245364773801200343b94f979f0614a42404e6980a601547344f838c921cb23cdc55f086a1e6a7bec4e100493d4e06485b3012a43ba670c05119c11dce3b987c29e4f14943964e699cd2015a777c3830a561cca3b9c77313aa1f6a762c8d111b6225c6bd88aa9d33031c0184e69885a39a271bc11700d5374e31187129b8309b4695897f1a4e148c293880e9adf1ffc7234d6b9d323ac26b1c8f5099a21720bfc56102fd354e096812f0525353e424884b13aa217267cc6831ac617f25d5cf571cf12d963a38715079a059450a4b3f8c32439a108c1fd031a3bba077c21101de2404484854b1af2244c7e78b3e966308d43414ab1847e0c7a4b2c1f90639250627e8ab11a0a1c3450a8b8902523d4a409d09111a10f460068dc0842731643268cf881df3f3c10983d1120a242c40980ee922f2ccc67640ef81de272427e821307a20e5c3398fbd2085204e2858b3087a3084410980ef1f9e0f44285881311f2) (q (ReplayFast.packedGroup 6 0xe048485097871e424639e892aa11f2cd44605077801200340058790a0eb154c838c6151f5d419e1128682a0a719fc229868483571ab40d54f37871e3cda4b0c15512c13a5e1a58e9683471adc0d14a7f819229fa7a0c2f51e81372613c8dc89fdb196479385591c22281c396852f101e16c440d823f0c023ebc2268e5086131a4c1844f7d8d7a3df2536c96314d9332638b8fec981f33246074a3b832e28ea562c2db15892e460648b9095af0dd456b4fb784de27ba79cc0c91f6d3cde3318f3699e72ecc679496180da3ce22f7c5ef12c13aa602a8ea8968b14b45a24e9780a23a5a6e6c26f1b990e9629483a4849f091c127432f8d5a0cba827c6ad2155068e2dc81a2992f015464b43c980aa0f2281dc48f21653e560648f948b27153c2c94f259e4a03e26eac6bf1ba9269e29289a68d33130434c4621860a18823a7c0c90e9d370616f8dc08427014410950318cbe40ea155c2ab16513f1e0aa90309ef709c47bd4bb981922ee258ac55d162933562ab8cd4970f12f45c34d198d763462024c0c90091011e06480469aa306f46a84cd18ac23342365c0c90d951b2606486c892530c144944e9d8aae3a72543c2db150d38d62378fc6888301c471a43bd88820ef2366c5510d993ec638b8fb09c7b050c84b4e1587aa38526acc22d1c790eae03c807b0755187630e8d5892c718544b15041a11e222281fc8dd114e217c45d8de7112140e63438c710901408648388cb216a16fc43b43d7917623dc42f8d551af505c625985530c2a1a9c2c3809302e20f5a80ec1972125392e0c88e4aa00f145458c4ffd85fe1b6a7f8c19705ee3f767258fd783ea07c412981c49f7341dc41f85fe9f3b38e439a4f778d4e05c42c34e9f9bce214a6d0c73d0e62049c36d896d0caa29640a68da109ca13ac22584390aaa1a9c14085889d230b8436d4de786b6098c6f34e818452015a655c8a7114a21ec44d85f11125260647688f710da23c465588848c4716fc437412781de000c4c084fd0da2124c2728491024e025431190b29bff004474084ea9bdf3f147eb4a4584860712337ca450cdd14d62ab85349b7f019c035806915f532ee13686a7085e0f747988e9113ad292e3fd888e92bf41f440347f78446089414b424f87222d1c5d9898e82470024869405f8e7e2a22001c0ef0baa176c1278a590006242402f8f7307ce41d2001c24f01de29642ed85d50b66000c466805f11ba0ffc1f38ae68007093c07785db0baa000c452805f11b623d41f38a67111d000e12780ef14b2017c0018fb10bb617540918897113614541f386b71855048e35b803b07ce321c4af87f71152048c53a495f91a221a44558da7109d1fde65d87f710c221944228263191e257a3fbccbb0d6e1fdc2628dbf215e21f45258884990f02ac17c84d71bdd000e077824f00be176c2ea87490006227443788d307ce1dfc443885516470dac86143c79d3e15ca001c0ef049e017c2ed85d50006230444a88bd07ce299c43f405f89a21b1a001c54b01de093c35b85db0baa000c44b83ff10c60f9c6ea887a800703bc3a4824f0bb6175417983e70efe2c8c4a7800310c2299c436400387fe152c35b8c87098a375435b879d10221f54442851500be2ca42728fd709c61f5c61e814d085a09c400183c69b7f1a8413188850a2a421a643c85314ce211a3fbc84b0fee211a591c869110237fc4274ac584da3ca47dc46c79f3a12ca1f3c2e107cd199e16589f087cf32941368e7b0d4e39542af907c849f03bc2ea83e70e92199c44f88f91206241c45986ad049d199e07783e70e92199c36388a5122a3fac7f08b0b11711b1e1f38673012a03bc3a486d10cce175424884ed0d8e24044fb890e8d8f3efc7fe86ad181d0f9e33380ef0baa3efc2ed85b307ce227c43888f911de242446289070d8e3dcc83a86ad0d8e235425e88310fea1edc6858857006e0fec23d901c8d8f134436e82c305e629444598d7f10ad0f9e33380ef0baa2f9c2d983e7122a24347f58fe120a6245477383f515fd0f9e33380ef0baa2f9c2ed85b307ce1b1c46e88f7114e233443c8b231a160b84136885f129e2b1445d8a5305a2401c6bd4b2387fe2b9a562cd0b04da294c0ce898f158a36fa363c8a710f213444fc8fcb168227e459188ba87cf16cc07785d50bb6199c7bb8fbf0d6e3f743638c8711421eec3fc883511ae23c425e85151436017c7d588d7097a20d43fc87bb0d5a3fc41f3901d835627a2643c5b301de3efc2ed8fdd190e1b1e35b81230d8d321e2d980ef0baa176c3338f771fba18e435b9013190e19ba809c26d15ea2b4c803c19d06b236fa7eec6b709a23b9c1fa8aff13f22d047ee4f779202227485b89f909a23dda7fec8fb20962b4a6ffc36b1bfd3f7685288a09f87004406b4f9d8962210c7484f9791ba18e446b4f87918e18e44664f839f0e2402333c0ef0bb617542d9873d0e62415c81e872d0c6e195c333809513a613ec27f8afb07220e0c0a68f6709d6107c4bc8f830cdd25e647c890312f2241a7c1cbe714893df64528877215a22e2522ca451f850e5e27e83969d8302ec2b94e9189c63a442754ea587020e0c7b54e9d8c66063c2c54e8188da10e273bc8f102be2162734c1970e4538e60378fdc950b0e3c39a442f80de0044217811909d526ee0c9909292bb08744a4492d840a41c40344679a122) (ReplayFast.packedGroup 6 0x332a127c2e10aee2f342bb8d6f049e368c6d484891eae138c6c1893b103e173c7f286db168e1ca4686424f8aee35bc7888cbb049e14a429585cf0db61ca439290a3037a318485d479f871e3b2a127c24f0f3d32ee2bb86df092a32ec82b85290a56326c88b506984ee2542517ca2f1859093e2bb86d122ee1cc4127872c997715dc36f8a77092a415c1368cbb12a2441a82bc2791a7602342cf82bc9e230e245ec82750aba0aec788881f21c535be10c8576945f28bc6b790f6a01f09d467b4ead8a5214ac00645778e7a15da74fc3d3209138de294865d08662b64275855f1c6d04b60b4812d1d5936862a58dd49ad7028424a4cf189ae399405582f91ad6135c17c891f012a1b7a536c8851d3e226a4bcc6ad11a519be6d189790bf915de6c7857714b214ac337903d14da2f548808b1b20ee20bc6ba826f0d4e15246eb4a6d8aee29642958a6d07ce15dc52c852b14da1924397903d1c6641a411f823919f2316467089799b4615e43004577a07a15da395c2f7189115de3378e5f0aed19be82b8b368aef25042bb8e330cde0a6c72d872b21ae2c6a395c72b0e6214ac855472b86b20e444158e1d07a22da47418cf11ae919be2bb866f21ae2c6c880882f001a002400590770f5e153c6eb8d8f1ae919be6c78e330aee41a4337872b0e62142c295882f1d06403c8bd472b87261cac6d0466f9c6615dc834863712823d9c5f3862322f614ac398814d09d6107c3378978a2f720bc83b8f231c4e375c6ba506992da1cbc29583928aef15dc72fc4d714a115de719894117f2425c32b8f27212208e482985db0baa2f9c84e8fbf22f61a9c8be857720d2180c8bf91810d5a397a8c0c855110e22746f388d2a2ff215c46a889f1bce222272fce5f17b6225a72fc6fd17b6397c4318dd7112941a68298683012a120424b844720d115de4a0909d1f7e15da8bec8b3115622a44328dd710f945ee4a085db0baa42747df8b3322f245ec2bbc4ed09f612041568603181e1c043568576a2f7124424b90690dae0f7403484391f76324a84ed09d120d45e62bc8094a2ef14a450251759bae0ffc34e8c1c9c6738cc39f903d213630ec0058d75176600340049077006a32dc00a916d105e265c2ea878719fe152c8ba4cff86fe0b9c67f516d8b9e45b28bac3ff1baa1f5a719c73f0a5638aa32dc65b1c6545ce2058b46985f06d41758b57185d45c68a483d9168d45be32d8600885f13ac271812b085d45b63278eb48373004c005840b0cc606e28b5c40b0b5d45a66a981689b730e2c6dc51678cc210142d451659ab21a028b1c06d00ce09f487151618802002a8afc5670645457645c8363111d456e23784730b51438e8718324a2b308ec11b85aaa2af08f412085aaa2ab080430d85fa971f045c5c7896e9adf11b42348b14971f35bc5c75153968e203c4b885aaa2a31bac2f145ad806600d42d6514f801a002c897514d8ab61574897514b80e201bc51784e2968f16b45a385a8a29311b423485a888e316ac23885aca27f2ebc89f4f879f0e231289fcbb3227d2ebe1758baea28f08845c54a8f8aaa155c0344a2584fa2892311ca8f1186188c47c5145903e0c9225bcce51f6a0d8c25b514384be086c112831ca28325bc10181f91f0a01a289fc27505d62ba440782baa27b00e40fa513b8b1208ac2c2513980da01bc85c513783320a5a89ac55517590f2e12a837b079544ce12286008ebb1eec3fc88350eb944c63d987f1105a1d72897c035006212e2884c0cd05da4424693512d8732428a895c253036207ca1ebc3d7114d292e52588a4a253176c88c4ab195620c8a893c6870cfa08ec12f512581aa2eca891c25303e5361613d8d84a243447c3d5871ca22312c425988432221447e58c90c0a23b288c2c2511b85f2297288cc30114b93fc62ec8ff0a22f263c40789d6987313ac61c84e4a22b057c1689113806e03aa859d0b311f1357629185271ab92ebe13a8385175d444641d84eaa21f12c442184e2a21b033453d510b8e123b0c2168e6ea213203c15e5107806200cc15e510586c631aa506c6e31419440e6948686a2032f5439e903d21ae3c8a7bcc1971ef143fe48a8fe12201404e2dc90129b1f1cf42094b3f84de158410490ff1b1e192c005811506462cfc7264a5b8e321b8c52d5101920e23fc48a887700ea223a87fc64d040e363a52dc8b914b6223a87dc567033608a45c550ef80a206644c450ed9c9a015c0878fb6a1d3176417b8ea0a1cf09bc7268e4f052606640538056a1cb162c04a858696370cf40068bb31c4e304458d50e39b9e0832738c2750571296e48a8f751ce11a7e16281a50d3e296a870c5d51b19435e29590d3871a1cc2861c15d09f215020adc15b0a812ba613a8ae8a06340c413e81171bf142e621a8124a063197c10390310abe42de21a8600973b09d415d8b9d058142d658c890ca1672c6447d50718dd21bbc48a4ea58e8241c481e8bed1d4a24aa838c7410e6240f47524fdd832e3f72832c95510e90a7614e88a29b1b154c6c6500f8e7a104c2a78549201e419446b90711e45419639e85d517c2298425d869d0a9242cc8389065111542ce71387671c39403e2a5900ea15f29d445750ad90fa1d9c4254ebd9d7a0f9a525c8b9149621da855d097214b2ecc19e898ea13b3df446d445388a619fa838d07121212e061c08b80a137))) (q (ReplayFast.packedGroup 6 0x3ac427f85251f4e14ac0b8874104b615dc3438ead105e00240058a2315f21e1a0b8c119049e03bc29480a109f6120475884ff131a14947d381710cae094482986810e523564511822104563ffc1248f950d923ae416181b117ba1686055829882e314ac2948704817714a432b838b18c1028605d898d0a5614a42928119049e03bc0b88f6b0f12028481d8f5707de0fc424085a11446160c08681290bbe1f3a3c4c905119223f42db882307c23f4a382c82f20ee2da4362c5bb1f1105c608c824f01de02ec4c685251f4e142c0b8882320763d5c1f783f10d8a1a3c35490628d8b14ac29485250d8a20bc79187e720ed1b1629484810b42288c2c1810d00d204a42efc271052d168632b868104a2015c0868a8f1eee01a20b8c98d049e149408c8fff1f4e208c1f082b302e223e453c88c282e305c457c890282e32be446285c10bbd02ee29585290a4a142c08c824f02e23dac1c580bb0a56093c29481711ed604640778525126202845f283ef1cde01a2050c4970922136405480a114463aac2c240bb921602ec47e45778cae1d0412a90528177232448285b711b20ffc2a788390f7e3e9c7bf826f12660fdc25285950c7602bc0ce80bb058222320b8c24f131a14ac294852502e23e4c354826f10462da43538be51cde2a3a0b8c525023215dc5f28e6f02e20fbc49880150f221f9c3c441718232093c077898d0a4a3e9c13786a702e239ac2bc8657089e1a0412986231f2915de2928aa0874b09640fa822b0d010ace4838af911fd06e62dd8cc682e314ac2948ead0016158a08cc1190a4a06e47a682b3055615dc1d285c9172612240b84577823206e42ac85251e9a0acc1558659209215dc27f8eb118b235345d0912e8aef274c7a643a59e9a156449e84e513a605342be9152856719642ac85251b722b644a68cf28373046429281b90aa2193c2e48c3f14e22fdc8a941b9823214943278c3f037201b45fb85d10f5d06e608c85250372193c61f82b309f63ac479387410b4233cc24083a50aee08e48a68681045608b45a845a18a4a01c42048d3b1e5628ba2bbc4fb074a156c2ce8439134d0e9661f880f09fe14942d88407205630e2159c1b90232193c61f85251bdd06e608c864f0a4a36e486b894d19e6102425c84b109a620ec74784e5209a13ec7ce412585861b2208cc1190cb2156409281b91e9a1cb415583a508161e8c2d4880f04861744339814d072217ec82681ff037d06e608c86590ab2093c294852b0b421c1415981b90aed0ace32c8559056610d420587a3101e08f470886730bf50ace2ac916f194208fc7084119824a0464362881b0aa21a9c327872d0e6a2fdc2d58741056631fa5eecedf0d91206e362811910363a7c824864f1929206e3278bdd09fa13ec12786c50232049439687350e822fdc40d8c7f071e28bc75a4c7f8e6a34ec63f855b22a5206e008881b18ff1cd41c98d3b048645aa5fbc06f1e212f7608c812509c6368c4e98f1e960b156c2ae80668d8b1724362457d8afa0252362c119024a093c327898d004a174439687410ce6025455084ed09fe13ec36287af15f60e4c517881b965e029458247af80de05341c88c3909d6004c2ad83d918fd1b162d98bdc823304642e486c482332634327824f1f4e14ac29481251ffe046475a881b0f5e13b475884fb04a212045ee90530d021ca41108249037a2fdc46488fd0b8a21d25fbce330d9221bc16688868f5f14ac294864f02323ad412781b9081616bc11b882307e638642278680837332541e988228233263412785290a5606e409285b3023213b45ee8ead0f5d2f767ff8fa717ba3e8c607891097bb1d04714411982322a8470c80949543093c4114119849e263429581250022208c04a8f571bba046240dc663036616ac68685ae8d8b15445ee83ef0aed049655081248b4314a4295881a824b193c2d0872d024a093c4fd90df09da3e9c2e48fff21ae3d942d986c51fcd168609285c90a5214ac0dc8bf709da3ac427e84dd0b42334c3d7c00902462da44fb87ae99a70e2c66980688b43193c2ad8fc71d5a27340fc82510ce6092404a85a107bd2fde2958529024a193c1278bf7103645e44114bf7849e437c5fc412597ee42ac6d181250a5214ac8b08fe50c9e2d1c75a8c951cd601a408b8e8aa15715441f7893121721a9a092cdb92092368c0924bf797ee36e486b864f0e6a0e3475a90dd2202138c4b790aaa2033ad47588abf00d6045c275846108d216bc0df82590d0208b48a350dd8ab6459a86bcdb905363bf41c482750cc2437458d50b984fa16b2855d1490aba2b825adc16316b52fde12785290a56193c5fb8eb50e52318441150a389021a0282bc90b11fa18144884e338b82170c4334c619d6213ec26f81f904a212048b2832097bb093c2a88d730b11093e12785250f023b9c39e8bdc954325a432c85591b0a40c413e8e3715423ab485c45778a5214ac8b941258ab6459c092424f849e15dc71990570e7a173c3278be122ee1cb4397852b0726090c6309152a0af15dc39e903d0b9e193c86b8bf797ee3ad27cec26f14d60cfc10e83229e231cd40a68c3909d63b2e1ec8c949adf102c2d44d3b8cc23e72686c55b081532ee39e8d0898c316bc2ad8e349277193c4b647258aba20dc3e189f70f0d093e2bb9069049e156432c89691a762f645508435212e) (q (ReplayFast.packedGroup 6 0x2bee1ec840a95c337944554ad9822a30e2315c62b0d012b362a885c90b512a860d78e048b2f165c4774a8f8012453a546c38314e71d046ca4a3b82ea06fa0e2c16d03890ec632783b0945f027c7344a2587223cc400491069443157440349d3843a0832357c1b50d5d26b6450835b1115269e2ae81af08e126362da8d56929315446ce41959312065402b491b8592246a194c3290ea524f62e58551168d24b64d68d748f9f3bb41e247af84de121a3c8c23920a51e260b8877d918a1dce2e088f88e0b22044f688da8dc3098c36086a28ceb19d411a85fa8a4b149427546c7841a2a2a343ceb91fe906de1c781b704ee0b022f2c253219915de8bf88b28a570e3c79945298d921aac8c088b08a4b11a41ec8c3889bb064472044878aa21a9a1dec6e50a9a289473781f7083e179200ec01d0efa0ef2217d0c71bb23a9a155c17d0d4d093e2ad855d00d1092625d89e48233161c3408235107d02ee46588db141e23fa048c0bb01220464127864901de092421782ab0aa618544b18d8d21de308c2c385fb196a4134496883e885f01bc29284ff1d6213ec62c8d4d09021a0410d8225044625245a880668557092404886490176137427f8eb118b20aac6a68071086610bc03585fd1996029441f8b068557024405d824f090e3ffc15545259652138c272842d0212316483042ab8492046412780ef012202ec243864909ba13b427f8eb109f631646a682ab09021dcc3a0867c8557024432480bb05561cd226ecb2920923ef2155c2ab047241244e984ff09f6316485142518b823e8a124c119049e03bc04880bb0c92391c1248efd00aa186c8aa825109021a043528225044609645a543518332351a124c65d0866261c71b41b98992279205dc0bb0a52046412781b917da03bc2bb41b9812202ec092824f0a4a3e9c08c852b0a52192407784850aee41dc41781b916d1049639d83508177093c2928fa70a16046409288c9120a236405d868f166902ee12780910a52192408c80ef024a2fb448284dd01761494295882307c209243cd90f30f9e02842a98ba08143368c1f985fd089e028226ec8c90b7e16dc43a88fd04a6154c30a83c99a521a02124c6030c2a37cc47e41258122046412780ef131a14947d3812504923e4c35485530c2a372c48388db175a3df2124c1190122093c2928fa701de09247d1839782e216ec2de85530c2a372c4334249849e14947d38091023223147d185c70b8221c451d88f8824b14ac29490310e0902ee27f8eb109f6137462c84810bfa086c34040a1846a1a02048c24f01763a94124824f0176049448880a1023222dc1cb86c7024e228c196809109da3ac424483c9033218ac2c643c9921624443728fff0dfd024608c86c709a6138c2728843097220ec0a580911f9a3c546068c3f055e0ad414943978492093c05d81251222046448580a101de0e5c2768eb109f61b847e843978232138c272896f221e210c08a84d309723c4c41d4249849e02ec7528119049e02ec09280ef119223647d388b704921a1c27f8eb109f60e5c51190ef0332163435283e120760a54451890507fe0f24597872310b621d42df8bfc879322344aa8de7144221d21cbc4ed206e2442124c0bb049e046409280ef1222242c050824909da3ac44fb88fd21de36b4755412581421ce41cb40bb814204640928789024a046405083c90d8e134c05d812709fa1e4448388cb10ba22e42dd8a3287930284128812504de1a9c05d84fb1c9a3ac40508119049e03bc1e486e11cd6309c888848b14d60a4c0c983028f1326143a08731207a0e0c56646e19be224c43d7912f0aaa0fbc89d43c987121e22092c0bb09fa13ec75884ff014204641e481270dc204947c9874104b6288c81c4125817613ec3708eed079204640508127049e3e9c75884ff130a1d0412d90390456400449e865515f60e0c09283c4927b1d0434290531dde118461646e1823202841e4812701761b843c8c6a90f21206e12c819303e91e4627e8fbf09f63ac427f84ed181e1bfc87781990aae15541938b511b7d1b86127811901763ac427e83c90142049c7d384ff120e232c2dd8a791f26288c87781990d4a163481d86e105290f260508251017613ec75884ff049e1e44244848f04de39341e48f9d14d60a4c1c683891ebe064c0b4803b14e51ebe08b8b8f1bfe13ac2308681043608945c54791849e02ec27e84fb1d62028408c80ef0f220e2472687af1be235cc2c647af9f4e3ffc3648bdd058638ea3c8c119049e03bc050878904de39341e4831d015607e410e821b03fa00e47368b4a8f130a6c13a8efd1b9e195c32a8115163502ee050811909c6139442180bb0f12443c25c84d30122052c5d9883b1e2a2b8477e8fbd16ce368a3c4c119049e03bc05084e509c609243c4874115123d7c550903b178e32645468493076a09741dc84d9007603d23c4c2490d0f093c05084e3154240ec6d18bc7092613648368e39175a15ec81245df82e23e52124c119049e03bc05084e509c6043c1248aa084a31d043b842499b463fbc7fd8a23031f155c0c7858682e316d42dd88c2817702842718071178e01b47de865707161cd2050c529014213ec2408eb109da263412781190a5603bc0b88f6b1216244432b857704a202ec37288b70d02228c19686030e0105c608c824f01de14a405084fb0902) (ReplayFast.packedGroup 6 0x3f547f7903a86df156c736427f91d6220c46785f11159020e27680010b9e1f8c7118bf1014a254466140178b9e265c7208b1d115e221447b88f51b8a2dd41b186bb0fc62fc471f80a51986100470c83f300aa113c12f80828003173c4cb84ed1c822c7425d84d709a2005c13f836f000222bc44288f710a623445bb8b510d4e25442ad87d28003134461484d70976000445d889110f2217c4668cf3191e34c2000cb5109a21b8c00088ab0a2a30ac058c26f0d4e25442ad87da80032d4426884d70b1e323c00088811d2a145453a8bb510f5000626884bb06c617c446987e50f5221a46b288bd0b8a39f429d8519006e057c075819f083635141f480b1079e00021b7c85d10ee23d445c888f11b6232c0af82c7006e1e3213fc4d10b9e13b47208b1d04fe004c2ad8dfd07a629ba13fc4ed04fe15642ae819b00aa0fcc24b80a50f86328c87b836e84ff345c030816d044608ac60d8dfc802f134458e85cf04fe1b5400b828f050608a44038a2100c2004c68b4017963a09fc36a894f09a230a426b84bb0b9e265c2768e410af2026400b8e4f0ab6157474a87d30f9600543ed83631419393e2e784ed04fe1b5458e894f0af20a1435347f79106214445682c71c9d005e42e88b9111e0b1c00b47c786c639f22bcc2951e9209c424b8dfd07a616b213fcb1d0b9e265c36d828b04fe1f1c3fb8e190af2004c736c3d31bf91fde73680550fee40e2736d127089e40e4735915904bd393e25d8c8b917e233c42888ad10d6322c6984e418e863b4271bc5110a8138a62e78bd10ab232945d080349923324437d89f70c0623c42ac8647000a16ac51d85fa9b87370c5274e0b8256457a6aacbd3114d2dde1308ab2925335544948b769c0b33944474dff93e2400c1534cb9997224526f7c8e111d218144724c2391060d8c4564b1d98462b3432785cf163a392c17085510322350c3348b3718521b6431386151f2218dc31489890b12265c246857d14d62b92611cc230aa2173c58e827121d210040098997166e3bfc2058651044d308e58e81910b9e392c2a8898904e21b5480880ad09252c7658e873d0e8637bc2a885cf21de265c36683ef00ae43842c28a77015a33842be8f9109a21b5424b8cb11ab2308c149826d21792c766f785510b9e3a4458e86db1be20f4c54b82810d4d37ce42788d1165622aa54fd159153d37c62a88dfb159937be2a885cf174216b26f0cda7112d36fe038825e927b2b34328893c9b6f0d8c1534bbf891a408a5bacbbf1456221436f82f910a6234405c89a910da0b0c6db8c9507a6230424a8037098a2dd25dfce0b11ea371451588850dbe2f8447b82f3115e0d8c6148bbe9b6f382c47a8a2b110a1b7c5f088f705e622bc1b18c291b6e1b7c17988af14562f8417c82c31b7e15743e980a50926374680584949b7f221442988d1017223dc1b18c290b5606741534db79b8a2efa6d9c5db135105a66b98a2d00de3a3a097c12f028605a26d6c8850a22220a6b5c4b50962054c6b54d719ae23a3a572cae516ee1c6a6cec6eb0dda23926cad01f00ad35ce2688db30f0135c60378153145a3b9a6b5ce8f01ae124c008850507e535363c0909f0969351e05c86c109822de269fc4d71ad534ee0cc80569a1b05b468b4cf389ae37445484cd3815e0a920adc4f102b532666ac8ed6982b09b41768de11a1602ac26b880b0dbe07640f382b9182a03fc1ce91688873452421c4c83940244ca29cc1530a6714cc048853893731d044dc4c7d9dda3b8c02b49ff831206b40f849dd87ea15ca2b7c1811f7215242b7457d815a233464c885f106622ec669857d13ba224416389ff052e3de40c88879006e124c09588f70996057c53b83ef0f9635c404b49ff9932217c41988bb19a615f44ee8891058e02b40298e4d026e229c6aa8bf104c6379446e49dd815a0b845158f9f0526160409b84988afb334c41988bb1932217c05680530976134447b815f13ba224417082930afa37644758cb113fe24524eec9dd1932217c54880b9106622ec16388f702be12ec466857d05ee444c43c457d99a633842be88f71522326442f80ad052a160c63e8c8293bb2a4426884bb1932217c4ee88ea99a7326442f826d1df622441f78ce114ee23ac25d8a91181b120c6064ca185e633aa641c90900a2320c6698c9905c2328442f4cd38d4a02b47a482930af63c1a650c89101c224244668c83007215247f88dd710f131f624d88cd099617540568551106622ec0af8ca10b0a372c2c383ef10f2064477d87cb05a200dc63e878d112131f62a885d51b9620cc02882e1052604a404b80cf22e634fc0388c7d1a29328641988bb02be126c2ea8627122a32842c18ce111d632c44ff4ca1815a014c54b8a6b07de229c77d8e4905c22f4c4484c998bd600ec63f4c83919a0ffc25e85851b960f841f888790076015c2df8c7f17fa217a63fc0ad05f2135c75780fe98c31a746eb4c3f985a01c411d8d290cf930b66389102984709bc1498e4f015a08ac02b4c0d893630324eeccb113b930366588766957f02945da8abf0ab61f2a30fc5530c3e162c0cc81911d0a112c02b495d92ba36da5fbc2c710b52fb630d8c830cfd24b65d9833d12592a1632f8a8497bb17346e54b8f87121cc25c5c86505ae212a597c2c313c9198e331872c963715447a5492b870224aa583c6572195)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27dc472441f8b9e00045f084bb0c9e1cf462286031a4109fe13f83bd802a0be42e78b1d10aa1bdc000899713ee353c194885884ff020c00a82e10b9e265c260827f117621f404886c101722de4456427f89820004595424f997202446f740b184de003c052827f092a124c0c2845500a21422041c01505ee0b843718001163a173c4cb8083192223b2041c5cf132e2c74000801505c20bdc04180b1049e0ca62ac8bb4849f093c37186f7065237bc37d43298dc614444fb90c0849f22c44708e09110d02c6058824e84ff43ec5a8424f976a156c13789510fae14ec05290fb1af902c65da855904de254437186bb049e0d641b184b71f6a22c405890db206a0ef2127c55b0e3a1c6c28586372092093c05290fb1afa39e2041c6e300022c742e789970df6303c3018bd10ab2191c7318e2880370cac19440179cee22d200ac5cf1b5212ec5718cbb132e08642688039002e206c00d8015115e221447b88f51b8a293c4688853110a22bc2858cb11d62020a00ac01b043200e42e7801719d2206c6d484d115c632ec0008b1d132e09fc2858cb11eea136c758841f11a622ac35689d5002a225a20fc50b0a2a22ec448885f0f1a355213fc01b1b52134410c85cf09762b8c65d8001132e37cc208827f0fa622ea208c57910b909fe2e78997000232ec6d484bb0432134400d8df3185200e400b881b163a1b8c2a08c2b13d209fc6118eb10a760d8c5da80b10ab2045c5d5427f883e38243c5401b802e086401c8da909a2173c36d84bb15c632ec0008b1d132e09b45fa8c2f036a3bc41ac85590ab607cc057881f0ce216bc1fa8e350a4a32c413f801b082200cc6f94411920223ac65c86ad188900ce35c84a4803723dc46887b111bd005e6d484d10432173c5718cbb00022c744cb894f006632c400b801b115e23b447b88f511a2237c35689d51136120c35c826d129e12ec51b849d015e0fd44eb8b11070e441c403855b22e212341ef401b8b9e265c0008da9197608642688033196212ec6f985cf132e2c740008da919762b8c10c84d1129e00cc00b826d196212ec20888190fba22e442588b110ca22ec45488ad006e171423d854102b60f8c51b80af0166038c15e801b150110462e78b1d000236a465d8ae3043213440198cb109761f4c35c854102be215442e884d10a221142e284830d5a150424e83f508222f4455a8e768fa72cac42f40178976005c44888dd10be303447540179962005c4578dc31109005e65884bb0fee37cc6148cb10906107c00b849d07ea30a452d85f10c6e3a542d4478b82be211a20fc48321590fa653688ae806736a426882190b9e2b8c65d8001163a265c1f480330c6e191c7c8841f0ab61a9c130826f04da24a4614871b0e4915e645c8579111d1c9649488bb1122237442f8c8f1bc9107e4a78725129e107a019c94f0066093c20fcfdf0b5900ce26880130ab632542d583d3080a338401985330d4e09bc8144033929e134403681bf04da00cc2458f5287d32c744a78da909a2173c1f48ecb049e45246b7424f8aba2c14127806b1d690fa658e8da90432173c5718cbb132e18dc3c583e91b46107c4a7826f0fa63d4a1f4c4d107d240fa3e9c26f157e25445da85490ab620dc8a887c30c0a1e1a3c5c6371b4613441368f5301321e2c58685a317691e2e25d83e911ee22ec43c885f162e23321f4c4d119921ae446888ab10d235946f088da80672d347d289d6800300041708b1d07d2253c0198b051759100646888db09de233a019c00105c22c741f4894f0b9e28ac268821904da036488b82bd0ca206ec019840519290fa600082e1043200e42e78a2b09a22b8c65d826d09da265c5fa8c2f1de244ac40d8ce906b205442ac8f0b07323e447808cb10a6209fc1f489e719bd0fa63ed88d084ff3adc46d40018b9e00044d484d10002173c4d484d70002363c17b8ae309da2c742e7899704fe0fa443e8887111e1ab427788830a7621ec5ed86030802381229dc26f0d4e3a5473c8da31cdd0fa62e789970002363c17b8ae304fe0fa429d82f709da1cac01c8ce90fb61e2c3e988b909de22b44b780b08f1713b442e84ef10a23e144b7878a8fb713b446d84ef119e00567c2896f00291f4e276857909de17c43c6cabf11d63fec24b4579922a3dd434c8a4e8a77173c4cb80011b1e0bdc571827f1252173c17b8ae31b1e265c29d8579122a355442f45799f6215e452a884e8af30b1c7d88a551d8914ee45d88ab14ce224a1f4c5cf132e00046c782f715c630a42858cc10a7622e445d86e3007233a41f48c2a8a7733042e789970002363c17b8ae304fe14ec48a885f058e00e467483e9125235ec453453b9b1e14c428582f715c6293c7d88f91167e0fa2200c79b1c510fa6298826f0d4e156c5208ca284ff26a425d88af110a23dc47a8dc51c1e221442988d109da020e05c88f7146e237c6f38ab3113609844b7872b1f0a25443e9400189da173c4cb8e410002024465d873d17c20b0c17c8b370976005c041888510a6237c46884830ece142c49d4083897602442778c8a802f217447a888f11d2351c46d400189da39042e78997000236a416182f9002e020c42e88771172223c0af827f17e202641e7c8cb06df132c549427f922a0d8c46d869913d1020e2768001002e13bc04180170b9e265c13f849309223f7c052836f1c52) (q (ReplayFast.packedGroup 6 0x191c02986190d02111c5474abb821213a255ac1b50ba22a7a0e2c5db09ae396c01c81c503e5194e329865100112ace2ac86510e822edc5cf846b18863ba404d4a9f8ab236d2547c559199d2a0616f8d2694df31144574a6d8d523fd252dc5c11fe929062e38ff4942313343644a0f8c4e29324d9c16d037d266616e8c49182e289a4a2c6ef0dea1abe45d8091115911c63578471036a248c4b88151057a101c79a49418b8211ea332c52f0a5a1992496c3ef0b0920be49489be84671c64119871c905712fc2a04827872200223ebce390e5e11cc39847c387e612523c3c07107351dee170829284431d0c11040218922124c22b80208e4339ac353422186861c4439084fd04411c861a1870f0e221164319826f001e1c8461080571b9a023c754472180a204d40c2422186861c3c388826f128a088460b471f84de0d0c3bd46938e421a4c38f477b9d8e3962319c26f06861c3c3888999139e18cc095901103223eda34ac73f17022e141e8ce2d005d07860af8b608247446c0a3897f03c200ea005c51114e900260178f6b14820f44006800b0012048c56a882a8247048c6ba802f1ed60b4c0918d75005e3dac5208a6920ed19960178f6b024635d430e882b05a616f452086ce8c3b1dec0918d75005e3dac2de8786867b03246d24123805e3dac52083d10246169434a4123805e3dac413882b0e2e2904006800b001224b43e187d705921b24367833d0d5616cc09181970c3a362c332433d80160034004802f1ed6290401a833d105d24f60178f6b104e20ac520800b001a002401a833d127a18dc3eb82c9105f1b3c2d985af142220ba0f7c21b03dd24f6413893d12811f5e413871717660034005833d00121f5c16e912d18220af24a0c02f1ed620ac38b80c917660034005833d00124254390835906c61f5c60882c0927b142c28a8a8f1e45209e0178f6b0ef629044d9802f1ed61dec52086c88f0f29047d1477b805e3dac006800b00121aa456a87c28d3f00bc7b58a4112590f464968b68805f41dc006800b0012209c09183d11c3a00bc2f5877a805f0024005800d1c263c8c01a8827024624f441783ff214a389c017882b0f0e1a5434f8dd487a3002c00680091c260f4479148278012002c0068e131e46283c70e83d18f0e1a548528e2714820034005800901720f443e18743128228dc41343d18f0e1a54017882b214a0f447134a0f8f0e1a54017882b214a389c006800b0012135c6618f23141e1d0c5b483d18be20f42507c0090016003426b8cc31e46429471389fd105e0ffc6f48da11ae91e1e04888270012002c0068e131e46120c8528e2714821e1c09185d517c2135c1e88e1d0a1a1d9a3c3c091104e45b44178009001600347098f2307fe120c852873d1c4e152c3c3877b0396307470e4787a2da20bc004800b001a384c79183ff214a3754713402f8e921e1c0178b371e4500be83b8a5b0f0e4294713916d105e0cf4006800b001200bc4da8d750e9245d47fe8e1c8f0f0cf4006800b001200bc4da8d75214a389c52d916d105e069435f85b30baa41dc3c38a6d141e3c8a536c00d001600247094a5b867a00340058009005e26d46ba90a51c4e0bcc00a89970baa41dc3c38a5b1c263c8a52dc82f0b66069434a86bb141d26d62ed89b4948341dc25d800d001600246618f23097a0f42508c5bb20ed24b635489e5136624b441549b39f4616cc161800d00160024017833d142220bc2de89b30ef52846161800d00160024017833d14223d643bd4a11801a002c00482cd158a1f5a496c00d001600244f289ed05a624b43eb47e380a20804749447b89923e8a1e7c2f7002902c66d980b10b9e36a43f183cf092510466b990e0816323d420884d1016240842a98a431c4611ec1f78a768163241c26890ff149609bc6c28c9d01621f0c05289e7892a11545f840b189a239346c280b10f851f8e47a841109a21b7c17b89e70fc6125458e900a941b223c61d885d11b623d420880911a8e23a24f3c5cf05ee0f3a4a8c41111e90f3e43b82c310ba02644cb88f51172057c1e741c5838a07d2208c41111b5253e1368ea0906f301c4528263111d107e829841f044d1fde06580c722c200c235ac5a90d6a4532229ca9f22b2194c22947db895e054c5a3474589a20be463f80ab01ce03ec07f87451bed051e17c826d16d6349c0a391688fa715446fd8d1488e3248c20381b50b9a154423886af1b9216b413b8b2719aa44923e5c34d0c4e2aea3c6c48f052d178e1758c4a8843108431d85e28f17356409b855f08aa0f5460080568e4b0fbc24b8d590b1519c64128091108115e637385788c3f1454286857991220244441453b97e212541f8850888f72e8429a8bb519860fbc30f8d5e877b246c590427f89a238fc2498d7302d23a3c29384b081cf135c63f8cf1184e3994041c4550a11000600a82f705c2000458e85cf132e020c4768dc51921020e041801505f20bdc17082c3163a173c4cb827f0a1624ec45d885f11220ef40af84c10172126c658847b04de039c5da89510ab2156c3e590fb14220154535447b9122229c1318724883f120402a825e877b0ef413f850b0106005417b82c30b9e265c45d887911ba057c3c088cd015e132c889427f810600042e78997077a09fc45d815f0a82132c466427f84fe000458e80910e7a107c46788e11fda) (ReplayFast.packedGroup 6 0x377c74082948e8b1d145a44a3181f60be426b8b59028a34fc61380de92e302ac812496789ae1b7a499c4ef12a50d1663a834512ce305c386490f89ae1b72063c0c71e151f4e00984070fa5145e17684d51a562494204851702aa243c35291088a2f2d0c28b490f89aa24942048d2b02aa44244b8827704f22c1231ec2d11a5d0f0e1a583c28a2f3c3c2578b26874705548a9436191ee0ccc499427f8122233448789090a9e33c401c8361120216dc1d18db3152209fc3c743a3812223344848cf100720d8448085b7121e153c448887904fe37d21b0c09119e2217c4848361112109fe67880390122217c4668909112209fc1b0c5d51fe21b7c43c9175152109fe04888f7119a33c442f84cb112222ec0af8909066621e48ba8a9111ba4444568827e8667163c0488f8317ce18dc2ed80071b66134426b8f971f0e00e42db8e2d10be22ec17b881b066622445998a528667057c048890f0c7618f43a18e231972245440287c509b619c42c78f83017227dc1d18bdb09ee13e41938333114e1d4c7bd8fb7125e040428b83610281245e4778d5b11ed0a8e1e7863911de0f3c31c8637000e22cc1518e2711a9001e2ed82fd000e1d2412e81c500e2414a151c3cf0e863f840488f830c7238a42ed8065079e145435c860517b6227c24d85f11112245c175827518920a8c75881ad21da019c2148b4d14620aea716c091079e3e1c1ff8639184a1d0c7f08be719e230ec45a85f111161654599c19d05462ccc5d04e299fc21ab47c1497992f2236a713c4d11b65388e48086ad1229383e58c8aff0a160fd47734bdf8d4a2f7c7074e1d8ab6138c6c18e351c27194c2d7461f910a187c4404bf389aa032c5f94de18d4a09c46f04de38966378c07b4e1184c626fa707c55b0aba019a701c407192937ee28a85449bef37dc04887431f2137de3a18cbe8cc71cc450286631bcf0e340044cbf997e379c4864d9d9b3a243c37888ea9bd317545f040bd8a5a02f26f3c6f111d1197e32e865f001137966f2852f0a5a426c0044de58e7e1cc41c18381017a00226f0c26d04e63c3c6fe4add8ab2384432c8bb702aa14cc3eb8add08de2c526eec8490996226a3a1c7431d9d326e15d82b91936003c0e0405f80be121467f86550a7128967d08a249baf233c4f488de9b9313b42a041a1816e06826b5c4b1096a35ac0a98e8f0929371634e8483117e21ac4418dd711c5370e4408483110536d646e848311d536962888a9c9b4318e43c74d95915a0d7c44c4d8b90da27a44344097812e019a6bec72f02aa1cb26bac0090a66195c4b640cf82aa1cba018c0cf006135be76c88a10dea23926afc2f7052530fe12282370cfd30b66168c3f0b0d355639f8b1e879701b41e5422b88b208ac62c8a230c691f2e3e58e9714290efe34083bf0cf9354e439860510dd2e6e39d8b9b154e353e66a872e85471f24151898e9a8b09b47cc4d3185ea42125f7cb2b10b52e365c28b8d17de0022690c407163530fe61f822304bd345612f868099e709c4139806699db19540044ce9814e0b7c149478d8f1a1c4a66fcaa9224d33562398532999317547484cc38a222c62660c5110a89328e69d829099231454057803284fb09f40334c8b8026157468b4c4b8af6125a00cc0eb01da022400c47878c961934004475180de1e1a1f2c75107ca1d4a621c26f064530be2da8ff4889b17ec300844d086d1b5636a84b298431cb43978bf902aa002260ec3851c0530460548137092503ee26b82f9015603ea606c4d70fdd302603780710731301e6a388ea926f24dc7784c0186460c740a6839a97d70e341c58008976714bc00440a38146019a292ccf1067e09bc41d86a709d60c8c2fb852492df2ca44b780669757130c7ca413f84da0b8472a806d02a207043e4408d9c9609b47cf861d1caa023483e813f152f0fbc2c4461d8aa22a5c2c384571c91059e6a9816683df0e0c1c0861c830f061c0f790728aeb15d44884b77896a1f6c2584b758b0e16140cc8b6b87e2015a5b4d0c900112d868ad8b46843f173410f45e78ab2113472885e696a32404476851111c12c5e1bb831c962316a40ec85b0961b0ddc0044b059e1e16c456a880e95c7217c167889095ab05545f5421f8aa23a82034c21f0b5a115c22c8e7905de01a4562c1af157f06242e8825d03d92a3e7948bf480d32a3c033c06700d12a3e10f8f088fc702e451b45ad85de33ac7768d94843f0bbc352827104e617442d6821f13921f8c1f784571bba31f40558287151d1f8e2e882ef04ba1f8c22c849701560a1c89e47e39392174410f8b251bba0bbc63e8057015601ae01c881a80d301ac034800884af147454e421f843e0a1c13880ad015602942ac82ef0b5a2a3c3f182568bcf179c2d44a8f88ae095e02b803904ad1f8e2ac865b089a38841ef85a7007207c210fc5590ba2196c751821f0c8e388201ac0350c2e2afa01ac6470ba200d433e85590a07346c2fc40358ba2191c2ac8a8f0c2e17ec2fc8a9f0b5206bc1ec80350a0601546768a008a07174454786170ab2191c2fd85f9153e16a40d78ac922920024281819d156a2244489874711760b2406480570fc63024453450387b200d40298051020a394450085032216139413e8c5a951f1d2c5478abf8c2a240484c88f7122625044664a8f8ba2097454786470ab21a0468885a8951f))) (q (ReplayFast.packedGroup 6 0xb0c30288b516e30b4c82b8adf8076268605584d718fe2dc2001cadf1aa635741688caf19ca381456f8d5d1aa609b416b90570586180c3a489a1133a342425d842313ae02bc0228cab00060f2c19b860509a2240c46b8d3f118d011602a8349008a2bc2001cadf1aa6357416b905719ca38143a489a111860b0c68488f90c06108c4eb80af133a12ec1368cab07960cdc2688c9b0006234a211c37b06fa00243a4899d04da108a56fcce51c0a0b0c301887710ba0b4416b88b920ae09b43a489f91c5e3ca41be842395e22b7c58084231f360ebc23f848b091a3ea422d4adf84da2b7c0cd4af18e9209b41a4825b02ce2bc2717c85d10ee0b4445c82d720ae1d241618e57069238ba72bcce51c0a21dc42e82d720ae275c05782d111721d2474888cb13f212ec1618015120e09b465583cb066e134446d8d3f9936000e1ff80030946120c6f74ce599ca21dc165885c99cb354c1658d5c995734fc6a98d5d05960b5c6728cab20ad357642c860510a934fe43b885d05ae0b2c82b8e0519571f240308b0099331d04327867d08ca0ec258fc7410c9e2c7a61fc64f0b92350c3a08949187e26ca63acc750296003a63ad0510296046a55bc53f0a82110c55b4c37880e402a44bc4c3112d2f2e2e8825d1a361a025b6c51f06ce1c72238c2eb08e12d3e3a4877e8247048c3a18b1d114a22745a4c6ad00012776170826d0572263c0a88dba929f0b8400a487b84da41a4353855b00cd200e0a880d88bc73294033441199e61a9a091c411024609b42ea8a2b1d221cf4401441190f6178c4318123113e1754208873d17c22cdc44a84d7129e225a2ccc3f50b3110462f1886310f627743a48893058a24a4453889f034a1afc091889501f616fc69f8e57169e10424eec1230baa227c2f1886310f62cdc44b889501f6253e8ba88488bc7178c71388968bc7178c4a7830110920bf4449887b11361a6445380911a8e22624a7c5e3024617644a789c7112e1d0c39e87491955253e61b81228bc7048c2ec889f0bc6134444d88970342229c28a88030d4a02941f785850c2a2c6445048039136134444b88a70a2a227c0918b19148622823d0c94f1cd2392c24ec55500cd068639e8e5a8247226c091873d1cbe048c04888990e862294277889d0d5a068444988491692057c567849c8b3735cc24a449d94b2303a109cc75193234120d0c89f02461cfc44a81a11796225a0d0c091170e2262091c89b112a048c44b88a70a2a068443d87431c9e227c35b889d0f4220542db83ff097a286c25283f71d8106860918897113a1d0c727889f114e1adc3d0881504261d2461d877f1136218c31188491692225428a803707fe286c1f1808b893a12942b9808b0341084e0918897113e229c35b889d042612ec44d88950a2a16dc1ff84a50ae602bc0ce898e8427200c0918897114e227c44d8515042622642418e8d1129084e0e381230e8633c4170826d1456000c6548c131935048e3a184d1042622642cd899d0245200e60388628247229444d84ef114e1444449812310922d24595459b913a227c71388630b7221ec44f88a70d6e22740d2859b0a162774773459b8e86393c2688b41197a229a109c4d1113a1d0c72788a7113e2db443d8e2710c616e40d2859b0006148c2938e8315ea228440190bf04263ac22cdc4d10d6e1b643a4857307ea166c7734d378a161e025b6c4d116da301e2ed8ee496db22743a188a50d5a227c453854b10c616e460388a10c0a34dc5b68e3e9a6f18143568d36980f1344603855f086a42fc27f8eb1199e084c3c38d5d01aa1e02603cd8709a2301c06987810a46103234cc69914a935be18084d718691bce3798d6e9c9f229458280911909392667982969c83170c7d149e384ba1d041bf8a131c82278c0a28f1c9c830dfc17183c48a430d9c29046f381221bca716c55b0aba41f26ffc0691b9537760188d5b820a025a69fc6bb1bfd128624d84a09a5f13042a240338a2a00ca695cfad2241028632680a0980f02948354b958be2301a4afccf312bd10862a784208ceb1ba45ca423b847619d2674c277221931a60889162983b09b467449418d5625025c1c6b918d12ce65c1827c950309d460e427984da2a0208fc6591671029613b811e80cf0294033410b8216019a082c10500cd0446088806681a7034c033409d813a019a04fc09f00cd045e08b80668127024c033408f811e019a08fc27900cd021e04380668023004408f411b8022046a06dc01101b5003e007811a81af003c06b40d9801e036206fc00f01bd2bde45189d5122128be42e887715ee232a29ac26d150203344bf8391071e3cb479d8f1b0a6a070451780668317062c73f4c9f819239d21e1c2ef07852a16038806d0a662a125c0c8e911ea143446d4665a2ba2452017c66521a600ba32ec73f17021cb4398865d070600ba643c88f10ee236c42e9175119512867b39041210e128459a80b910992e86647884b10ca0b2c43e4b59910a214c3b388d0969b2e8464e80669693377444a4b439686287c033410d821a019a599ce4b01460a4a582d071193e2292568c27d14851c7e24791371d6109f613d827c826b04d460b84fd014a087438f49db93b63d1a529c6a5057a05e472a4a3180d22f72139c0a909fe124a07dc0ab05f2135c01d8c7f16b203ec0a28a310e8a037c643827307e2) (q (ReplayFast.packedGroup 6 0x25e21d0c6f703f2415c2e786030e7a19f44de8405024632ec53083a11ab9101639e866308ca30821d0c2c30dee07e482b85cf095e38144cb8bc3195d07e64de81f9195e1bdc2578e050d6227b20fcc9bd0d62342c4de86f70742193c65c81f90d5212bc702894113ca3e8c29f82c300060b3c71786e50f66169c55f43a1937a20ac30186f70d620e8465c87411cba000c4f243a18dee0e846f786b113ca07e4037882b0dee180c001825d0d02346c24084511b050e86358882b0dee180c4f2800304ba24da0fcc82b0c061bdc4de81f91bde13bc2028cb90b5e38bc1d08d0a8b5f28e434f86530c0620ac4de86b10dee101465c81f91bde12bc2048a710b5e15740df88a1183d28e63298603105626f435886f7080a32e40fc8def04aa24de34088a188ee2a6a358c4c91a1510163a08c99126d07e637b86031056194c2578091197207e435884051c5e342c731825d17961a0437b809119723dc46858e63137a13242578e050d620dac32980c90e3a142c4f282cf1aba1ad420487f7001212042598ac90366114470e44058dee32e44de8a671c0907e6048860310561bdc2578e0503f20dd434f845d1142101471748a18ca622845b0840914e213ac2d7855d08c22dc40df41f98122180c41586530dee12bc702826f066e24e418e810f114238bc0fc845d080b342c37b8cb907663dc44de80c9074213e420241f9801214cc12a81f922821a0422880569143194c70181170aba29c48b044058f3e0dc4202482b8dee174400185b314d91b5626186ca8d632284302889c895f180c37b8d0b147212bc3588cb90daa20ac4d3c5d11416097473a855b18351b5637b86b11972342c36a882b9aa6000c4a78e6c8f3f183c30588fa8dab12bc7178a390ba2282c73a855b0816253c65546b1895e38bc68586030dee1ac41bf8391071e32bc004879f20ae130c36a85d1134e279236ac4c30dee395a358c6030f3e1bdc2578e2f1a16415c2618bf51cad12be51c86030dee290420380a5095e1ac465c80911bde26f4277879f1ffe1b5478b8efd181d1b5614d8f3716891ac65208407014a12bc36a80d5058206d46a98d0b129e029406a82bb05861ac236ac4af1482101c0528d0b0dee354416082b910560b0c2e785d120ae36bc6a946b18dee39b2257ca4108121bdc257869f072232e47378a410d621bdc20484af0d3e0e4451c86d5036a107c4a7874a8dab290420484af0d3e035420380a51ced12be52086b1080e029451c86030dee06f41c78239197212bc737882b0cfe0af436a874a9cdf1bdc2e88e6f0b9e415a257ca41037a101c05284af1cef0af416189bd1a161bdc0dc8e76962b2c5406982b70ab616c2520c6f7148239de4a7905694831bdc51c8e750006354c68586a9148139d62e881b50b5d39be6858e638dee398a202c233080939b66d7905694731bdc3278cb9129e415c3298a391c5e03546858a031cc7354c0018dae94731bdc3278cb90c6e28e272bcd53000629a2655ccaf0dee415c65589a78ca21bdc00182d5134e282c6ae855b018a280a69fc653101e16ba655c9bd18e312fc4f2453f93ca0b0c29f477382e21dca60fc25d0c061bdc34085b3137a342c5e0c4c91f292eae1bf827913c52d86293852300112d7647c860512052d4675c8a6c8f3f173c39e879f0c9e24ec4e6867d072211948b64a3996ba26f249bc6530d3e095433f482b880e102406a916101a5031e25a84b10196031c5b047b38ba235743fb84070dee0b0c3d98e052232415c16488b119e6027c04b814d0226053c0888f17113a32e45a88a9c8fef101c20487f68dcb35742d986e50196194c70185af035e3a62372cd5d0dee38142d986031056415c16486e5116232e43a0864f1cb920ae26a84b48dcb1bdc70285b3059222c4372850b09711b9612e86bb1aba23ec37286030e3a1c6454e83590c6e227435a85af0d020cdc23281b316b61a7a3d9c0cd126e3bc420380a48a7f05c447c85c710de23ec305860d105a1ecc3f880c9137a1b8c37b83b3074213e438e87190eb61d4c1ac863f0f720db460f889d18f238121d0c6f71472000c26183b30d7226f437186030e3a1c6431b853f105611dc1d08bab128216cc4588b7184ba1a0251cc4c3147126f673188ec880b101447d86110eb91016306860522610ece24d851518e1000e161800316e232ac6a98d3f20ae0b34702826d17822a9c32983b304f226f485d82b91c5e00240dd80c5080a32542d98bab1a150ece5e080031956354c69f9057059a38145b8826d154e194c16186031e520ecc1d78dde98e3398c7b443af9dda0ebc80a43b396e232ac6a98d3f20ae0b34702800304da0b0c1d98dde978332ac6a98d3f20ae0b34702826d16e2000c16186031cae09e44bf802302da2f044bf8279004605b4672826d18e20ebc1484c718bba31c272bccab1a7e415c75c8e2f1cae3e52731c60511e1395e161800316e232ac69f90571aa60b34702826d019212fc4b88ddf0692018415c835906fe32e448b8c6a9c5f235c30288d29a7f2dc40018c7f01f5342e4638605118534263a48d08995721dc0018cab1c0a0b3407d905699c709b46714ce59e5209e25bcc0af11b623d48028b789957232c0018b7111fe31fc82b894111e931fe3a48d0a96e3000c1618c7f10ee2dc445c4c7f80060b0c6a98c7f16e222c263fcd530006) (ReplayFast.packedGroup 6 0x12d477381531d1e12541f88bf101ae3f0c049887910be224416587432066245436c874907ae15f4726871f0a750ff626883fd126e3b9c25a81531d1e279a49bc8791532217c44882cb09a2233401b88f7099624dc24a80990b4e28a445d493787ea23dc466885f0996365a1fec93709a23b9c25a815307f924de1fa887915321d0c711891500022b9a450c09f092521ee1f78ad0906b224446e8c6111ba376c44845ff8bf617fc236843690570c741c38385001117d64f488ce816702dc05985f48fa701c403685331b711f0e28685448f670bb44b347a78aa2372a3d2c06705251e7e352855d0ab6019c510478d89a22fc41278494853f0d6c131829e8ef70bcc3d2475d8ab61574033412d94ea048a07bc4d7025a027c07b4725988a23b2290c6b90a411c1e17c89a08df321ec73d44e184ea327427046e59f263fd2270cbd91b0e25bc08b8a8109d237ac0048fc509c11b5e2e587d28d77191c2fd40358aca1b0c66e85b5006a2422358c6b115621394274846b00111ac608a89748d5f18140cc89d9092a0a4c1f78cf28c0b0a5430282988d3f143428a86ae8cdb3b8459f842d0c3213ec274879b022d198e136877a8c6704dc6ac86630b1618cc5b546638c0a0a541618663116e22e42a888b3115216ec53646638aa222cc2a48605052a0b0c17b82e110ca21f40d286bf0cc63934449826322fa13446698f5a8cc7356402a845513b21b5c2c646338332015409b8d5921ca1422302c6a50e4a33ca1d6c3ad0a9b305c1a9854c875b0eb42f8c9cf015a0d5424b858307de39221d6c5f1075a127450c858a893b155c24e45f1875a125a2a6c507182e273c0cc854d052e1a94679859187de162a2a6cc170332141c4e7848f0a99147e319826f0a3e305c38381990f1a0a5c2a6c58b1d3a127228fc26f144e273c31880ad14d6312c35344b78e5a1cbc1c58404894713446d44187835e061a1fece8f1f861f0a1e8c24718ed0dbe0448219132a267461d85b30b9e134402f9079011226542e78be70b6637dc02286ad0ad61bf40c08b0280bf173c3a482e70796017a075c26d11ba242417387c913ae326c0e0816d015e31ec25181271b690226443888b01121d2407585cf138503ae44480eb0b6e21fa075c889110a21fc1fe809111062e1c2d388808113221c44586ad0432211c43e836f01120b0c1e88861110a057c000888901d621fa1fec3fd112103ae4428037099603ac05783fd1122024444184ef170e150469b888087fb383c1fe44af8caa11ee6f3873087a30bdc044c36f110e222c2a682190112176c00a88850dbe13441e8888087fb401c440408990fa211c6478861002a22246fb888b10fe00dc43e879d102211ec44084d10dba1cf44488fcb110a132c0af80eb01da0ff457a8aff03f2022457e447b9116153444283d190fe22244458b871106368413f436f910e0dbc43085c510fd0dbe443887f0b6e0f3c444433389de27da10cc2f9058e21fc443888b0a9a086444485b7121e1cf444886390f1e220489480fa858f135c176899d0dbe176c56f4045808a342a0fcc36718a101164de86f703f2011482b87731ffe11ea127c4551cd508c62ca82310b21051e16f8dde808b093c71784d11b661bdc1998def058e01146578df7028e12bc19a88fb0d5a1bfa163c4ef1379051e37b81471c0a0f446a981a5008a32bc1b78d5d058e1afc1998def049e38bc6fb879f095e23ec30884b7005e32e403a86450c861d7428f8a4e896f048c4d689f0895f07e46a986f7028e38141278e2f008a32bc1e8860519b232e401783a18ff6048a017c73d17aa02f4017436f8dee051c70283331bde093c7178045195e135452889bd0e7a382465c4147828e093c2688e2e828f1bdc1998def049e38bc0228caf13f236cc39e803b197226f40a3851109de2d546ae4333849e38bc0228caf0dee13444de83a11c4e12546a9800301320ccc6e08d5d02be0dba211c4d114550e861278e2f06661344301809514550cce1278e2f1c4e011437b8091197212dc70283d10d6e093c71781f909a22f9c6a98003034a37544d582a6849f0f441ff86f7074226f412787a71bdd093e37b89bd049e0e841e883ff0d7a37dc0fc8be714ca02446788cb91aba2c6441a88fb0b6e1e3c50d83331aa6022c01b83e2849f1454286824e874312f44de40459a161bdc25790570b4e38bc5a78d5d098a1bdc25790570b4e38bc1d083d10c062cd402284831aba37bc60684d7012a247a022c3d10dee12bc82b85a71c5e0ffc1d080e1008a2b6c70240458dee12bc82b82f307421d241e881f90c06396c4fc842304da0f2c15d84d1008a02bc7178c251b250e864de86f7095e415c1d08cb90a2a38bc2d3c4d116810e864de86f7012237bc25790570e9214341d08e2e895f0f4437b89bd1a1605c45e044058a5a2eca1e8c1f916b90ece0018ff4808b26742688c3b19fe0dfc4ca82e7012209b402287c91942326c0e080570e66004c15886550cda10f4245848d08b50e8684d80bd07a107e637b84af1c0a0e843278cb90d7618dc0fc90570b9e37dc38c871b096e1d2459b83b31c5d0e8637b81f920ae10144de8749195e0e8465c84af1c0a169c6ae82c702be12dc00085af8df20e9a2d3c6f703f2415c29fc5cf05f2259a202c3a10dee32e44de81f920ae173c2578e05132e000459b8caf0be2)))) (q (q (ReplayFast.packedGroup 6 0x3e240e885c1014e0d2c7ae882c855b1d041a68943137103be03d87170ce220a46b08023101a2eac13689e306fe2e6c41e84ef075501ee011880d04ba0b0c03d8809059e204407788310ba2073e01c8aaa81df008c40682c300f620241678811039e20f44148d610d86017402d8059008200f401f83ab09de209407787a1155a44c20e7c25d150e0d343a38a7d079a0df4721407b908220a403d8811039e20f40558a86839f20746b082ad00a607440e742ad84da008c2d6880c80f72104414807b0046203440e8d6105860a6c1df8eed055a20f40e785c103a220b40cb8d30855b09743a38a7d079a3cbc0b28163090224f450a82ac877f2104414807b0536008c406881d1ac20974161805303a2073c41e834d0e8e18b41e283cd16ca3cbc0b18451055a24f20e8c023101a16cc2e085bb105a20c451187a6839f1aa451f407b8046203440e805d00b60164020803d007e30c44a09130805f19445474023805e20e4011882100f612fc414407b804620845208546804700bc41c807b05ae202416688110d760b0c02c805b007e017401e8041077e2c242de81c712fe008c0b68a3513b220f203dc54700b2016c01f805d007a01041df8b09005e20e42de807b0fbe20f203dc82913e2016402d803f00ba00f402083bf161201ec03b802f107216f40e781a5102209b40e8818105220b7c63788088a8f21042a385a51079151e01788390d52016402d803f00ba00f402083bf161216f44de41cd84da0732017ca39005e20642a384bb1681151e01788191066016402d803f00ba00f402083bf161244c42dc802f103220742d390f08757151c414402f838e0e7c01782c305a22b7c404402f80b2016c01f805d007a01041df8b09038e0eac8678327065a0d6440a826f0a7e20441b18841005e1cf4398872f18b6335229fc26f16021f240b681c100e208f441543bf8c3a0efc29f8838877f0efc136881104de2054532807b00f21f2c3c588188f9718740e38a91107a0d343a387cb0e1d1e2e1ad83a88c3b1e2c41c861d135a2994367461d907218744044a918d5226b47fa8a65877e1aec53288388d770b3413688108c3b133441443bf877e187441c803f0082016402d805d007a44c42e186ab1379187601f804100b2016c02e803d077e44c430e818114ca1aec0e84a65858600521dfc3bf163a20e21dfc81d0b8e18740c081d10b9218742a882c3059a0b4c16b8811103220240cc8191154e3bcc3298aa90c5216a41df858505260f4c04f4a419a0e20a251cc743107928a62e78a198e922cda30ec61d10721e2e3a1878a8c3b00fc020805900b6017401e861d226228a441e86a91432390230eca29107a28645dd8b2f0c3928a651a8a19145128d616182d305220d3440c4a2994d2207250ccd61105127c6193834d075620624f5c0450df5276635489bd905235847d149b5897620a46b38840935b171c40e478b907a017402d8059008200f401f8001163a1ab489846d998c631d235dc5c510391ac630a86ba8adf14442a14361892e0f842b742fd84da398213fccf30b59071675886b0811b0bbc51a4083860202ac6ef8e6519e212546088082800f02346d9808d079e135c01c808d04fe0bf43a4825d136a001c12281c484ff1d0c47b8a91119a135c4848915170e23ac3c5808d05ee00e42ed827f04da1b644ff836109c2327435380671abe125c7dd8e6a86c32334480808d06c22a4213fc08d0bb6135c01c82f7103623dc54888cd10be22ec4848b8711d61e2c268889104fe2f4c4538eeb0cda32a44f549a18c2a26824d5d051097126862a990e492eb152c46949598aa625621d1d15b074525be4568d2311051aee2ac86ba926f32d41f948358ba23972011c26d12fe008c693406b8bb633c4035478b8122023475882f7012202342ed896700d51d160c9826d052a1c7e64e80668db30bac3d04663822e0c8a325c48f09121aba2ffcfef17ca13a2077c5d101dd15f62a680ab092d14ee24984950f160fca292c13702662aec21a80968837004c2b085fe8833029435343fd8c9a17ec0fd8f62875f20fc0388e1481d735246ad40d784fa1a9a046c879119a035c1eb808d0a4a2a6442f853b121220d413688f705e6328414d88dd07fe00dc25e841b083211dc1f087430e920ff44ca8915079603ac1b78f2906fa316432583af15e2198c02b848b084e116a29dc2f30029149642f88cd163a24246918834811b0f5c42f88f7119a035c46e88790a4a2c744848b87106a23ac170857d0baa288c0468b75033215ec24e8f8c8a4b1d0c48a8e230002035c43c8a9907ae217c45d82d111ee057c466803711ba12f448483ff170e20d447582e104da03b420c809907c23d4a1fec93f133a20d448443d781f600ec63f870682d302ac35740d780761d1443c88cd10be00dc47b84cb09a2035c0b484b5015e0f5c31e88ba87af13444ce416990f2233442f803711ee132c1fa816907c20f5c48485bf08310f5e06b816907a602941f083f510f2233442f803711ee132c2438a99083105a62688495013221e4466885f006e23dc26585a71176057c58940d789a20ff406b849514ee12742ea911c81af149406b83d702d22fc2292cb1d07f90f5e1fe83f107de035c43c885f11220b2c268848f0e8640cc48a86d90e922c742be840d1ae614ec02b83d708de149206bc3fd09a2) (q (ReplayFast.packedGroup 6 0x1f343ea826d12e233ac1158f43010101ee03d86ca805b0e040044027804e1f8401687ec820b2614004402d8fe201dc4a087fc804f1f8403b87fd00ba1fd4013802d0aa217242c283e10fda13240828653027211dc20b413980ba1fd42a885c90b0a0fbc36680290fba04e433e868104b60f0402b8cf31665041614f805d0fea15442e4858507de350c01487dd027206445ba8161020904e602e87f50d9a00a477687dc820b028c0828138853f01743fa85510b921614247848905f61f8414f87ec85f70b0c357429f80ee1ff4264802b13ca200212dc05d0fea1724077c55121dd01e63a386cd0b9226bc81c871504b6305a015c02913921f72014c0770ffa0324015802901de1f541648079038e1fb464f82a513260d6434887d914221f34055829f10020d0c72c8e0d0a3e159a14fc0770ffa032407787d505921fb40158029054a1a4450887cd0156098402e87f505f61f947a18e07090e093e12786a680f301dc3fe80ef0faa0b243e880790f9a0f3403b87fd01de1f5416480c9005600a434882a480f301dc3fe80ef0faa0b2414f88010fda02ac17a805d0fea01e417d87e509a6031c6138f430d5e30da17dc07718e21ff214fc29f100a02443f480770ffa00b47a087ed17721f9214fc0ef0faa01dc3fe802b0052151a077c7ed00ee1ff407780770ffa0a7c3e882d314d21f8214fc05d0fea0a7c2e682fb0f9a0ba43d042fb853e01dc3fe82d500ee133c3fe429f8fe201743fa8a0300ee1ff43f085c10d560a7c51987cc853f01dc3fe80cd0103285c3f2407980ba17443fa40778fc201dc3f28029005a1fb425e8081100a02443f4848300f2127a040c0770fca1fb425e8029005a00ca03bc74300ee1fc440086ad00ba00043fa40778fda01dc04082e70fba01743fa85170f9a11c43e887e1004e00a4265863c810302043ea41ef8e7a2cda040c077058601743fa802b00520bcc3ee87af053e1f6203bc05d1b221fd202ec08103de1afc3ea82e1010201743f28077138907be02e87e5010201dc0f785b3166d07be02e87e5010201dc6c0854b17f61fc2078c72f0e5a3ebc20240818ffa0324040868d0fc216ec6c040818ffa032403b805d0fca03c4402834b0f9a0efc0f787f90a9e020421584a70fa20bec3ea807700ba1f940158029054a098c0f687d8894f03242de8d8088572a245838404810301743f2842b0fa20b3404087d4885701743f2807703de1fe42a780c90b1e03a40b88d80877f0d2c3e687fd01e2201402e87e50fba0efc16182c905a61f543e880cd04da09e43f6852b144a10140d487e1100216ec2648f88877f1ff41df87ec86971ff4078880506960f3650887ec83df19240f7434b81c20b3c16a82d70faa1f744f187d083df2e140f7872e83db0cdc137877115ae1012078c7e10b7628fc3f0807b89921fb203bc07b0ffa01dc3a388010d520f32074c19705de09742eb8e4b03ea07b40748f5d2126291401c80f10ed903a617785d7032e09740fa8e4b069626242aa8f49013e00e203bc07b0ffa10ac3ee807b0ffa01dc3ea82c9019200ac01684bf0d1a165203bc4a710021ce403d88050ffa03a43e885bd00ee1fc4136802d15fe290c3fc40e98fda01743f280770fe2129c400861d0f9a39a404c807b0b121ff40138029099a03a230ece6905ba33a489a809e8b131f743fe82c305aa0b4c3e687d119d239a404f8555141d01de03d87fd019200ac01680768a8f0d8c64f44bf80f63fd43fe44a780f61ff435486f700ba1f9425f84a6899f09b40138029032e39a440587e101321f3426780e8897f1f743fe82d505921f343ea82791a5a1ca43a544a780f61ff42158ff4879b1fb41e6842b8b761f821e6c07b0ffa03bc7d143bf8d9203be26487e080f71cf440286b700f61fc4015802d0ae616dc3f0407d87aa2b4203dc07b0d6e01f203dc07b00fb1cf4402407b80ba1f94268807b0da6268a03dc05d0fca13440158029138e28ac16182f30faa36dc3ee405d80ba1fa424186bd005200b425380798a1a1fb203bc5b50ae5017604888050fda145435e8029005a129425e87e080b709b40da8bf505ba280c5ab8e2d0525016664286f511d1010610482010222041c2158056807f01b4037882b180100f63a188e6804701e440480231042016402d803f00ba00f4020807b161201dc4148b87103901de03b883919e2209203cc023104201e403e80ef1051008e011880d00ee20e417b80771072008c40682ad8bb6271a03dc07b0e2e008c40680771072174c4da89a881df03bc697407b908201dc41c8cbb00ee20e401182f7101901de4148023101a01e403e807701de0efc35486ab1a5e20f44168809032e02ac1e24077903a132403d8023101a01dc03c8821055a1aa4355883d105a065c2a68f431012298c1e2c54d092e0fc41f78dd91c910ab640e84c905590efe25f82ac8757127424b437d893a16221a6c10b00ad0ab603d86c881df143428a867080f720a46b0807b10320b2440880ef10820b5440482ad104209e44bf838f1e7634b2156c0ef0ce220a403c807d0f8503be414807900fa03bc6fd882083a31bac38e40ef80b2016c01f805d007a0104011880d00f62064164881105aa20244bf81b5161201ec40c82c910220b0c011880d15f220b42eb87a080f720a4011880d1ac201ec0778811059e202440e82ad107a) (ReplayFast.packedGroup 6 0x286c1f1808a8a7f1b0c01e88e90502238435683a30b2a1d243bf88510002169c19b88cf0b12220c1b9853e8bb31ab487e4595800e1b0c01e88e90502238435683a30002238c2ec88e507ce22b400386c3007a23a414088e10d5a000447185d911ca0e8c2ca80fb10a117661d1886b0502238431c901300ea220a2cac26f05022384361803d11d21ab40038001074632741f380d7194a220c03386990f1a233a1d1c3a31ade21421d1c3cf0b2a22fc1d184ed05022384471854b0b6e264c47486ad0bb21c8c0c08c41092d176647180e100720bdc45f85951c4e233c1ff86bd050223842db85db13fe019c2ec89dc8b2b03841d184ed079e165446785eb9c7e21045f84595879e220c4c988e91b1e162624d8cb10b1216522ecc19d0ae50e8e713841305ee176c3a4873d1b66259c46f88ad196212ec595885085030e8c1408749115900ce1fa803285030e8c140873d000d0a062ea828122360e7c38b89931d120a042ea88df0bea1ecc6114281963a0a022e5c55108310a0614088508b3302bc31e428191c60e7c4c987170baa237c0af85cb10d60b4447485d91106308c2ca88cf09a2271c2cc86a519e60a0454b45998b9621ac0d286b705a20a9c0578a43096a166447245d990d60b84515826d1c96395425d88bf015e444a2e5c5d913261c5c744839f0b960bac4e388cf11be32c44f483591b2a09d452188e518f22c6447145cb8bd600e43dd8ff087471b0c01e879110a2172c1d1896f11d22fec2ca88ce8f23175453045cb9992220a1d1c96f115a1d0c47483a3095e237c2e5885117a624f444144af82462f54257872c8b97175426b8be087471e442a885cb074627324dac7fb10d51e46471893d0baa26d4202852d0cae1e4484849b58baa2f8444188bf135a363c43549ad919e45d426b885093530e243978473212e3bd40a9814f1739267e3c9885093271b0c01e496f8baa1b6c17f8851073e25bc4c988e318ce21ac45f9175166e233a4c9c5cb13852616038806d0a6525d62258e670e5d251e36690c69287154468685868c4f0dac076c2cb17fd01e631380788187057c168863d018603b249ec73d199124be3568b8711c123ee428850d10a5206640c84a110df12f442648419ae235ca41ec8cb0d5a230a41cc8f50d5a23b2418c8870d5a223a13bcb871101058613b8160905b45144eb4829864a08f48714827814a034c72a413f80ce04fc6dd441f90ee1ab443742278e7a25b420f8465044d209647c86ad120d208626b82f902d1207601d8706903313042504765917e1434460473b8e761d944e78507152920560568a150e2520460558c170e121ff2406cb87119120164028496901301c432a8d14900b12745d6480383121c8a400c26d028d1ff617a8ee28ff3019c24947f580e201b48b947f18a6600247b687308fdb23cc28585111596239a30ec61d110d1fa635688870d221a2c35682f305f2215445887e911a62cdc39e8901058613441b189be8fd323b430e8d47000e0244470466d8d5a23b434583cf1876363c47c89011ed227a458c8b8706b2412c47d866d11c11f9605582f5032e18123f0d127207236fc24047dd895a025a3ecccf3090d1d5e1f887568fab215c4718d4711111f363e688c08fa322f42df88d48f9b16fc47747cb908e21fc43e8d3310c11f1613a8a4321691f0e5f080b08c570144315822313111eee0cb8e4505ee2c9424686048f7302ac16f84d30d5d1ede2eb87a185ba1e823d7cd3b1f351e9e1c788268f1702b47aa476994e2194c66680088ecb1cec4cf870f0a0a26ba3afc0ad14291d6e009819a8be315342f845ff822e17fa3acc5550aae027a1c3c275070e00223abc6290b191d563e287b70c721eea3a9c18901191d3644788ff0e2b263448345258aaa1a9a19fc06d022a0cfc009852504de438c0aa84eb07ba1a9a292c33f227210d42af8d831d620804816822d00e50e1e1c390e2867f0454292904d012209f46e783770e2a080419f803e8a4b1c5413e815502a633dc2928d828e2b09f40378ad902aa045419282ab18d11b8e76f89e48a4b045418f8dcf085a077429280568dc324c45688c688d7715542ab866282ff08240bf469f822e13a2346cb3f1c9a080408b8c428ce323cc46c8ebb0a1a0244473461d91621a64476459591be2e54456458f949e22aa2c4c8e311be22fc5a784bd07fe2b6c4284579851e0a2c0fa454792ea2352059c54b0dc1009e1e082fa8047009c01180b2899f009c0118ab68117008c045401b8046006a1f2c023004e0f920d5c023004e06aa25fc023004e429a253c02700461ee21b6c02700460db224fc023004e343a238c0270ea910ae013874c882f009c011892e879b009c01187688783008c0138764877f009c01187588723008c3ab40438046010a1c0c0230ebd0d2e011875285f7008c3ad429f915e1a7c455425b8b6e215a115cf6f1115077e7198d3510dd076648d8a6c82c30af440182b88273053c66a4105931e1f241c880d881f341fc451408199e609b42d88e03128e077c0ec829880f71804235844c80b30164727402b99e600aa03bc163019603e202ec741017a0412015c09f052500a63718578804f01dc3fe802b10021aa401487dd00ba1fd43f0802700d21f442e3807b00ee1ff43f0805d0fea009c01487dd00d21f442e3802b10021aa416182d7059a))) (q (ReplayFast.packedGroup 6 0x9cc7f589150e3a0d643e440bb84e6241c01e88ff119616dc0b98915093640bc7f583cd033a02ea1e6cc91131d09ce139894f111d09ce2e7829b132e173c07b81730f8613444a8412d9fbe019a07bcd6f02e603ec176803d19e209b40558971100e05b44bf87c911b60d6475b403d906600f40b989151eea20844a880f7120e1f1401e81731066236c7ba88b9122a1ae409640f7906620840b9803d12a2236c7ba88b9122a1ae42a88bd9025900f61398a2904e600f42ea855114e213443e18b77080e106201ec27307d223d40b9891509aa145c49f888f117203dc704803c81ef145c36b84d5127e17542a88a7100762fcc5bb91610fee03da139c3e910ee175447a88cb02e6245448385bf079a135452e87ef05da22e44478d251c12243447485530c2a258c1398bf307fa00221e6c5d5143217541e684118baa108a1fdc0af22290fa62ea912918760f3417589c6879b13443e143b59cd2395217fc23d1475089e0b681c083df0e2467741739b1e0f3439e822703de24ec4e68cbb02e60ed463941ef83de1cf448386db132a0bfc6434227879a23d446581ef11b612f4048802309062e04831864f1276261411343cd91ea232c0f788db097a024401184831702173c83141ef8e7a37941e683e90caa195c00484050e6219e41c6812303de176c80b43e99bca0f34483873d12da02f439784b7080a1e9c11c90530bb6292a1e6c73d0b9e193c4fe83a512da02f429784a91a7d0e9639e89cc874701b41c690e2854715545da42718aaa0f542c2412784e2317a076c00107f6025428582f30e92104c68488330efe106c31184af06de1afc0d28d25000e0244027812304c6302c31b873306b203b447d884e80030254285865d1962001c00086151342154c1d1895d082100067b482a30d5a000438b8cb1012a142c093899685471c5c65880950a161d241e6409580ca060c39e8cb080d704a463a4065874a16541f480910bb601941d28c29012a048c14f850b05ee01ac01c8eb11fe20a8c6528b29209a41240898fbc8547024400383fb05462c2a1f4c09502460e9430f8091053e001c20d85950b2d0e961d283e907f6253c75e43e9853e0244003809502460d7c4a78ff2874b0bac37b80910bb60a7c003809502460d7c2858065007244ac1d28d87156a30941f486a50aa6157c824881b19c2019c1ab818487d3361c0918091000e1a9c20c843521f2332a1d2c3fb0122001c1d283cf1ee50e960488ad3000d025604880070306142c19f83e907f616245ec80950cd61ecc1d285a115d244fc0bc846d09d6138c08b84ed0aaa27dc7b445a18a16060c1f480950b1219ac3d983a5067e194c5ec82e114a50e9619f881f1b7613ac2368c38812b16245ec818307d20cfc1d285a10da21b4c33980950b9e125452982c7208516862c482e10b121ecc1f483a517b21b7c2d0817902c1168628585a109ca13ac826844b09163e722d0c275103e045c2ad8e54874b2f6413a83fb067e0244003850b0bb60bac032913f00720e9440f8ae9057605e41878319022e1aec8a58cfb1ed10e96275904d08c20e922c4c091000e16247b985958b9e165400a45898122001c14f861f06c60fa456983fa87d30cfc2858e470f0e0154875868c8307142c1f483fb14b232c40c183cd0245060e0c18e910b12104c20d45898a160fa41fd8a591852187c14f800703060b142c485978ff63dca2c4ca9f033a02121f4c50b0b2e32c41f481230b12187c14f8413083624ec3fd84ae8b2f162430f8183053e024400383630db63fcc2cacb1d0fd200022c4c1831d2112be47783e311a9106e43683e310d10fee47888d707c7145428680070122008a1d1cb391485060e0c1800707461454658850b0b9e176c2ea88d5024e21a446983cd11ae404c7c5418387461bdc285809100461b9c28684ef0baa29644bc89ea8187060c06143a38b66142c1d185cf0baa0f8c1f4c7310e5a0e3432a87f087c723bc476854b11a21af42858cb1079a245c40943cd867e391c6c287870c3608048758b390bfa198c68d90668747142c1d18cb10b9e049a1d1c5cf11de0e8c477850b0a9e296447843a38b662344048850b0e5a18dc3c787648603165c18083e885030bc42d042319a0233f445341ff880630ca0f8c505182e13f40ff841a83db0ba406282bc83071dac1e641438286052c07e413983e2088c0f9404f85e61cfc4e0877103da04e46aa40238b12008c4cf858900461dec45f85c511c60e8c070804f119e017c6e28ddb1105013e2d380238b8a238c14088e10b121cf42ca88df074621ac3d688ad117e12bc44189f904da0b8425d85f510a2008c26888ce80471af41ff803702be0b442a5804f0c7a0fec1f182310306008a2fac3a3103912be25781230b8a238c1d189b4895f22fc2e288e30b121cf41d1886b060a2fe425784051352233c4419175135a294442845c5850223843a18b4911d1165614083a310d623842e288be8b1300f446f453f86d62ffa28dc12915010f5e17389df06e61b64255403d8d860f5c01e8e8887af0e8c28d83d710a1146e003828111c21b0c01e88e90d5a000447186b70a7e048c1d1886b0f5a16244568a750fd6068c4ea85190a3613dc27c80268b13001c14088e10d8600f447486ad0002238c35b83a310d616e43d687490b4e27d445f88cf196212ec01b83ff0117) (q (ReplayFast.packedGroup 6 0x239c0bd83cf0cb6065c470827711320d0c01188e70d5605ec02d465b84ee2264137880a84ef008c473860f115a09dc16482d305aa220c43588510cb609b4405465b8046239c46f81970cb9016e7d18af90b66016c47142778046239c46f8d7704ed17d602388e08be30b7c1368dd9183a328a13bc02311ce1b2413b88e90046239c367822b8046239c35588e10be216cc115886b032e372c24e83c48a7b0d7c064853d14e909de30788ad0af60d7c01188e711be032413b832d1c4a1c722bdc65b0be915b624e857b0ad91aee74c8a828cb7196c47086bb1bb21b141d5c54d07e20eaa1dac5570aa21d6406282df07691b1632d88e10d76376431883550046239c46f860f115a1b1442884cd05aa008c47386cf0b662dd2362c65b11c21aec2be8dd88d772e94475468d81563f6a331c55d154116462aa85908a2f192439c85170e5d00ce05780328cbb23844a088be8cb722fc46f80231282239a32cc33704de0a5c14982ef033518f62b0855f0bee11ac23489ab188501763a0805d1256101202ec7411c560172307c17b0046239c4e483ce8beb23a40dcc27711be008c47381b9117d17ae5458efd040e1012007c129001d0e8e0a783a28b87170c47445cf9c9a0fc42e2c58b051e125a024c04910d5170e354822b1fe90f3e1e788e88b4309d4415806b80d60c92220c04710d50d36123815508e60022020c20704020104004842708820d322ccc37516191386085808a898b183c1a543e18046239c1e7c27713c90d1613b802311ce0d14536431593a21fe213bc02311ce0c5443582d705a60b34441827710d6008c47388e10b8622b442886a9015625c47c0816d12fe0df648c8fa284ef008c473831510d60b5c42882c30d5209da1a2c86b0457008c11588e6862b008c46f88e7117e0d1444182cf10a21f9418a434591be008c47388bf0f6e0c564a088e0851b132453c42778046239c0b484bb1f4608ae2e388be83d324644f241af80d60c720bdc8df004635dc47341258e9e2142045c32122ae0832044c2b716ad00b62a88dff0fca3b7a014c02701121364442887f0122220c014888b0de212ec44685a5111e1aa4277808b0e820494444864f005a2b344f541258976169444780270d8a2232045c0270dc62232044c4bb09a6221443f8027111a2504443808910c2171c5348cc7123a1cec4474089804e2234442887f12821f944434029897600a4430808909a6221430f80911b86220443f8883004e22345dc81e912820fd432c8559110e41bc4ed40898976211c0448889011621fa049c6a70e6a17ec18a85fb0bf225940bd884307de024c25c408b804e22342dd81af024a022a0d7c027111a3b745b940b799e62d32044c88500522184013888d10fe136404485cd1282221a044c5590cb2024470185a90b56196c2548409035e3d34004844d129a394c02a8e510ffd00a601488870c92071c2a986150bf60bfc4a4888910fe024404488811b86187c74688848113009c446887f0b8e12ec044808b9f12223a044c6490e720d145c284e10e5d00a6013888d0b861aac25d80271f462232013c0b71112009c44880911106221401484d111022e1c43f4029804e22447fb80271122024444188850e86223c277822b0b42211c43e815f10fe132c0448acf14b1009e2cc887f110a08ac05b8889110e00a47d6802710c21684423879d0996022c44084d10b4e09dc28591111b5909de2d0884710fa057c05b8dc90bd5022e26580370b720ffc1f1808a845702dc444802710c216844238277112221fc2df828d11020ffc2628bfd07c24384115428d8baa02dc1468d73015e271c16182f30b42009c3e58884851b271c2688495051a0df213bc87f110a024444180b71112175439e8b3704ed02de3a18595111d009e1e788850e86173c440888910fe0ffc2d08039108e13047b3861f0b8a1e74447802909de13dc27c8023012222442ed82f71fba221c41880890a9616dc6528a1b0f1e3f5c32281810ad6129430880b7004d173e2e284ed0b4217aa2e2cc3b0e86223c2e28e2701d917162d088470b8a132c43f45c58b42211c595887c8b4335bc07d45998e86223a2cbc26d12d115f61f8857c8b13353c544452fa18a06a228bc38d0716002432a8617035211ac2fe830d0e1d138604886170c9235f407880090abe2a8c65644d593f6193c4e68e7508de1e9a25bc34f171511ee3ac8f4888db029c3ac898885db086426b82ed1345108e5c388a888370d9c56944199bb623e21fed14915f50f5e2ae855b013e288219dc5fb1a261a0a0eec2e706e60f5c15d82b9067631d40ee8a810381033e39e87d7019e35d21fdc7fb10950e0e39e827397f202f4202847a805b10242038e350e660e0c016423388122c5425c417f8e7a26a45c741738a22329a07bc74914ad02ee5b68233082d02c60d6817e807b232c01e80f709a205cc05d85a7016100f605d888f007a23fc13989070a96236c7f180bb01ee283205dc8f502e624541fd80f710ba02ec26588ca87f737dc7d88e8707d309d4270833f193a13fc75887871b0e316410081170bfa2a042198008879b27744af40bb8176236c1e6819d01ee21742688173133a301c43b88cb117209cc483803d11fe16e47f5857307ea0fec25a43cd8176236c268899d180e21dc45c80f710ba232c01b83cd0a1616643c043cd82e6) (ReplayFast.packedGroup 6 0x88400b86c3026e0124048806511f223544778de909ae1f52032c6c3026e012404880230096019446988ed170e230a032c743007a012c1cf86c3026e012439e81830122008c11080171bd212ec26b82c70e8600f4025839f0e7a060c0488064826f03dc1cf8136827b1f5446a41378442005c02580011bee03b4695404b8442000400b81370706001c2d38cd9026e389c11086231c4e00041c180070442061482e8017004e169c18b88b3058a240c31f86410f561d0c09b8755007a1ab426880451f962f9c6fb89bf033e092c69582670a161e0405782a70ad615a40e483a9009604f40dc43179c4e00041c180070442061482e85a7002e3f2c6fb80270c72069445a8fb5058a0a9c69c90c0830b169c0008383000e389c0c28317116a104443243178e8600f4110801707063f2c0039105004d06163a1803d0b4e088400b83831f96001c3d58c6a826f0a8c498831704fa1344000831920fa124c0c28051026e27ba0c2c31920fa061418dcd9900ad0c6626882211a990c5e26882211262023c828859a8443088401e80170b290c364228d4710d1096e2ac8207000a179c8b741b987ca105a09cc6a5037101962008df2800300046c2806504b604443c340658002019409c825b84de32720eec493092a0fac284413984fa17cc06b400184de000206ec4911912116422585f8800301946778c9d062e1fe43a1806519de327418680010bc6025a000c4d1007a00040328cef0272096c01186a70ab2005c25d8c9d062e077418680af01ba054c39a8319000e00f437380171ece009c5d8858e862f0194186831f064e33bc3538559148604e412d8023040213b409b8c1700ae00f43738317030a0cca18cc06512710c5e64e85e2861b04e40328cef0d4e15642fb8c9d04b6081c100810b011e044402b8009030a0c5c228830c862f019467786a70ab2327404781390402042c02b8185040e044400485f704b6125c227830d881e11d4298873d0e5d0b1e24184a084b7081c100833f1c8e3ac4004846b1bd61a7c18d8c9c82730194677813904b61a9485b827c84b7327408b832482730194677813904de327404783248273096c09c8459089617f209cc06504b6386c09c425b892e21ec337413980ae455403280570d4a154c62b85090cde125a032c25b002e019418c8317193a361408b808f0216053409c8c590bfa0b1c176c4371c2a112c24b42c78ea211ac4b6425b80ca0c5c6c28c9d011e0c3c1a3418589a2279a032c26f193a019419b85e3068d01961378c9d002e36145da8ba70bc6025c0a880650272096c100830d0309096e62185fd04233a8c72641398cbe3802032c5f7188639342258449092d0076726842d1d15005e00b83e905c2007413a80170d4e01944e389c522f238fc758813907b6167410888268273005c19f8cb71dce0e148074065802e09d4353801d00ca155c2a8855514a6268c83e8139091217fa09cc01704ea1a9c2ab8555022e125c27d8f9d1d61019600e86f9003a005c13a86a7067e294c03283591ce205e42b182c71b75019600b8743007a024461280ed1cfa001a00ec017003a1cac758401d85da0bac00b85db138e1b7c048800704ea0cfc89f87b3007204e477886a715d205e41b98743007a019425d845d0a92136c6f58117061e1554022909303020f3c00e90b30ad6096c2b585710b6e10544778ac7116500767c388c3118e454400e8570879f00f44bc866d107904e615b881f0272416a176cbaf05d6005c13a86a7067e0a6c50f82bb21c6045c1ed8cb705da207a1d2d0e318ea014409486c686671bfc0bfc83912f22094497883c802f05fc00b42e782ea01ac62341dd89ae228200bc01701ef1d0c01e4017802e0b9c07b8017129e09d414d8c3b03ba0dba10cc275193a36140694017874a001c4a7802305360f3c10c83e109a2301c2138511000e005c35b88f90666240a00bc023000e1bb427787191f060ccc00b88590a82132c7c343338666008a213c8ed11e223bc43684118b72383a1f0c095184a011437b800700461bb438c89171c5224ca1e7c3a517b209d464e894f0ac2178c1f3878d1abe14c42078e4d079e00c489f8787084e11fc23a43cf84ea275c1e2c30f012d0e964c88007129e17541d288f111de28ac268809516310e963db8411000e008c28885d50f66253c3768275184a0b847258e55027e207c14983411c9a288c1f8849708a21c6438e863706b21a04416823521c507763a481dc82ff0e241d2817e8463315402b41b98abe17b40858322824b048c451405b893a0f12024c0071225008e02d868b0046239c46f860f115a01240558124809306e447483cf182e14146ec854d11c2016c01188e707c208c41378e0d0526064c161804887c306e42d288e8879f06e4474805b079e289c2d28230879f06e4474805b0b4a185c6ce43c5892e0f141f88583218d0d16677826f12ae18542e785f900822dfa13bc615149908ae30a85530bf617e468d8f5082f715843cb405b8046239c46f860f115a016c42884cd05aa0f8436486cf045623a202dc277113209bc01188e70c1e22b402d83430a3e1a3422088e080b7183c2bd805b184623a46eb8277113209bc7a18c2708aa3934346834480b7008c473860f115a016c43582d30b860b7c13b889902f615f4873417b80b621ac30788ad004617d4473405b8046))))) (q (q (q (ReplayFast.packedGroup 6 0x21c459188d4807b214c4f4884e804f1d0c01e804b05e600543a48413106603dc01340178096265c2d98743007a169c07682f3002a20cc04a804f0046005c0038c2500be1a7424187a911aa234c05a88d080bf012c2d382f3002a008c5a084bb0e8600f40768b4f0e92104c419800100be215c47788d5104a1d9c013810502c205b47908b0080bf012c2d382f3002a005c612800700462d0425d89970b661d0c01e80ed012a2d3c3a484131066013c000812300be1ea446988d11aca21a42a38979153a056c01386a3020a1fac576826904d6058417d819d08560fe42b9405f802e001c011804b168212ec55c8094802f008c02582f3002a02545a787490826265c41985a700be009c0418483002e106442a408380962d3c2d389970e92104c02f802705e6005404140178e8600f40258b4f0b4e265c3a4841300be0bcc00a8b41097603b48208743007a1ab40258b4f0b4e265c3a4841300be009c1798015009e000409180b3002d02d650d8aed009e000409181ab0e39025604a88bd0b4e012a04ac8c10e8602544a780b5007a012c04a829b017203de75e836e8173012c6918094816b30ec025409587c6012c02780010246009c36080b50f26025205ac0270d82000409183e3009e059c42680b9172e008c04880959752001a041c01711a9013e00081230d861bd4377802301220122025c04b05f21c1c4b384d7015633c401d81e7030a020c14c8cf318220772025c04b1c4e013a025c04b1bee04fc00080b5000e3094188809501ed02d66c7804e80cb0244011404f827e02d4032819f012203ec09e813f00ca03ec013819f0122008c027801681f7012c3a1803d033e24f4022813f016a024401184ef1bee01940bf82e1020a03ec0b687031601067e3a1803d027e0194076804b1bee00040038c250621013e01380b50002048c2bb830d1a8e0fea025c743027e012c6c7804f127a0f9a025c1b9033e104c02541b9833e04fc4e282f700c9067e0cf813f0e7a06e40e482ad00c907260008123007a1ba439e8007027e3094076819f009606e461a84bb027e00040918a75197a1c7445988ab11520d641ff8ac113ad012e09f819f1d7a001c00089291742012a0dcc007000204fc16182f705c20194494804a83430a1c38f419f80020be40cf870712ce135c0558821121e1cdc01d81e705323eec29d419f8002048c00386ef027e02d440e8cf10046144460a8cbc830b072c4088faa83071a941eb4167898221ba09fc13f0029039e3ae86a6816b02d445780e710da0004091816711de0b843fd802682cf02d409fc743007a0b842ca40b5915e000409180b5000e04fc46886b90e8600f40768a74827f039c2518064816b02d439e89c4816b32ec46888ef016a1d0c01e80ed027e1cf436e413f8976423a082c26d100e04fc72a40fb931e04141e640b5816a0244011873d0906271446840b5802a23bc073886d016a001c46087cd00ca23448ba83ff004e2bfc75e88f081cf389c07d80e711a20004175830081f71d0c01e80ed0002048c45785db11a2039c47786bd0db61cf4003835f1cf9039e3a188d101ce024401184830ba602d4070803d01da06845f084bb16b1039e46880010246001c35c8743007a03b485740cf9fda2b7205ac853103a35bc429406580ca17542688de9138e0b8405a40658e8600f401d800102461b0c26880e700ca22cc477887110ae0b4406780490e7a2f0c4fc8026819f00046d3812280cb1d0c01d80e70c46000403289c50e7a001c0678e0f1d7a42a2067c065138a1cf405ac0070e8600ec07384d10002048c01e86e9004e2e844948e1080cb134400081230e8600f4374849b05860b840138263002e20bc003404b8002048c0138263054234646a59088802f005c02584d10002048c04880230e8637a45f0803d0b4e176c432886d083e13bc4ea404b802e363c43440178536005c025804f8002296439e8649019e2e14115872f09a2101411f82390cde33e453b8c588097005c0e3800105361cfc3c98695109e0b2c324872f06b2262a00bc0f7002e234400081230ff6169c45740178002048c00b804f17a6012c2df8064809f071c14d804f0b4e03ec425404f80020e82025c4d1034a1afc000812305962f4c0258065006e013c7fb88b480cb13447fb88a8809f013c0d280650c760f043bb824c80cb069435f8c0a809f0004091826306d22ffa00bc091004606940e3800102461bd435f829b11ae22f43e880fb109e0b2c5e98037115620cc02284210096164c00b404b84c602d4152401787821ddc0d2824c8003005c3a1803d00960884000804f18f620cc4cb818117ce01142d98b0f20f1005e0258743007a03b40328221000237dc00b88b302ce024488f800682cf019445782211166012c4558423004504de0b789d281e703cc0b3406580ca0e7c02582210002005c3618743007a03b40c188d1026e3e2c0248091080222f407d884f099637ca0c1c183026f1b0c09b8d8f0091060e00080650aca060c00b8df7004e067c0c2804b0e8600f40768221002e02440118483118203ec40c419f809601940c18221002e3d9c2db83ff033e02440118b87078d067e0c18065000215946fb8017004e06160038a551301060e1108743007a012c00b8f67004e12bc47781830f8e001a0c1c04b0442235400b80910e7a397c3ea40658096) (q (ReplayFast.packedGroup 6 0x25ac32480b30e6a41d430a8553009e20fc6a0809281671854324855301e21ce401285f9080a08ec0008c811a361a042d985d71721009600085530c92185404888f3004a216c059805d01e222dc39c815f122233d46408acf0c9202cc30a855301e217e405a80b90d02172404940b98aa601740278235043609dc12f40b58122111c2308677016902ce2a986490c2a02cc2fc40b584e210da012c5530c9218542fc80250167000446488f30122008c46c8671090601ac746890480d72b342e483fc804b00042a986490c2a013c0fb8091004a0174078888d116e1ce4006891119ea01ac2028207114603e41ad832d060d01ae2a986490c2a17e439a806b20ea04941c6817b0012027621884691d3212e2035c0010c921cd44bd805d01220c1471c806b1ffe2e4c30a87f280d70004324805d12f6244445b832d00b3003437f404f8c2a2562012cd2d171a1ca413c401d99ea1bfa007c01d071209d4048800f00da009416081b7047a06f418e832515de04a408d4025801e01c400e838904ea02442d0823d0406266c0128b7b009e00041618fff05ba1a1a027c001003a02447ff80231222415c62288f2804b003c04880710712168412080b4801f09d40488389001e0094155809c804b438c05981ae801f016413a838905820244012804f02ea003c192814f1dfa19a45c7404f804a09d41c482bb18a60c741458210804b09d41c482c10d4e05e40e0859f0ab6168c6348efd1d6a119458f91430d010076027827507120b0400e8c47151608f4629820d00aa014410d827507120b0403587b5032a155437080090caa3bf42328680803b09d41c4804f058200740ba823d0626438a00ec27507120c94094804f058202445118059004a0074035840500262c9c007806f0f790076000827300ba00740278129144609d41c482bb05820244038806d036e091411b81bd02363bf4047843d0a160a2405c85b30cee403420684b509760b7c726845b09da18cc7c48bef11e502e63408fd90b19009613a8389058200940358245016b261477e402584ea0e2419282c10122155c0b6800f029e00942c3406b8382193c56685c91dfa11bc4b08eb480b309d41c482dd0575013e1c482750122013c035831c809f013c1c48275012202cc12080588167438c106805118e9013e1c4827501220274101804e813b3d84007404f809e3bf404e80d519d90276000801d009e3bf432780731efe09d4048838905ce266c16180af13ca0004048802311b219c45d8407380023e9a027c27501220e24173899b02a6101416f80d8803b00041c482750122008c48880c9003a013c77e8073001e080c0ba840516f20b02039c38904ea02741608829013a013c77e890d00e6000448882750a5621dc1c482c1037a241c2de819d0192261405983f5196502ce000827507120aec161897d122101ce13a8389013a013c77e801d001211bc23280b3063a04a45668a2300e502ce0278efd003a0024232827507120274629848700e502761c4827501220e9402780599dfa2eb42aa80d31309013e00e838904ea013c02c809d1bda438a04ec09118ea01440948c19151501661c4827513e60b02027c01d071209d4048804f001f0c740078324809f00741208cec803b0e24048806f00da00740a9814b0b423bf433c8387026e05f4334866b0b0d00761c482750582007477e8961029e39ca00ec00104ea0e24160819d122203244868637003a31a40d68b2710ee241c2de8c0a803b193c037827500260e8c33c838905760b0403681c10cd21d0401282e903aa00f42c683d31e0900360068cbf01223e42006c00d1d121924000800d00461b9c48880590bd2007402788fe80fb17ec02085f880e70aec16081c10f6a076c340401d801a01cc2a985f900b201f400e4083813a025a00ec001001a008c3738083117224447448059003a3bf444780730aa61a2c2c285b31aad0076006805904de0034744805900e6154c2fd8207080a17e42358533071a0074020831f1c9a112c2e74083801a016474480730aa617ec00e85f900822702039c6150002003401186e711fe244402c85e9009f2504465401d801a008c37380591d1207bc4478cef130e004c1048561089a01ec0bd861500020034744805906f2008c373891111721a2c47f801d0ce6179c38a401d8002003401186e712223a2405e8bb71232013a006c091160a003408a801d04fa045c104856100e618044ab817b0bde10cc2cc8fe9073501ce0488b050166003200ec091160a003408a801d0f0e43aa00ec4350abe0244582800d022a043c02b801d09c61e1c10a401d81222c14006810f09be020a006c00d01222c1413e801d064608040e2401d81220074582400d81222c1421a89b709d23ac487584730abe0804816822d064201cc123800c816704543c340958e9e2172041cc590f35017e48c8f94809f2be4483404b840e0e142f2403d8002244400b885d11720b545be88da804f193c73a40178f6e3e4a00acc2708aa1a344058f411c9a3a6a003c3430a3d0006025804f0002048c3a485a70826005c0488007004e0dac01e80151b1500f600b8091000e0004091802706d6012c5a785a7009e00f200ac02700be069400b8091009600042d3800702460dac1798015184a199a02fc027002e0244003804b05e600545a787490826169c000812310ae) (ReplayFast.packedGroup 6 0x3d0c6138455126d033e06788ef12822312067c5b51aae02f6442894110fd02860008fff11fe227464689d48097017c3248efd00961012047c0010122024c4888cf5004a013c7ff808f21a90256652809105ba09b464e80d30bc6025c15d8293029a0342047c001119200040498911009e024400680251ffe017c4798cf50c9201ec37f832704de32742f1868d052e0794149885b03c61a0423b81e080bf01ec324809100be01c40368205012a081c2fd85fd0d4a157c6fc808f05d902560008095003a013c0498025017a09e4050885311e623d416a8b508143000404a80250126013c00e80bd014209e47ff8af700023ffc75c874f069e29b442e40a1804a024c027801d017a0004276805f00f60074012826d193a178c24b85dd014102f60008fff073e02d448e8686816b000483288a2812b000402f807100f6192400e802501220e2c7d78239195a157c21b84470bba1a0202fc001003a024c027839f004a3ffc32484050e6a017c04a8beb0f4e406405a85b303b2000484040b58c92017c04a807b009e0e7c04880b51ca201542238d14816b192400e807b157a17e204ac001003a01ec027839f004a192423484630bba17f4340821b1011017e0008649080a1cd403d804f073e009404a805f02f63bf45f584b9016a1a942af907d1d3241ea05ac07b009e0e7c32485f922aa02d202fc649080a1cd4027839f00be2b541c9405f8c921cd400e8093009e009402f84b8816b1184404405f80020d647ff80cd00be0d3c34340958002007401285dc80bf000443a885b05a2035a00ec07b0c92024404a817b000a00744a68405136202d477e8e1f0f450076000807b0c9202540bd855900fa001408f8093004a3ffc0068091017a36ac2e887a3037e2824193805f003a244202fc64900f6047c2ac80bd0b66024c012805e817b0ff42d44095800201ec08f86490ab217ec049804f004a3ffc0488095140208f40ba80551ca22f442d985d1037e01347d38f950173000404880b8809b10140268734812b000403d811f0126013c0128fff01221e8c54f8da307b211a42d9840b012a02e648888a319ea275204ac0011f2a309c640407b809e0e7c048861b00f6025406786730bce2a7c500809a812b024401180250126013c301807b012a00047ff80b9123202f205cc0011ffe02e204ac00100f631643018093009e00947ff80910046025406c80b31221036606c84bb01ba033425a8d2d015214b47928a2d0262126206ec0011ffe024401180b300023ffc3a640d980023ffc0488023017b02cc1594095800201ec3018093009e00947ff80910046036405e8095122103660008fff016623d206bc00111e624444518d7b10b502f6000807b0c06024c02780251ffe024401180b397b6311444d407b98b2013c0128649012202f406b894d04e602cc33980d9016a037c06e8beb001201ec67782070d4a157c085832481bb000425d852d096212cc64088430806261c74c407b897619244a6809301222fac0048735040e01ec30083d501b902d62ac80b481b3000406b82730ce6192462c80b3129a02f4049804f004a3ffc04888ff111e03644c680b5120d036662c861901b1035e30c8c5901ae03662b08e4d0271035e05e89190126013c01280d701b20acc06fc9ed110e2be444440d98c9209d40f78b4c81af02f430c8093009e192404880230fa6035c2d483f501b22fac75a8735029e142c06f8e4d1411037e48c80c9189a1c1206cc64901221f4c06b85e7130e437413e8b4c81af19242e886730f821cb4610872f02aa11ac4c38b68817b00043018093004a3ffc04880b9804623cc6228910816b096c538800881673bf42f5851b0809013e05980010126013c5cf88b6816700040128093009e23f445b80b3120a152c048802300ba23642418649090a3d947ff800d0539024e30b87390a2e1924524870f1a0a25d46ec404f816a013a00ac0151e85013e0278b9f115d013e00080251ffe003406486490122008c049848500ba02cc05a88ef110a2344476804f113502d604980010166017448c80251ffe024401182b3016a340c2868af311a902d6059805d123219243a080250122008c2778f950b663ae412e8d1e816701743a0864907622acc77b8532813b22c42e088a881270094035c8b1115e2504454404f84c62cf2020c0011dbe22345fb88b6804b009402782070c9218542a985f900820e34004843101ad0106012804f0c9218540bd85530bf201045bf8e4d08960d12012c5530c9218542fc8091009e02d441f858b1c2a02cc2eb85b300d602740128093123206a45c840b58aa6192430a85f90122013c0598d1b00d6024c2d9802512322a148048f44816718542a98587075e3632035c5530c9218542fc804f1a3604642a986490c2a17e468d809d0126013c2eb803b00d629cc3a0848520122a346d883b70d0620fc10583b90b16037c07e848d01e901ae2eb85b30c92154c30a85f9012601ac68d8025009e3d4439c837d0d5242744b88a85107d027604985530c9218542fc804f012211ac4c28e15034d024e2a986490c2a17e404880f10e72024c04e80711c2a134c06e409d8c92185402785530bf2027404884050e6a02cc70a8b928167192439a8615009e154c2fc809d00ba11a45af8e38813b25340bd82070012101404e40938c92154c02780b30e6a))) (q (ReplayFast.packedGroup 6 0x50606b801b04c2012c243814085cf0b1c068808f01be0b9c02e82e99a8e0242173c01b00960b1c06880fb01be023c35080490a221d9c159809084d316cc2e482688567098406f805d090e012400082b2858f006c0258603058e0b8616d87b70c9613741628bad05b6127404986ae858f098415f42c5979a44d441342bf85b633ac3d783f110090ace34b869b17310aae292811684d33494027425580da04dc01f41f98dd607e4253871a84772fd450185d1036a302406a83d122c2081c069423384c6095400441758e8e1c3c3868269135d006e2b281791392006a0a3c14f0239006e2b2817901ae08cc024860301b2006c0a3812506be05d40d7cad3009d05d602480d9024a0d7c13b871301ae1bac2b280df020204cc0ac8131092205d41458be302ba04b625c8407025905d6024850b08d605d43298533001212a40f6875d083905d602480d9024a0d7c06f826302bb27a4048415985323ecc011413197ca2f1c858828a8203012406c812506be09dc389832701ae125c6d18023020204c40cf812506be07420a3c277144d030606b9007009d006e06c82330092037c28880c100360d94349410384ea0d0c0a3401b8182006c09280df0466012428880d70dd6040c22e8719027204f40a58bd902ea156c2ae81af18d20022081c0c101be08cc024851101ae040c0a0cb19009d040e00d812501be08cc024851101b2035c304860701ba0504081815d02b20d641b38167077e1e0c26780df09760aac11d80fa8557024425e847d0a8508ee13a823a82b3037c70b80488207144406c80dd0205050628880d901ba13c4081c34b082e0d9c34940c18aca05e400d81250466012406b86090c0e18fc000864102060aac06f851101b2037430187b11c1202440688bd90ab61574043809505660e441a58775082e05640a080c10996133c2768a268567034c09084f1099e12ec07d81c5013e00ec6f142ab8092190431f80df0a22036406e835906ce059c253827505f613c426784bb00e603ec11dc925019a24845ec410381ae08cc02480010aca05e400d81250dd60404081835913c1040e06f80490a221c740808139029609d45ec855b0aba034c3ae80968037037c11980490a22036406b86eb0c0e03741af800b0d261a5c31f86410bc20c1c185801b0206105a119c5650b4a05e20e5c0450396169447f41cb92322dbc2da877c809b1984566846f08c63c5c119403d8c0600f4026837f0f4e0e3c15587390476291c12f404d92ee00f600e803d139a1e9c3308a07140a11bc5668179008a04fc01388db1196072c50b403d803a0acc393803d009a2f340bc8045027e282c46d88cb0396000c36a423383c217248778808809b0e3c3d38409009a16c201ec7270e521e9c1bf8551056a08cc022885d117205e446d803d0396131a15ac55d0ab609b416f80c51de2060a159c01d17ea2eb42a88179008a04fc0e583b2855f03243b742ad9236034416280ec830715440c1424392fe090c13c417b85ba1d12016c5cd0059015602a842e80fb05ec03e42ab8e721352044c2af0111082e2aa820a854f136c28442a589b614da008c4db0021046e26d811a8543136c21d411d89b6047214ec4db0a61008e27480228533138c011428b89ca008a089c1130045045e08b8022821b0434011428989f6008a13dc4ff004504260848022821f043c0114115822a008a13bc4fd004509ae214802284d3140401142638a4e008a12dc433004509562918022849b1094011424b886a008a123c42d0045016637b805881031a9404040bb8dda02ea122c013128509060388452835717640d5423d8de60c4211dc7390a5d00b63d0802c846f0dfc2c4422d945e0282110c15515c907b60aa8c2a832b175c0ca4089856a0222052c0a503d9086e35489a4842b02946ee403f962e00fa108c0551f3908361bd8aa4841733cc1da40b184f602c20ffc55f03fd08262a88a30840f156c344420584ea20aa101c2db19c507de2a8879e83df0bbc63e41e78b660e5a0e2c2e9038907966b180a083c7193c4a44035806a01220f0c55117b9077680280a083b3420c09241d59db6035a0e5ce310141071606681c48393139c01141c5836a3bc415f86a5014a101c344834d097106f62758022835f1a942ae81bd0ab606ba0dcc5550aae034a0dbc6810cfa095406741af81a60b02041ce99010506a616d82b8800300046b641a7800219c20cfc0010fd90616000907a81f3000407c417f800236220bec0010ae905e6000905682eb000486c416d800225520b3c00120b1056e000882282ab00047e0414b80023fe209fc0011ffd04f60008fce827300047e4413180020c22091c0011af1047e0008b4a823300047b241058002205a07ec0011ad103ee0008c8081ef000462e40f180020c0a076c00110e9037e00088f281bb00043df40d9800222da06bc00112150346000888c819f00043a540a18002244204ac0011191024e00084d88123000446c408f8002216a027c0011209012e00088fc804b156455e401d8122008c0128093003a012c02780730bbe01ee00088d900022034479405f80ce0252027c001120a241c48c8001120a23143b98f8880970004049804f073e00947ff808f00be012c03d804119021b2204acdd10ff1017e00080250126013c00e805f011e02547ff8091019e028203dc07b004a) (q (ReplayFast.packedGroup 6 0x1e4041808f0186057c05c8125001e09cc49882a304de2ed404c80670ada02a424b84951c9a114422585410a161cd45f5830f0fba11d2041cc2707de020a061c49b01be13bc06c808f0172041c0a0829b0f6e03b404a8b2b006e144c287810b06ba030a085c15f0b5d041e06c808f016b2f4c068408399e6134c6138e6508aa0a9c808812b0322020a03cc0650096036406b86f100f2041c269810b016a175c0cc81b91d32428435d410b89a624c4151827d1d320b92083c0d101be169405080d9011e2f4c09282a301a2019406c808f17a6049449884ef04fa019c56180a985260a5c0cb80f08133195c32a87270dc2002203cc06501be169405084ef04ce0362018c031058101c600d804b000e012401ec603007a01360f085510b92350c0f1864f03223cfc0df804d22b20f22021cdfd168e0354101401995a6035a003c0430036012c06b8603000e01e4050860d0c1600640928071009e000405480990b66175c0768d25175a0342054c6eb015224d406840a98d4a082c17082be8133066402780df0b0a0fc404c80ed19e62dd467582c30a7e0b6c0684099809e1bac06e819502420d2c569870b06d901c609280df0aa21b342e4819900e209740ca81b9014602640488c1b14ce248c06840998b9206e42a88a71159234a40048681042a18dc045c92701a101c66a181910b9206642e585c90aa2066458d8dfc803301e4003801b00961c5c02186030032154436685c91a860ce40cc807114e21664694808b020e02640548768820f350c2e4818f02de458402b8107064102666fe8099015301b408881370641026632981b71361022e2e48551013206540dc84e080e317240cc827d0d9a0ce42a88717027202a40688071013209740ca81b91836042c051808b012e0d641bb80af1c26067415440718d9a17240cc80a90672350c038837706ea194c4d98e131dfe306c1dd867c80e317240cc827d0aa216146a180711fca313c6f8407180e219444d985aa81530ce46a185c90aa20dcc3fa8245026e0c84088810b0ca645cc02b8acd08c618aa00cc0070036012c06f80d7009e000400c80a9009e070c07681750129070e0278717027a180c2eb819904fa06e408b86eb0e322b4c285835905160c7c14483388373155c60141758b7e153c57a8df502e9006600c804e833315544964175833a03441b98bd904ea06e416040798036012c0038079000e180c0ba80df1986035a054d007012101e603c804e813315442e68c648033330c06f40078032028400d804b01ae180c003854d024a02644a3804e8133422c06c401981b2006c025871701be035c06e86030dee033c04c84ed09f202a4070815f01f606640a0804f15a6059c3db80ed00320252054c0d901ae012c06f80a903f2013a054c08f0e2e1bdc06785510d9a17246a1858520720fbc11187e100ae074c0548d9b1a2d026600d804b0086180c04c81c3011d07e65698b1906c603f20e1c0950e2e1bdc06780d901ae1f940cc80ed009e00042df854f0f1e02443dc80d102ce0ab45ff409981ae006c02586030172050404c40198c1a182c1c08763006e00620a0c0e101b2010416887b701d9026638b86f7019e066402780d901be057c569816702821edc04c80ed152602520ccc1e10331050606c80df02be150438b816701b20d7c092827501be069c2888b67175a15540dc82ab012d02e607080fa8087006c06b81410172023c0e18049008603ec06c80df02be1a4402580dd03f20d7c1b28125000e0ba4050860d02be12fc2a041f981b2037c0af86970d221a6c02580dd042e049400382e90142183437f833503f20bea10bc04b060a03e45698bcd009d010e05c808f0282036413280ed0386012400d80df01ba1114175812506be0b440af82171af60e9c195804285d7006c02580b901f61114047814104ca070c06f80d701ba180c00380a1019e183427c82fb05d6013c0cccd430d9a17240cc42eb809203640af8ad308360d941e085190a8a11e404a42e98c0610fc22184450c16028476187130ade09da132c01b0096175c301826505cf065c17342658f6e03e20e1c2650036012c0e1819701f2180c2eb82e7949a15b42c641c38036099406880f9028202e4020808f04c2012c07680f10386078c02781a50d4e127404a8605006e16fc60242658282036400d804b05ce0284003826485cf019434880df0dee13bc133c00f13aa0492132c0f90a9a016c5d640b982820364348801b0096099413382b3001e02e2133c2650036012c130826709a60334172cf5b0d4d099e132801b0096099c159c57d0be1099e132801b0096050434880d70c06028406787e5100225c41058327167630b4276858102b509960a080d90d2e098400d804b01ae034407c826504ce001c050860d0c160aca0ccc1990fc10b1e52a80908567025405080df01ba09c404881a700e6430c1c083f708e109c605586a70ada381a0e1c1c3176907f653a81248087010c3c286128283050435082610036012c30181fd01f20b94675816904161ee425d8b750122069c04a85c9166a013a0fecd3d0283180c00d804b058e03e4068814103fa023c06f82b305d107f6144827b00ae066464b81fd14d609a62c880668283006c02582c701f2034461880ed01ae180c17380650092050403280490a160a2c14c8269021e09c45ba8557022d) (ReplayFast.packedGroup 6 0x1bbc06f815d01be01247a18d9f011d016e02d80f501b2200404785a50c2e037c07d80490e26057c2768e3704ed03d602d80f509da09dc60b83531002037c06c808f02be1694024851101be040e07d85408203376431883f10756171207ac05b01ea02ac08188010566366c6ec8091024a03642d2862d00923afc08040f5811e037c06c80210b4a012407a83ad00b609b4389862f142a02b414b829305ba066c0098f0281eb0c9c1a18d9f0249038e1238158817b32742f1829680b7016c06880d90b4a185c06f804901c602f405580df144e366c11140e38b4a012402d80df0c2e034406c8021011e02f407140e58c2e07c41098709182e09bc117811f026a0612071ca270e263b34092405b846e034406c80df00b602f6704827680b7037c06b86eb01a2036402d82c6814b02ac24b8e1907a6325202dc05b01b20eb47a180df01a20d8c0aa80d703a23824569819f0516013c41d8da3025a125a02dc0d701a203641b181550a160742010c5a500410156429885f0a222872029c84d05aa22a2010c0a500aa03940718039017a0b0c01084b70a0a014c136811b0d4e016c0ff862d1da203d4401849707d6034c5a1809720460472082c7871d6503d6136828f03d607f403383dd08b619dc33d857881cb008405284b700aa014c05e8a151331038e16180bd0042029413680550a0a02fc07283590576014c0578be301c6056412685390515039607282d5053e224c45d894514390396429884910be213c28a821481c703dc07182d51092213c75f885e81c7032414f8bb1115503560498161062902fe0498492814b015428280bd04da0b0c4b880ab100202fc0c4849707d6031404b812f01ea075c05240bf80aa14140108f43017a15f408185a5010e01ac169886d10d2218c28a835f0429021e45d82d310f1015601080bd04da0b0c6ec880105260a440568057032612da010c0bd01b208e413682c300aa02bc06a8971100208a401080610579008606a80ab017a20044b88229182e366c04883551bb2040c07080d904720154057826d0536071c0c482d9092e1de41f58761010e025c05f813b023a019401040d581b202f413682c3011e0b44076810501aa376402b80ad0525035616180bd01b2023c16880ed020a305c13680e30526124c1a1812501aa01940f0809281c702f406c808f05a203b40828c1701c61c4c0298a1481c702f406c808f05a203b40828c1704720154057826d05862e24071848d14f60c52071c0bd01b2023c16880ed020a305c16183430472015405780e301ca09b411e82bd036206b403383db07ba056422d847701be33040248f0502b508f65d680bc81ab036416880ed017a08e4025804906be08f404880d503fd08f602480bd01b208e43d8802084730acc04782d101da39a40cb901d093a02b466b8dd880ab169402a4161835a058202ac04b01b202f413682c300aa024406a86a703fe03b40fb8a5305a2033404741ff84ee02f413682c31e8200e408d83431bb207fc24b88031b460fac0698299057a06c411941ff84da0a3c0ac81eb04d6019a08dc0bd04da0b0c40a829281ab02f404a80d904da0b0c0f080ad0156023c01c82d101da041460b80d50686266464982911ba606dc6e68255023504161a989ba81ab036402480bd03c202ac04782d101da02b413682c301aa374c0db80d701be144411c8105057230241e88207027a08f2082c19d03fe041211cc26d14060af4027819d03ff16dc57a40d581b202f40f080ab011e0b44076804904da0b0c6ec828f03fa07ac03380d514060af4027819d0b6e2bd464e80d681ab03b4024826d01aa08e415c8ed5033a041400485b715ea07fc06b4239856e406c1cc41eb835a07ac50f41fd84da12341f58315168606b40f5c2bd03d6054411c839883c309b41618f9f052608a41a18dd906aa305c6cd8493092e023c1f582d101da200c5a180d3177e047404b40558092036405e849b0d72008428e8a3701ee040c0fe40218936036416180550156023c16880ed015609dc049815b1b4605640118c490042289a02ac277093602f413682c30526015424b83431bb2368c22b80230532053c66a89851df2040205ec1e1017a08de2d28048842f0d4c3fe40bd875a01ac1d680bc83c301040e08f41058607841d68217058601040f081c11e82036406f82238122188409242178e2e24a40fc80bd112608563778a1c83f3069c14f82c90c3d07861a18e3a838702ac32382130ab225cc40890f4817b0b2405e888680d701ac06c41c1855a247406c41b984b60a620dbccf31da6019a0d7c6a50ac2157c3d2407f852601fc679419580460a640a78bce80fb01f449c418f87d609742e886811c0611440ad416f821e05bc668811682eb2f2c2fc416f8496157c2fc41638aba2f120a0c4090281050e352855f022e0c8a0a0c4650d69031e06387f7096504e65338090826f1544538412b848e0a62090c0cb02c60e740a1826302ad04460b980de821700045854107822e0a2a061c2df21cd02e62ad840707bd02a6113858a80e3035c0d780488037175c17340078036001c02480710133013c03280df00ba01e603c809080631d0435285550aae017411b8b07038200c203dcbe90121006e038804f000e0124032801b00f501e65c380948037001c024806501be006c02585a5014213bc06c80710c06)))) (q (q (ReplayFast.packedGroup 6 0x5641b08294835304fc0d44261865a23bc29e89d484bf02ac7a1827b051207ba0d4c19f185e05aa0bdc19d06b206a2095c289046604aa082c10512e104a61368d87193a019c7c040d385ba09b464e86a71b0e178c0d780d302f6025c094817084b722cc45888af155a212a129c1a71cf9007e1ff84a50ae6070c057819d06b2007a128c919022506b60c2819f0fce061a0c5c1ad031507c60f887b10309091644b8894847b0cf40e041b38366448a11cc5bd0b76219a096c647025908de1f68878846b09ec02b423184f60a2402b41aba2aa08c209ac37316c5032e00e8226800b191c2ac80050bf204d468d80ca810706ac0e1407ba00e035a006c00d00f500460088082845b00441534229801a28720f2c01103c9003e008800e802f004400b4227801a27aa031c00d00c5000e00880028447004474d4221801a148210fc01104590876008866482fb00440be4217801a08820eec01103b908560088a4a82f300440bc4213802215fa107c0111ee908160088fe0827f004409f41ff8022418a0fec01120a907ee0088f9483e3004482341ed80223eea0f5c011106d0786006845e83af00340f641d1801a0dc20e7c00d13d1071e00687188387003438e40cf8022033a0e0c011111d028600880a08373004445c41b1802221720cfc011120d064e00888f4831b004448a41878022232a0c2c01111b505c6008835682df004431a416b802223fa0b0c00d0e01057600686fa82af003437e4155802221da0a7c0111149051e30884c4822b1e2408a402385121864011413b8c9e1d0441a41358a0619f2098d0d1115104be30180450ab2191c2fd85f91a362cc419d412d8bf62fb433f823504bd048e0ef8a6c823f092c300411d802223fc09f87248237077c7fa411580221b9202ac10f18b20152083c2990496041a006c0110019044e3c48fa282170b8c0e281ce81ff0bc40b280a701fd00464e48010820b090c113897e820303ec7d140f5846606e41458115001103960ef86ca81c709b416e821e81b7191c4a440cb8ba20cea05cc2c9112102961648f3c810307047fa406f827a042a036c0731899002e00580de80d723b42e088c080b738240684023848e008c02ac16f022a1e1a01ac4971b46008a012c1330252011c24b40218fc60242008c5a500223764282805b006a3d0c080802100e60094136811b056a1a9a012c0111bb2141401a805b1e8601cc0808021004a046c36781c303bd0096008834312523764282803500b63d0c0398101004a02fc01fc90102460944466402580223764282803500b63d0c03980ab02020d541a18021004a125c3168da3008e0fac22781950532053c71a8cd502361b3c2d981df0d02384c0e98794806b00d40088dd90a0a040402d802101f600fc13686a702361b3c7ef855b03be034c6de403f81f600d40088dd90a0a040402d802101260c5408d86cf037616cc64540258a0a00940718492806b169401f801106863764282810100b6015409788cd1176240442f80351465015607d803f00223764282810106aa016c01082470532008c0a78787199e156408d403f80220d0c6ec85050202016c010803f1e1a04bc02a403f8042016c00883431bb21414080803f072a0d541a9812d1fbe083c03584971b46011c1f581950532044c0c282330ca6094c4a5406b850a039a01fc0fb007d015646685c1120100960128492807f00fc364404780462f94145403f8d56048c42a861d11a500960ac8131092100462d280a5182e011c2a685050a0e016c01080110156085c0ef803b1d92309c26983f300aa032c6f14011808e029460b862503e2141c13b806b002201b41368297169a327410e80d3012e00fc0a3811d097201bc012403f84da00fc102863d020901b6052804700d6004428380fb0a9a305c02d8021027633cc02a806d023633cc32384070101004660b862503e215342828093092a017c7358da3002240b47dc902680d7011c0528c170c4a07c4033855f175a0294023806b182e122c07d854d00b6008408f406b982e18940f8806701f6153402d8021002209b44b4811a802309dc14e8c170a0e01540b5854d01ca036c1ca801102ad01562af8787199e3a4c21881fb0011011e2d280a50a9a305c02d802100aa02ac400821703be011c0358ff5077a1aac4614047915e23b4023886c80ab029460b854d00b6008407d8055137603d202ac0a50a9a141402a80b909120fcc1e98d6a8173015405280fb0a9a141460b827700b6008409a813b19e602e408d413b852e063409d40b981720a84037846b179104d6010805b014a153407d8055182e122c08fc11b00721d746b5840719e6019c0c6811f0ba2061a02ac0a50a9a141460b827709da016c0108135091e0fcc009815d12521bcc0b081550276098402a8b2d15c221f209dc13b052d058609788f682bb09bc535813b8326061209ac02100b602942a6812d0126125409a813a82ab143428888dc827703ec294413584de039a07ac1df0d9d02fe53f87b111a1029607a83ad0e261c4450a80ad017e19a4339807300b60084052811a825f04bc47688c10d56170479c412f925229fa096c0fb023503d602d8f43075a03ec01087110e2603d431686730cd20fcc701811b8d921b3c355817111f103d63af849680b7008406c80f50426016c19383430e120074092804906be) (q (ReplayFast.packedGroup 6 0xd64635803e80ef02ac03b81ef0902059479783c280ef1144227815a80cf019c00b80770b92055a03bc01300ce005c031810d0586339c0c180ab09a63d0c6138e9700ee13b46d18653199e031a086c155059a0702063c13f044d019e0318013018e005c1618ac504ba174401c8f59036607d4004c00900ce0a0c5578151028a1db2004c5d100ce1a94679828314e2101c00484b915aa05243b6406780d209742e885ad00ce168c3534067821a380c340806708a23f6424b410d8ca211fc34040c7818e005a066c19302d625040c340c78412031c12f4013802e2f340668063021a0b0c00b819d096e09b4055880112e2201c0f6822300260fcc0ad419d84da17440da8bf5140630245ab81511a7e0ad46e340cd821a09b400b8063058608ec25b8d270486302460980cd1396081a0c8c1df1f45043600b8063058600bc086409782aa0b5c0d8402f80d200ba00bc063012e005c05cc0b90322018c05c81f903ad06660dc82c9038106460318041123a00542698c2719e60f4c258850b03ad02e605c88ba8227215416a88b0802f025c0318017022604c60dc82d302a9044e04b801700c612dc062819100c6041425b4017802e025c3db825104da018c06480d3002a096c0ea82d510ae217c8228848812f025c0cf8063022606c416b815501d205ac2da82cf0382005c0f28fa28227025c0cf8063030e044c0e082cd02aa03a409f828d0325044e04b8113030e064c2648105041e06b434781fe8227061c0c9819f002e0a3204bc113012e2464098419192320642089c0e9012e044a06ac26d0b5a0a2406a41139232044a0cac86d059a2212090c03b048e134c7328c271d2e048427682891b4639ac02b82270f0e1ffa08fc885059e214a089c6a902250396679824b0d4a0974665811f0bf21ffc641823f0c321f3c33981f2812f025c07281318d5204c20c8c6a91d723e8a0bbc86d05ae214a098c2731f45039604b86a901d2044a071c4d30b5a399422a8c2681b74494101409780c6025c66d84bb00c60b0c07d825f1cca02ac613807708aa3bb413f822d07a63abc258876d1e5e0a9204bc0fb019a3394696846f1505018e07280db012e018c09880c903c6067407181eb02a7078c10480ff187e06440bb8a230c521e2a071c185030e130c071815281b7018c04b80db0261054e534815481b7193c2e48e030fb1025e072818d00c604c406d809702a6039403181f10d9a172409b84871a420a8452f8cf282a7061c10481550076171c0a941579bc2121a0a9c5c901de1b3402b80f70d9d025e098806301b6172407785510d9a015c056827b092e0fbc012c097004a049a098c0e5027e04c40b5413b841e08a2098ca5b030d042e17d849f094e2f5a017c5d104ba042c017412385b604360fb8bac8213033c66f87e081cb043408486a90166018c07285c90c0606643ec410d80c603942e480ef0d9a015c056827b0492124a04bccf3021a025c21c81c922b61f6c0a9917282373c6443c410980c6039436685c901de015c104803b01ee279207fc2090b9215443a081e3041603fa021c2090b921544690804281ff09040df40f7897603fc07d407f8d9a3bb42e480ef00ae02b409382090aa209ec24b807f09260fbc1788cf3021a024c04b8a71095a010a06dc5c901de1ac450080da81cb048c03180e50cc6174432789e50976017c70190dd192a03dc7f2891e81d701a409d40e581ca03ac02286a914da046c5ed809c81cb048c0f4806301ca0454063c5d105de309c7a184d30156115406380771cd6456c15240e58d5204c448c80e505de04c407580450d52018c113815709da0c9c08a8bdf01563e3c140849719e6368c02383d3032a0a64588810919a900be01789a6826303ac354822709da3d0c08a411b912a170444e40eb823603ac35486c9097604c407b824515d6399208dc06301d61aa408d801d0c8e15642e88a71153e058c70180cf20a633cc03381db03a60a52075c06302ea048a051cc590c8e15642e88ac914e2058c7018e210012028c075420784f225fc0dd880f013e408a0bac6470ab201a40ba409b8c8e15642cb8ca5016e081c701824b0ba20bfc04d4217864e055a10ac045016702cc537420b8c9e1212102c4ed044d00ae72586a9188a086c3018327033200aa0eec26d04161a9a08ec1cd142602ac1588f8080c7018c08e81a982aa064c5a98186823b018c0cf811d0362061c2dd8b72823b1f940d4806380c6045607d89e480c7018c0f4811500220192062c2df04da25c440080ab0322088c72a849707de0312031c115003a0474022806511de13bc031414f80ba246208ec115003a01140328a6d0b6a047208ac1dd029e067c08a8187042e085408a814f03ba067c0c68187040a085e3db81550b7a09da102ca3d040a085a0f3c637042d0776354814f022a077448488a7117623dc0f3889117a6119c42f87e510f1079e45d86a90f6e08da0eec14f0472077449487df029e08e42dd81e71f0e31b211cc6a9113e098445941dd822a1edc11c87de829f09d408a80e902aa06340a7819f047a09d40cf811501d205542de826703ba1b3a13bcb21032509d613a811501d221e4846890884eb1f7c08a80e904e708e446285c710e1099e074826d05b633ac3d78a2307e21374162426584da0b6c67587af05120afa123c2f109a605a20acc289048e) (ReplayFast.packedGroup 6 0x37c00f80ed006e369c04740378006049402480df06be00dc00180ed020a05b2022c00300de012200fc003024a036402480df06be007c02280d3006d01160018013011e036405a8124803f000c09280d90092037c1af801f006f073c048401f800604fc7a184ed02f9005e0098003002e012c02780df09de00640228003009634f400f808f01a2011c07685b905960694001804701da34f4047833704de025405e80371809011600b80030092037c027813d002605cc00181250a22190c001804b0026013404140198006004c4fb80d6802f000c00c804b0092013c00f80d1008a03b42dc80171a4a035a022c00300320cdc1378049027a0bbc3a9808d0b5a0a4c1448023062a06dc12a80f301021db428583590385007e69e833706e612ac02280508033000c00f80f901a2049406f813f0092013c00c80ed0c4e023c034c13900260bc409040198006007c068812501be012409c800300920494068836b009e0064001804f009602542db825f00720bbc0348cf3194a092c07287870c9a098c09581bd1dda38f40a6876c80d3000c177804b027e16b430c8158803f000c024813d009e007c001804f009603b42dc826d009204f409480d70002260c0bd8ad2803f0b6c13685ad0512007c06a820d0466036c1268298803f000c02580950b6e09b414d80df01c2038c07e809100e6007a026c00301b9004e05080038006004c066400380260134001801b02aa171c0c340138026000c137808900d201343668e4d0b66025c14982c3022901a6354806b00d2089a035c077009a13bc035406980d2022203bc077011302240268003003609ca04bc0ad093a288c5ba40898f1201360098089036201340dc82d50112004c0f286ce809b022402680031862004c10f40898d52004c08040878aa2172451e8615019e04b2040c28904d60a6200dc1970bae006c3ab905e80632ed42b6849d0062125a03bc067000501a61948002809b004c026406784de2ed40738fdf0ab6045c016401784de0cdc5da80bd0ace005a031c26f004601547268c430ace02f2029c26f004601547268ab1188603d4100823480a30cdc09a85671a8900a613782dd005226ec14981af020e02b40db8c5b00ae0fac6628532809b03ec0fd4047845e1d4c04681a10cb1011661e876c806b09bc16e802917b208642af81af0576178c1e24031851209ec18d402d842208c401a402792e21ee44bf81c50376066a00bc5610285004e022800304de005c0168027003a003c0188013033e078c2e487d3009a26cc314846d14d5004e013804500622464009800304de005c0168155003a003c48e85bd0d9d01160018027003a003c009826f002e00b448e81e90063000c1378271002f03340188919004e0074001800f0026005a018c00304de02ac6cd824f1c0d009e018800304de009c0168013026206a2018c00304de009c01680130d5200c408d80871fe900c6013800304de00b401882730aa216cc07786a9002604243018629008e030c022815c808f18545118341021e029c0938dcc8063000c354826f004e00b400981dd010100b617a819708f63d3a013c02d004e077c01881fa808b004c27684ef1e8622bc4428363017d00c60558003097624642498c2708aa08b453583f300a21d6a016c02703be02ac0fd800304de12ec249849505121c82013c02d031a004c01382f5027e000c0c98a7f06b2087463c8279035900b6018802d0006004c137801512b5009e01380cc807f0bd42e88c7914060ad40444027804e00c6009800304de005448c80179f12005c4f24027804e000a016c2f5000609bc2d9878918f206d415a8b56805306240584027815620044018e4d00460a2424b804707d6045a009cd3d0007018c1618029000612dc0208013032e39a480e8213026605c4112818b04d1004e00980030052018c0dc82d50361004e03180290006044c00980530b823e22009c0fb0007018c0148013123a000c5e680c480271f94001c063004e004c00e8003005204c409f80b300c9009e0318029004e066409f801300ca007410a402780260074014826d12e2200400a818103da088c48c815b07e60f4c013878917ce072c7c48ba302d500a601f8013005a018c0148ce705861d041e581cd06fe09b467587af14461b341f88031015100fe031802d0052025c009817700ca13bc35480ca805300b4009806500c600fc014810d142614d4057804480531aa401f802d0026019403182c302d2091c0ee81d900520b344348483003a054c4398d1d10e101160c982af030900fe0168013023a077c0318045007e0652016c06300ce00b40744067802603ac0098789029e07ea022c867059a21fa01fc4c903f5005e052809c8027018c0098017017100ae2e88e0302c633cc04f802b03da3f6a015c5d100561a1433e8259014605ba015c1410901005e01f801300c6339c086801700ce065448c8063058601142e4802b00fd01163548190807f005c03182c3158a09742e8806700260324022803f15c6047c01c8093103607d402fc20900be01a431b817300ee0a2418a40778b5a015c143827b092501a62e8806904ba1a040c78d11192900fe0098067002e0824022825d0ba201a40ba80770d0218dc01f8652808b06340fe813a807f246401f8045027e031c1f5820502b5031e67982171f1d00fe0648eed16b6))) (q (ReplayFast.packedGroup 5 0x8ec0f3802a801b000c09f8d3d001e004400e805d02fe046400640118006003c0688d3d024a037c0248da50006004400780d11a7a049402480df027e01a2008c00300260004024800f01be04fc0ba80071266000c06f80491a7a0344092825f0271003e00180df05e202ac000826d100225c40178f81154e0d24030811d004e1acc15e8049012201cc019400180060004032804f01be01e400180130002005c03280df09de007c06c801d000e00440078023024a09bc00d8bb501e21274149832702c1008e33a8012801f000c009801f01b2037c000806509de0074003800f0cea049200cc06501be13bc00e80070031007e001809900010036001806501f2003200cc13f02b9005e09f800300260004005c06501be13bc00e800702b9000600980030092007c005813d0001002e001800b002e006406c801f009226440688e0901bd00660098003003e012409e80010006002c00b85530c2a007c024813d01be144400c8637038d006613785f900fa346c2cc83b719d606aa000c0010221002e001804900320364092801f027a000c00540198006007c024804f0032000c048851d0906025474680de8033000c092801704ce091c0688019011d007e00b803100060124092801f01b204f458580030092007c00b86370002033c115401f8006012400f8001002e0494132808a803f005c30a8553194a02dc1f7824b06a23a1200cc003002e03a407682cb009e0694024813d0109005e00180350032005c027813d000602440248b83000604fc025804901b2004c82786430c8a008c0ae8059066a007a011c013009a13d4279834b0006024428e80ba803f000c009804d0122051c11084168033004c001801f002e0364027804b0092006407680630fd6068c02280de8033000c0248017003e00d4048802d011e036402580df0d32034416e8c49006e00640118235005100de0018091009e13b403d802980463934014402d800602ac06f802d00aa030201ac0030026005c06c80df006a13bc0248511006e023c0af8102806b004c001801701b200d4076804b0092013c0d187eb01be007c02980458006013c02480d70836000c009804901ae013c09f82270026013427c84f70696105c28c8b18806b000c009801701b2037c00f804b009201142778019006a016a022c003002e007c022816700a6000c038404585ba000c00f826f009e012c024813d00a6035c00080950b6e2bd45de8bd6806f007c1378017006e02ac7a18c27002a1154726822d1c1629aa01bc003003e012c0248037000603b4027810500a603440008074806f007c13780170029007e0018013002e036409280450092) (q (ReplayFast.packedGroup 4 0x1c0ab8003012204640d3806c800f004c0018001000a001c06c800900ca00f406f84ef0036008c09240098006001c06f80d9009200240688e090002001436685c901de015c04b855104f6125c1f78025000e00040438004801300145e68000800f000c00080050b92025c3668eed024e03fc02482fd01a203bc02b8209007603dc03f8007011e008400080050b92025c3668eed024e04dc02140078006034469e8247024a095c04840058026000c00c80130006001406f813f00020ca40038c4500cd00160018013024a0124002808f01be0024076800b1b4e0362005c003001203b406f812500920014047800b01a2052c1658da5001a1e64048400d8006004c0688125009604fc000809b01ae1764009832f066201341b581e103a2042a005c00902460002004c0130006037c0928049000a023c00480d9001601046bf400b80020b7411d819c8013000c00980010ba2037c02482ef04ba00bc562814b007206cc7ac881b03ea0024049805e800b000c009813f0016004c0018049001a04fc00080df019e003c00884ef12a6180c00281788023003c0338000801f000c0098125001a033c00780d9027e00040978bda801f004c001800d00920004007826f007e00540a5816704a5003e006800300920364092835f019e037c00081cf0122) (ReplayFast.packedGroup 0 0x200142e4800900ca193c56683f5179a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453387 : (runProg 6 (evenMask 217) (s2453387,get4 s2453387 0) p2453387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h64 h90 h100 h105 h106 h112 h120 h122 h123 h125 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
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
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2453387 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3975,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,Z1772,(R Z2752 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4067,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1297 90),(R (R Z2059 u100 100) u112 112),(R u120 Z2908 120)⟩,⟨⟨Z580,Z4152,Z580,Z580⟩,Z1421,Z2363,(R (R Z3182 u64 64) u190 190)⟩,⟨Z845,Z1569,Z2583,Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3995,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1093 70),Z1866,Z2786⟩,⟨⟨(R u106 Z451 106),Z4085,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1344 u155 155),(R Z2193 u171 171),(R u57 Z2928 57)⟩,⟨Z633,(R Z1478 u125 125),Z2401,(R (R Z3236 u64 64) u191 191)⟩,⟨Z902,Z1593,Z2630,Z3911⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4013,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),(R u6 Z1912 6),Z2821⟩,⟨⟨Z498,(R (R Z4105 u100 100) u112 112),Z498,Z498⟩,(R Z1374 u123 123),Z2230,(R u57 Z3015 57)⟩,⟨(R Z709 u143 143),(R u90 Z1513 90),(R (R Z2458 u64 64) u176 176),(R u120 Z3299 120)⟩,⟨Z947,Z1631,Z2661,Z3934⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4033,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1216,(R u71 Z1988 71),Z2849⟩,⟨⟨Z527,Z4133,Z527,Z527⟩,(R u90 Z1405 90),Z2317,(R Z3104 u122 122)⟩,⟨Z768,Z1540,(R u121 Z2532 121),Z3376⟩,⟨Z987,Z1693,Z2704,(R Z3955 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,Z1789,Z2760⟩,⟨⟨(R u1 Z370 1),Z4071,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u90 Z1306 90),(R u106 Z2154 106),(R u57 Z2914 57)⟩,⟨⟨Z610,Z4157,Z610,Z610⟩,(R Z1451 u157 157),(R Z2379 u112 112),Z3200⟩,⟨(R u90 Z873 90),Z1573,(R Z2591 u122 122),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3999 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),Z1883,(R u120 Z2791 120)⟩,⟨⟨(R u106 Z460 106),(R Z4090 u100 100),(R u106 Z460 106),(R u106 Z460 106)⟩,(R Z1348 u155 155),Z2201,(R u57 Z2947 57)⟩,⟨(R u70 Z667 70),Z1483,Z2422,Z3247⟩,⟨Z916,(R (R Z1612 u64 64) u160 160),(R Z2641 u123 123),Z3919⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4018,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1158,(R u70 Z1938 70),(R u120 Z2834 120)⟩,⟨⟨Z506,(R Z4110 u100 100),Z506,Z506⟩,Z1382,Z2240,(R (R Z3075 u64 64) u188 188)⟩,⟨(R u71 Z721 71),(R u90 Z1518 90),Z2488,(R u120 Z3308 120)⟩,⟨Z952,Z1637,(R u120 Z2674 120),Z3940⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4038,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1234 57),(R u71 Z1997 71),(R u120 Z2887 120)⟩,⟨⟨(R Z551 u140 140),Z4138,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1409,(R (R Z2327 u105 105) u125 125),(R u57 Z3112 57)⟩,⟨(R Z789 u112 112),Z1545,(R Z2562 u178 178),Z3385⟩,⟨Z995,(R Z1715 u42 42),Z2730,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1056 u69 69),Z1800,Z2771⟩,⟨⟨(R u65 Z405 65),Z4076,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u90 Z1317 90) u122 122),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u57 Z2918 57)⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,Z1460,Z2385,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u90 Z880 90),Z1579,(R Z2615 u179 179),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4003,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1129 7),Z1890,Z2796⟩,⟨⟨Z477,Z4095,Z477,Z477⟩,Z1356,(R (R Z2217 u105 105) u123 123),(R u57 Z3001 57)⟩,⟨(R u70 Z674 70),Z1491,(R Z2429 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨Z929,Z1616,(R Z2646 u123 123),(R Z3924 u112 112)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4023,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u120 Z1193 120),(R u70 Z1946 70),(R u120 Z2838 120)⟩,⟨⟨Z513,(R Z4124 u112 112),Z513,Z513⟩,Z1392,(R u106 Z2252 106),Z3095⟩,⟨(R u71 Z729 71),Z1523,(R u121 Z2516 121),Z3319⟩,⟨(R Z977 u148 148),(R u1 Z1647 1),(R u120 Z2680 120),Z3945⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4042,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u90 Z1251 90) 121),(R u71 Z2003 71),(R u120 Z2894 120)⟩,⟨⟨Z564,(R Z4142 u112 112),Z564,Z564⟩,(R u90 Z1413 90),Z2333,(R u57 Z3122 57)⟩,⟨(R u65 Z826 65),Z1553,(R Z2566 u178 178),Z3422⟩,⟨Z1001,(R u106 Z1736 106),Z2738,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3989,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),(R Z1823 u164 164),(R u120 Z2782 120)⟩,⟨⟨Z421,Z4081,Z421,Z421⟩,(R (R u90 Z1321 90) u122 122),(R (R u106 Z2169 106) u122 122),(R u57 Z2924 57)⟩,⟨(R Z627 u69 69),Z1468,Z2390,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u90 Z889 90),Z1584,(R Z2620 u179 179),Z3904⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4009,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1144 71),(R Z1901 u69 69),Z2817⟩,⟨⟨Z484,Z4100,Z484,Z484⟩,(R Z1370 u123 123),(R (R Z2222 u105 105) u123 123),(R u57 Z3011 57)⟩,⟨Z682,Z1509,(R Z2433 u112 112),(R u120 Z3292 120)⟩,⟨Z937,Z1621,Z2651,Z3928⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4027,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u120 Z1202 120),(R u70 Z1951 70),Z2843⟩,⟨⟨Z522,Z4129,Z522,Z522⟩,(R Z1399 u26 26),(R (R Z2274 u100 100) u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨Z749,Z1534,(R u121 Z2525 121),Z3328⟩,⟨Z981,(R u65 Z1679 65),Z2688,Z3951⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4047,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1258 121),Z2016,(R u120 Z2903 120)⟩,⟨⟨Z576,Z4147,Z576,Z576⟩,(R u90 Z1417 90),Z2345,Z3176⟩,⟨(R u65 Z834 65),Z1564,Z2573,Z3581⟩,⟨Z1032,Z1749,(R Z2747 u125 125),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,Z1783,Z2753⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4068,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1300 90),(R u57 Z2076 57),(R u120 Z2909 120)⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,Z1426,Z2365,(R Z3183 u190 190)⟩,⟨Z849,Z1570,Z2586,Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3996,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1095 70),(R Z1874 u5 5),Z2787⟩,⟨⟨(R u106 Z454 106),Z4087,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1345 u155 155),(R Z2194 u171 171),(R (R u57 Z2929 57) u185 185)⟩,⟨(R u6 Z647 6),(R Z1479 u125 125),Z2419,(R Z3237 u191 191)⟩,⟨Z905,(R Z1608 u160 160),Z2633,Z3912⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4014,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),(R u6 Z1921 6),Z2823⟩,⟨⟨Z500,(R Z4106 u100 100),Z500,Z500⟩,Z1375,Z2231,Z3052⟩,⟨(R u71 Z714 71),(R u90 Z1514 90),(R (R Z2459 u64 64) u176 176),(R u120 Z3301 120)⟩,⟨Z948,Z1634,Z2662,Z3936⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4034,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1229 57),(R u71 Z1991 71),Z2850⟩,⟨⟨Z533,Z4134,Z533,Z533⟩,Z1406,(R (R Z2323 u105 105) u125 125),(R u57 Z3106 57)⟩,⟨Z771,Z1541,Z2537,Z3380⟩,⟨Z988,Z1696,(R Z2721 u181 181),(R Z3956 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1051 u69 69),(R Z1794 u100 100),Z2761⟩,⟨⟨(R u1 Z383 1),Z4072,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u90 Z1307 90),(R u106 Z2156 106),(R u57 Z2915 57)⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,(R Z1454 u157 157),Z2382,Z3204⟩,⟨Z875,Z1575,(R Z2592 u122 122),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4000 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),Z1884,(R u120 Z2792 120)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z4092,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,Z1349,Z2203,(R u57 Z2948 57)⟩,⟨(R u70 Z668 70),Z1484,Z2424,Z3257⟩,⟨Z925,(R (R Z1613 u64 64) u160 160),(R Z2642 u123 123),Z3920⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4019,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1174,(R u70 Z1940 70),(R u120 Z2835 120)⟩,⟨⟨Z507,(R Z4111 u100 100),Z507,Z507⟩,Z1383,Z2241,(R Z3076 u188 188)⟩,⟨(R u71 Z723 71),(R u90 Z1519 90),(R u57 Z2490 57),(R Z3313 u112 112)⟩,⟨Z963,Z1638,Z2675,Z3942⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4039,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1235 57),(R u71 Z1999 71),(R u120 Z2890 120)⟩,⟨⟨(R Z552 u140 140),Z4139,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1410,(R (R Z2328 u105 105) u125 125),(R u57 Z3116 57)⟩,⟨(R Z791 u112 112),Z1547,(R Z2563 u178 178),Z3386⟩,⟨Z998,(R u106 Z1724 106),Z2732,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3986,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,Z1801,(R Z2779 u56 56)⟩,⟨⟨(R u65 Z408 65),Z4077,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R u90 Z1318 90) u122 122),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u57 Z2919 57)⟩,⟨⟨Z619,Z4166,Z619,Z619⟩,Z1462,Z2386,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u90 Z882 90),Z1581,(R Z2616 u179 179),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4004,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1130 7),Z1892,Z2797⟩,⟨⟨Z478,Z4096,Z478,Z478⟩,Z1359,(R (R Z2219 u105 105) u123 123),(R u57 Z3002 57)⟩,⟨(R u70 Z676 70),Z1496,(R Z2430 u112 112),(R Z3262 u123 123)⟩,⟨Z931,Z1617,Z2647,Z3925⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4024 u112 112),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u120 Z1196 120),(R u70 Z1947 70),(R u120 Z2839 120)⟩,⟨⟨Z516,Z4125,Z516,Z516⟩,Z1393,(R u106 Z2253 106),Z3096⟩,⟨(R u71 Z730 71),(R u90 Z1525 90),(R u121 Z2519 121),Z3320⟩,⟨Z978,(R u65 Z1670 65),Z2682,Z3946⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4043,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 (R u90 Z1252 90) 121),(R u71 Z2004 71),(R u120 Z2896 120)⟩,⟨⟨Z566,(R Z4144 u112 112),Z566,Z566⟩,(R u90 Z1414 90),Z2337,(R u57 Z3123 57)⟩,⟨(R u65 Z828 65),Z1561,(R Z2567 u178 178),Z3425⟩,⟨Z1002,(R Z1742 u100 100),Z2739,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3990,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1086 70),(R Z1824 u164 164),(R u120 Z2783 120)⟩,⟨⟨(R (R Z446 u26 26) u42 42),(R Z4082 u112 112),(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,Z1322,Z2170,(R u57 Z2925 57)⟩,⟨(R Z628 u69 69),Z1471,Z2392,(R (R Z3233 u64 64) u191 191)⟩,⟨Z894,Z1585,Z2621,Z3906⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4010,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u71 Z1146 71),(R Z1902 u69 69),Z2818⟩,⟨⟨Z490,Z4101,Z490,Z490⟩,(R Z1371 u123 123),Z2223,(R u57 Z3012 57)⟩,⟨Z686,Z1510,Z2437,Z3294⟩,⟨Z939,Z1622,Z2655,Z3929⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4029,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u120 Z1204 120),Z1952,Z2845⟩,⟨⟨Z524,Z4130,Z524,Z524⟩,(R u90 Z1402 90),Z2276,(R (R Z3100 u122 122) u123 123)⟩,⟨Z752,Z1535,(R u121 Z2528 121),Z3372⟩,⟨Z982,(R u65 Z1682 65),(R u120 Z2691 120),Z3952⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4063,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1260 121),Z2022,(R u120 Z2905 120)⟩,⟨⟨Z577,Z4148,Z577,Z577⟩,Z1418,(R u106 Z2360 106),(R (R Z3179 u64 64) u190 190)⟩,⟨(R u65 Z835 65),Z1565,Z2577,Z3613⟩,⟨Z1034,Z1751,(R Z2748 u125 125),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3977,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1043,Z1784,Z2758⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4069 u112 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1301 90),(R u57 Z2078 57),(R u120 Z2910 120)⟩,⟨⟨Z607,Z4155,Z607,Z607⟩,Z1428,(R u106 Z2372 106),(R (R Z3184 u64 64) u190 190)⟩,⟨Z858,Z1571,(R Z2588 u122 122),Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3997,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),Z1880,Z2788⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z4088,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,(R Z1346 u155 155),(R Z2195 u171 171),(R u121 Z2943 121)⟩,⟨(R u70 Z661 70),(R Z1480 u125 125),Z2420,Z3245⟩,⟨Z907,(R (R Z1609 u64 64) u160 160),Z2636,Z3914⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4015,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R u6 Z1925 6),Z2824⟩,⟨⟨Z503,(R Z4107 u100 100),Z503,Z503⟩,Z1380,Z2232,(R (R Z3073 u64 64) u188 188)⟩,⟨(R u71 Z717 71),Z1516,(R (R Z2460 u64 64) u176 176),Z3303⟩,⟨Z950,Z1635,Z2663,Z3937⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4035,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1231 57),(R u71 Z1993 71),Z2858⟩,⟨⟨Z537,Z4135,Z537,Z537⟩,Z1407,(R (R Z2325 u105 105) u125 125),(R u57 Z3110 57)⟩,⟨Z777,Z1543,Z2541,Z3382⟩,⟨Z992,Z1699,(R Z2725 u181 181),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1053 u69 69),(R Z1795 u100 100),Z2762⟩,⟨⟨(R u65 Z396 65),Z4074,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u90 Z1309 90),(R u106 Z2158 106),(R u57 Z2916 57)⟩,⟨⟨Z613,Z4160,Z613,Z613⟩,Z1456,Z2383,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u90 Z876 90),Z1576,(R Z2593 u122 122),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4001,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),Z1886,(R u120 Z2793 120)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z4093,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,Z1353,Z2205,(R u57 Z2951 57)⟩,⟨(R u70 Z670 70),Z1485,Z2425,(R (R Z3258 u123 123) u125 125)⟩,⟨Z926,Z1614,(R Z2644 u123 123),Z3921⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4020 u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1187 u56 56),(R u70 Z1941 70),(R u120 Z2836 120)⟩,⟨⟨Z510,(R Z4112 u100 100),Z510,Z510⟩,Z1384,Z2242,(R (R Z3077 u64 64) u188 188)⟩,⟨(R u71 Z726 71),(R u90 Z1520 90),(R u57 Z2493 57),Z3317⟩,⟨(R Z975 u148 148),Z1639,Z2677,Z3943⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4040 u112 112),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u90 Z1246 90) 121),(R u71 Z2000 71),(R u120 Z2891 120)⟩,⟨⟨(R Z553 u140 140),(R Z4140 u112 112),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1411,Z2329,(R u57 Z3117 57)⟩,⟨(R u65 Z821 65),Z1549,(R Z2564 u178 178),Z3390⟩,⟨Z999,Z1725,Z2733,(R Z3963 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3987,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1069 6),Z1811,(R u120 Z2780 120)⟩,⟨⟨(R u65 Z411 65),(R Z4078 u100 100),(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R u90 Z1319 90) u122 122),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u57 Z2920 57)⟩,⟨⟨Z622,Z4167,Z622,Z622⟩,Z1465,Z2388,(R Z3210 u122 122)⟩,⟨Z884,Z1582,(R Z2618 u179 179),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4005,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),Z1895,Z2804⟩,⟨⟨Z480,Z4097,Z480,Z480⟩,Z1360,(R (R Z2220 u105 105) u123 123),(R u57 Z3003 57)⟩,⟨(R u70 Z677 70),Z1497,(R Z2431 u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨Z933,Z1618,Z2649,Z3926⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4025,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u120 Z1198 120),(R u70 Z1949 70),(R u120 Z2840 120)⟩,⟨⟨Z519,Z4126,Z519,Z519⟩,Z1394,Z2259,Z3097⟩,⟨(R u71 Z732 71),(R u90 Z1526 90),(R u121 Z2522 121),Z3321⟩,⟨Z979,(R u65 Z1673 65),(R u120 Z2684 120),Z3949⟩⟩,⟨⟨⟨Z315,Z4045,Z315,Z315⟩,(R u121 Z1255 121),Z2005,(R u120 Z2900 120)⟩,⟨⟨Z574,(R Z4145 u112 112),Z574,Z574⟩,(R u90 Z1415 90),Z2339,(R u57 Z3124 57)⟩,⟨(R u65 Z830 65),Z1562,Z2570,Z3427⟩,⟨Z1003,Z1746,Z2742,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3991 u100 100),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),(R Z1825 u164 164),Z2784⟩,⟨⟨Z448,Z4083,Z448,Z448⟩,Z1330,(R Z2191 u171 171),(R u57 Z2926 57)⟩,⟨(R Z630 u69 69),(R Z1476 u125 125),Z2394,(R (R Z3234 u64 64) u191 191)⟩,⟨Z898,Z1586,Z2623,Z3909⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4011,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),(R Z1904 u69 69),Z2819⟩,⟨⟨Z493,(R Z4103 u100 100),Z493,Z493⟩,(R Z1372 u123 123),Z2228,(R u57 Z3013 57)⟩,⟨(R u7 Z694 7),Z1511,Z2439,(R u120 Z3295 120)⟩,⟨Z942,Z1626,Z2656,Z3930⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4030,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u120 Z1207 120),Z1958,Z2846⟩,⟨⟨Z525,Z4131,Z525,Z525⟩,(R u90 Z1403 90),Z2304,(R (R Z3101 u122 122) u123 123)⟩,⟨Z755,Z1536,(R u121 Z2529 121),Z3373⟩,⟨Z984,(R u65 Z1685 65),(R Z2697 u100 100),Z3953⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4064,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1261 121),(R Z2034 u56 56),(R u120 Z2906 120)⟩,⟨⟨Z578,Z4150,Z578,Z578⟩,Z1419,(R u106 Z2361 106),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u65 Z837 65),Z1566,Z2579,Z3632⟩,⟨Z1035,Z1752,(R Z2750 u125 125),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3978,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1045,Z1786,Z2759⟩,⟨⟨Z368,Z4070,Z368,Z368⟩,(R u90 Z1303 90),(R u57 Z2080 57),(R u120 Z2911 120)⟩,⟨⟨Z609,Z4156,Z609,Z609⟩,(R Z1450 u157 157),(R u106 Z2374 106),Z3198⟩,⟨Z872,Z1572,(R Z2589 u122 122),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3998,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),Z1881,(R u120 Z2790 120)⟩,⟨⟨(R u90 Z459 90),Z4089,(R u90 Z459 90),(R u90 Z459 90)⟩,(R Z1347 u155 155),(R Z2196 u171 171),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u70 Z664 70),Z1481,Z2421,Z3246⟩,⟨Z913,(R (R Z1610 u64 64) u160 160),Z2639,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4017,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R u120 Z2833 120)⟩,⟨⟨Z504,(R Z4108 u100 100),Z504,Z504⟩,Z1381,Z2233,(R (R Z3074 u64 64) u188 188)⟩,⟨(R u71 Z720 71),Z1517,(R (R Z2461 u64 64) u176 176),(R u120 Z3305 120)⟩,⟨Z951,Z1636,Z2667,Z3938⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4036 u100 100),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1232 57),(R u71 Z1994 71),(R u120 Z2886 120)⟩,⟨⟨(R Z550 u140 140),Z4137,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1408,(R Z2326 u125 125),(R u57 Z3111 57)⟩,⟨(R Z787 u112 112),Z1544,Z2554,Z3384⟩,⟨Z993,Z1705,Z2729,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1055 u69 69),(R Z1796 u100 100),Z2770⟩,⟨⟨(R u65 Z399 65),Z4075,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u90 Z1312 90),(R u106 Z2161 106),(R u57 Z2917 57)⟩,⟨⟨Z616,Z4161,Z616,Z616⟩,Z1457,Z2384,(R (R Z3206 u122 122) u125 125)⟩,⟨Z878,Z1578,Z2594,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4002,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,Z1889,(R u120 Z2794 120)⟩,⟨⟨Z474,(R Z4094 u112 112),Z474,Z474⟩,Z1354,Z2214,(R u57 Z3000 57)⟩,⟨(R u70 Z673 70),Z1490,Z2427,(R (R Z3259 u123 123) u125 125)⟩,⟨Z928,Z1615,(R Z2645 u123 123),Z3922⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4022,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1190,(R u70 Z1944 70),(R u120 Z2837 120)⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,Z1385,Z2243,(R (R Z3078 u64 64) u188 188)⟩,⟨(R u71 Z727 71),Z1522,(R u57 Z2499 57),Z3318⟩,⟨(R Z976 u148 148),(R u1 Z1644 1),(R u120 Z2678 120),Z3944⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4041,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u90 Z1249 90) 121),(R u71 Z2002 71),(R u120 Z2892 120)⟩,⟨⟨Z556,(R Z4141 u112 112),Z556,Z556⟩,(R u90 Z1412 90),Z2332,(R u57 Z3118 57)⟩,⟨(R u65 Z824 65),Z1550,(R Z2565 u178 178),Z3415⟩,⟨Z1000,(R u106 Z1727 106),Z2736,(R Z3964 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3988,Z35,Z35⟩,(R u6 Z1073 6),(R Z1821 u164 164),(R u120 Z2781 120)⟩,⟨⟨(R Z417 u105 105),Z4080,(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R u90 Z1320 90) u122 122),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u57 Z2922 57)⟩,⟨Z625,Z1466,Z2389,Z3211⟩,⟨(R u90 Z886 90),Z1583,(R Z2619 u179 179),Z3902⟩⟩,⟨⟨⟨Z161,Z4006,Z161,Z161⟩,(R u71 Z1142 71),(R Z1900 u69 69),Z2806⟩,⟨⟨Z481,Z4099,Z481,Z481⟩,Z1365,(R Z2221 u123 123),(R u57 Z3010 57)⟩,⟨(R u70 Z679 70),(R u90 Z1508 90),(R Z2432 u112 112),Z3291⟩,⟨Z935,Z1620,Z2650,Z3927⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4026,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1200,(R u70 Z1950 70),(R u120 Z2841 120)⟩,⟨⟨Z521,Z4127,Z521,Z521⟩,Z1395,(R u106 Z2265 106),Z3098⟩,⟨Z735,Z1531,(R u121 Z2523 121),Z3327⟩,⟨Z980,(R u65 Z1676 65),(R u120 Z2686 120),Z3950⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4046,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1257 121),Z2011,(R u120 Z2902 120)⟩,⟨⟨Z575,(R Z4146 u112 112),Z575,Z575⟩,(R u90 Z1416 90),Z2343,Z3158⟩,⟨(R u65 Z832 65),Z1563,Z2571,Z3545⟩,⟨Z1004,Z1748,Z2745,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3992 u100 100),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1091 70),Z1852,Z2785⟩,⟨⟨(R u90 Z450 90),Z4084,(R u90 Z450 90),(R u90 Z450 90)⟩,(R Z1343 u155 155),(R Z2192 u171 171),(R u57 Z2927 57)⟩,⟨(R Z631 u69 69),(R Z1477 u125 125),Z2398,(R (R Z3235 u64 64) u191 191)⟩,⟨Z900,Z1587,Z2624,Z3910⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4012,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),Z1905,Z2820⟩,⟨⟨Z495,(R Z4104 u100 100),Z495,Z495⟩,(R Z1373 u123 123),Z2229,(R u57 Z3014 57)⟩,⟨(R u7 Z695 7),(R u90 Z1512 90),(R (R Z2456 u64 64) u176 176),Z3297⟩,⟨Z945,Z1628,Z2657,Z3933⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4031,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1210,(R u7 Z1978 7),Z2847⟩,⟨⟨Z526,(R Z4132 u112 112),Z526,Z526⟩,(R u90 Z1404 90),Z2306,(R (R Z3102 u122 122) u123 123)⟩,⟨Z758,Z1538,(R u121 Z2531 121),Z3375⟩,⟨Z986,(R Z1687 u105 105),Z2700,Z3954⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4065 u100 100),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u90 Z1296 90),(R u120 Z2040 120),(R u120 Z2907 120)⟩,⟨⟨Z579,Z4151,Z579,Z579⟩,Z1420,(R u106 Z2362 106),(R (R Z3181 u64 64) u190 190)⟩,⟨Z840,Z1567,Z2580,Z3651⟩,⟨Z1037,Z1754,(R Z2751 u125 125),Z3974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453387 ok2453387)
