import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2462588 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17249067201) (lf 286725) (lf 286725)) (node (lf 31338833174565) (lf 14227767313) (lf 31338833174565) (lf 31338833174565)) (lf 106115288670369) (lf 14967070879)) (node (node (lf 1695889) (lf 3522857) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 131953878499386) (lf 3288719399) (lf 3288719399)) (lf 110514274869385) (lf 1062977070778040484)) (node (node (lf 88520954929301) (lf 3342687) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571364) (lf 14027448519) (lf 139104396091627)) (node (node (lf 14966579351) (lf 12482723845) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 8120868937) (lf 132507191877809))) (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118005452542083208) (lf 17046683665) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 17248805073)) (node (node (lf 1712273) (lf 3473717) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 136905372803241)) (node (node (lf 10404224882845128286226) (lf 3441003) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 132505178595529) (lf 9298240007368016167084)) (node (node (lf 3422871587) (lf 16107217008) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 12765570287955624935450) (lf 679987))) (node (node (node (lf 1122313) (lf 3293453) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 98967321215016) (lf 129204361715875) (lf 129204361715875)) (lf 112713432342723) (lf 6778806307)) (node (node (lf 29138736029715) (lf 3178821) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030833321) (lf 14630568026) (lf 132503030833321) (lf 132503030833321)) (lf 6241755211) (lf 13355938164705535475754)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 14295916691) (lf 69826438324303)) (node (node (lf 55528894275619) (lf 1572871) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705567) (lf 51133398294605) (lf 1711436585126035516))) (node (node (node (lf 1679505) (lf 3277083) (lf 1679505) (lf 1679505)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 56630151028807) (lf 59930162274341)) (node (node (lf 7822230220957683957892) (lf 3178833) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 17046683750) (lf 1466531) (lf 1466531)) (lf 14832738501) (lf 62129722712109)) (node (node (lf 14832345237) (lf 3539325) (lf 14832345237) (lf 14832345237)) (lf 34638576115755) (lf 12544200348022960848916) (lf 1144045712696787118)) (node (node (lf 8412490009117514285188) (lf 16644104312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325167) (lf 139103053766813) (lf 1720444884026638398)))) (node (node (node (node (lf 548883) (lf 17249050865) (lf 548883) (lf 548883)) (node (lf 10920688686960707141640) (lf 15301640209) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933595480224) (lf 17114587343)) (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 13423345736) (lf 4228243499) (lf 4228243499)) (lf 128107132035269) (lf 1612349146651181126)) (node (node (lf 88520954912905) (lf 3391845) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 14966972619) (lf 130307900350669)) (node (node (lf 10805829785) (lf 13422862408) (lf 10805829785) (lf 10805829785)) (lf 68723570860061) (lf 189124053729352) (lf 132507057660081))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 58827831877675) (lf 102264782405656) (lf 58827831877675) (lf 58827831877675)) (lf 14161600707) (lf 14832771233)) (node (node (lf 3422773267) (lf 3359035) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 1117024664621449384)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (lf 66524279021593) (lf 16174948557) (lf 9298240007367613317292)) (node (node (lf 11208532131) (lf 16912523388) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 122610379350219) (lf 1728691))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053937981860438178) (lf 116559507521576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 7181459523)) (node (node (lf 46732801187861) (lf 3211591) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 138553095848026) (lf 1466419) (lf 1466419)) (lf 7315529805) (lf 130307900137643)) (node (node (lf 4093878293) (lf 3449251) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 14698569923) (lf 110620845065368920025317422)) (node (node (lf 55528894341157) (lf 14227767303) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405471) (lf 68725718605853) (lf 140754468831452))) (node (node (node (lf 918828892453732484) (lf 3457315) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 128654940913716) (lf 11611234469) (lf 11611234469)) (lf 13893165251) (lf 13134568224772871192612)) (node (node (lf 10268893331) (lf 3424597) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 139653681234026) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 68726792478797)) (node (node (lf 4228112411) (lf 3441023) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 120960574963860) (lf 1657386792662171728)) (node (node (lf 56627600613411) (lf 17046757502) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421873) (lf 16980353229) (lf 140754602934462)))) (node (node (node (node (lf 1335429) (lf 141303956250817) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 15704342545) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 14967070879)) (node (node (lf 1187857) (lf 3244337) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 1572966) (lf 7449600047) (lf 7449600047)) (lf 1044949476249731208) (lf 13208364209366475784230)) (node (node (lf 828750302635278484) (lf 3539301) (lf 828750302635278484) (lf 828750302635278484)) (lf 12416508055) (lf 16040845519) (lf 139104396091621)) (node (node (lf 12953329821) (lf 14630821978) (lf 12953329821) (lf 12953329821)) (lf 106115557187765) (lf 52233044189267) (lf 9445818464107210014928))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 10994736874783114616866) (lf 119856968712216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8338874188302428700867) (lf 140752388325536)) (node (node (lf 12013707411) (lf 3277117) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 125358553464916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129207314768067) (lf 1925227)) (node (node (lf 120407194820755) (lf 3408241) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 6107603027) (lf 69826572574823)) (node (node (lf 11476983971) (lf 10200743943) (lf 11476983971) (lf 11476983971)) (lf 7084401006900703232156) (lf 122610245001371) (lf 141303956185273))) (node (node (node (lf 368657) (lf 3178773) (lf 368657) (lf 368657)) (node (lf 3288703019) (lf 128654135607336) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 15369789635)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840803) (lf 131956697071716) (lf 3959840803) (lf 3959840803)) (lf 100344827939109294114947140) (lf 1071986469458690218)) (node (node (lf 10805813403) (lf 3187075) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 5704933397) (lf 140203907735759)) (node (node (lf 99517413499043) (lf 15301927012) (lf 99517413499043) (lf 99517413499043)) (lf 17114341567) (lf 14832853205) (lf 139104060407996))) (node (node (node (lf 253959) (lf 3309861) (lf 253959) (lf 253959)) (node (lf 12685025453) (lf 139650057355316) (lf 12685025453) (lf 12685025453)) (lf 4899528773) (lf 128108474425509)) (node (node (lf 10671546515) (lf 3293529) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286629) (lf 138555109113976) (lf 33538930286629) (lf 33538930286629)) (lf 7449747535) (lf 62129722662957)) (node (node (lf 10805829787) (lf 1089553) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 14967005335) (lf 1657386792527724592)) (node (node (lf 10847144907794593103878) (lf 11275477032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 141300197744825) (lf 9298154428528259072156) (lf 141304359002353)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 16643981329) (lf 128105521160357) (lf 128105521160357)) (lf 5570617411) (lf 17114587295)) (node (node (lf 663569) (lf 3309875) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 16913006716) (lf 16040468655) (lf 16040468655)) (lf 50033081278531) (lf 136904835899593)) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (lf 104465954128022) (lf 62127843418185) (lf 139104396091565)) (node (node (lf 2617548835) (lf 1089638) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 51133398278171) (lf 9445818464106941382832))) (node (node (node (lf 1122439) (lf 3178765) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 131951596797976) (lf 102815948431523) (lf 102815948431523)) (lf 55530505183301) (lf 1859683)) (node (node (lf 12013756563) (lf 3309887) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783081) (lf 136353669906516) (lf 106114751783081) (lf 106114751783081)) (lf 1053962173263995074) (lf 59930565173291)) (node (node (lf 981871590655615122) (lf 3359091) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711688377) (lf 6107586579) (lf 69826572574767)) (node (node (lf 15235113123) (lf 12080021511) (lf 15235113123) (lf 15235113123)) (lf 9298010295745849426076) (lf 999920078253801626) (lf 2072701))) (node (node (node (lf 630829) (lf 3490073) (lf 630829) (lf 630829)) (node (lf 3288703013) (lf 139649252048936) (lf 3288703013) (lf 3288703013)) (lf 8412670172895966150788) (lf 1053967672365564066)) (node (node (lf 117110136316053) (lf 3342667) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 15704342630) (lf 12550840499) (lf 12550840499)) (lf 15906480331) (lf 1941613)) (node (node (lf 10805813397) (lf 3416479) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 6241820741) (lf 1144046262788374734)) (node (node (lf 125905692598437) (lf 15704580202) (lf 125905692598437) (lf 125905692598437)) (lf 12819325087) (lf 121510733455565) (lf 210015244632158))) (node (node (node (lf 647215) (lf 3375401) (lf 647215) (lf 647215)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 5436416009) (lf 130307766132901)) (node (node (lf 1677893641) (lf 3277149) (lf 1677893641) (lf 1677893641)) (lf 11363464594523139899412) (lf 6375989319) (lf 68726792429613)) (node (node (lf 10671579287) (lf 11274616837) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 14899888278) (lf 141303419363561)) (node (node (lf 11745419427) (lf 1572881) (lf 11745419427) (lf 11745419427)) (lf 106115557171361) (lf 1576312102422429726) (lf 17249067257))))) (node (node (node (node (node (lf 548869) (lf 141304224751857) (lf 548869) (lf 548869)) (node (lf 31339370061863) (lf 14228267092) (lf 31339370061863) (lf 31339370061863)) (lf 7121298999747529801888) (lf 1827023)) (node (node (lf 1302663) (lf 3162411) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 136351925076026) (lf 4228259887) (lf 4228259887)) (lf 128107132035271) (lf 1044961022799544484)) (node (node (lf 84122774184073) (lf 3514795) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163571348) (lf 14966989007) (lf 132507057873101)) (node (node (lf 14966841503) (lf 12483338298) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 5704851481) (lf 141303419347177))) (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 17046839422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 14966988961)) (node (node (lf 1204243) (lf 3522869) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 13422608456) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 132506789159081)) (node (node (lf 10404368998033204142098) (lf 3457387) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 16174948559) (lf 8855504637150434525356)) (node (node (lf 6644097059) (lf 16643981317) (lf 6644097059) (lf 6644097059)) (lf 106115557138605) (lf 12765561280206010400794) (lf 203416228479026))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (lf 117111478853827) (lf 7181492323)) (node (node (lf 46732801122323) (lf 3195205) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 128657491050586) (lf 132504104607917) (lf 132504104607917)) (lf 7315497035) (lf 13355929156955920744490)) (node (node (lf 4093878299) (lf 3375481) (lf 4093878299) (lf 4093878299)) (lf 106115288703129) (lf 1794259) (lf 69826438324271)) (node (node (lf 29140078370853) (lf 1572999) (lf 29140078370853) (lf 29140078370853)) (lf 1432179320012783646) (lf 68725718605909) (lf 1711436585126035516))) (node (node (node (lf 1417373) (lf 3440925) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 119858847760436) (lf 7315365933) (lf 7315365933)) (lf 12027628456416746422278) (lf 1603340847750594628)) (node (node (lf 7822230220957885309060) (lf 3211601) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466515) (lf 131957099724906) (lf 1466515) (lf 1466515)) (lf 15906480325) (lf 68726792478821)) (node (node (lf 14832607389) (lf 3359103) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051498) (lf 121510330785941) (lf 1974385)) (node (node (lf 8412526037914533249156) (lf 16912449543) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325151) (lf 14832804045) (lf 140203773386943)))) (node (node (node (node (lf 548899) (lf 141304224686273) (lf 548899) (lf 548899)) (node (lf 10920724715757726105608) (lf 15302008932) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9445602264933327044768) (lf 17114587295)) (node (node (lf 1695903) (lf 3522861) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 14228652116) (lf 7449468971) (lf 7449468971)) (lf 1044949476249747652) (lf 1612349146651181094)) (node (node (lf 101715631349909) (lf 3424613) (lf 101715631349909) (lf 101715631349909)) (lf 12416606359) (lf 16040714443) (lf 130307900350637)) (node (node (lf 12953329823) (lf 14227767301) (lf 12953329823) (lf 12953329823)) (lf 68723570810925) (lf 189124053631000) (lf 141303419314385))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 58827831894059) (lf 12886147096) (lf 58827831894059) (lf 58827831894059)) (lf 15235342531) (lf 17248788641)) (node (node (lf 5570256915) (lf 3391803) (lf 5570256915) (lf 5570256915)) (node (lf 62125695688745) (lf 138551887888456) (lf 62125695688745) (lf 62125695688745)) (lf 129207314784459) (lf 1080992018976014504)) (node (node (lf 120407060603027) (lf 3285391) (lf 120407060603027) (lf 120407060603027)) (lf 1405189058262794264) (lf 16174948553) (lf 1957999)) (node (node (lf 11476967587) (lf 17046683653) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 122610379350171) (lf 15168323762))) (node (node (node (lf 7379382255801213173892) (lf 3260687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944579064430763) (lf 119858042454056) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747322053) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3227975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (lf 6241755205) (lf 131407411962059)) (node (node (lf 6241361941) (lf 3473785) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 14698569875) (lf 140203907735787)) (node (node (lf 88255274378863047984037892) (lf 14228185172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117051) (lf 68725718556749) (lf 140754468831420))) (node (node (node (lf 253969) (lf 3522851) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 131953475846196) (lf 12684992683) (lf 12684992683)) (lf 927851487757353094) (lf 1603340847750348836)) (node (node (lf 10671562903) (lf 3473749) (lf 10671562903) (lf 10671562903)) (node (lf 33538661834789) (lf 136355548954736) (lf 33538661834789) (lf 33538661834789)) (lf 5436465227) (lf 68726792478765)) (node (node (lf 6375596059) (lf 3473791) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 117112082825364) (lf 1657386792662171696)) (node (node (lf 56628003282983) (lf 10200743953) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421857) (lf 16980353181) (lf 1153061708313116862)))) (node (node (node (node (lf 1597573) (lf 17249018049) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 15704662122) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 15705047146) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 136905372803301)) (node (node (lf 828746454143238280) (lf 3359079) (lf 828746454143238280) (lf 828746454143238280)) (lf 12819259543) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 12953329817) (lf 15301640197) (lf 12953329817) (lf 12953329817)) (lf 106115557187757) (lf 52233044189259) (lf 9445818464107210014896))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 125354526933016) (lf 96218878664867) (lf 96218878664867)) (lf 1613893) (lf 1153043565163184288)) (node (node (lf 14161191059) (lf 3162431) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 14227914836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 981897982156300482) (lf 61030211084387)) (node (node (lf 120409073901723) (lf 3441009) (lf 120409073901723) (lf 120409073901723)) (lf 16711622837) (lf 5704933443) (lf 62129856897103)) (node (node (lf 12013854883) (lf 10201653272) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401697964) (lf 999920078253867210) (lf 17181909224))) (node (node (node (lf 630801) (lf 3195157) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 131952670539816) (lf 3020251173) (lf 3020251173)) (lf 7822338331541218279556) (lf 15369789603)) (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840787) (lf 136354743648356) (lf 3959840787) (lf 3959840787)) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 10537361557) (lf 3219847) (lf 10537361557) (lf 10537361557)) (lf 9150449853405299277976) (lf 51132995625029) (lf 140203907735727)) (node (node (lf 125905692565667) (lf 835591) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117039) (lf 14832853197) (lf 1153060608667254972))) (node (node (node (lf 647175) (lf 3211559) (lf 647175) (lf 647175)) (node (lf 15906250925) (lf 12886425658) (lf 15906250925) (lf 15906250925)) (lf 5436416071) (lf 130307497681093)) (node (node (lf 1237139) (lf 3359067) (lf 1237139) (lf 1237139)) (node (lf 11363464596172608782372) (lf 139654620758136) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5302214727) (lf 68727060930637)) (node (node (lf 10805829783) (lf 1187973) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 14966907031) (lf 141303419363565)) (node (node (lf 96218610196643) (lf 12080021521) (lf 96218610196643) (lf 96218610196643)) (lf 106115691323553) (lf 1826911) (lf 17249067261)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 16644186232) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 14967087313)) (node (node (lf 1187977) (lf 3375413) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 17047224446) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 136904835899561)) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (lf 101167016493206) (lf 12396576851988690042896) (lf 139104127590605)) (node (node (lf 2885984291) (lf 15704342533) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 52232909905995) (lf 9445818463007429755056))) (node (node (node (lf 1237127) (lf 3195149) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 136349643374616) (lf 129204227498147) (lf 129204227498147)) (lf 55531042054213) (lf 6913040483)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849705) (lf 138552693194836) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 61030076801067)) (node (node (lf 981886983952629915) (lf 3391859) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416524441) (lf 1745107) (lf 69826438324327)) (node (node (lf 8338730055520019054755) (lf 12080701492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808193998979228) (lf 990912328639266970) (lf 208915598770268))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094042157) (lf 102266661453876) (lf 4094042157) (lf 4094042157)) (lf 8412670172896167501956) (lf 1876069)) (node (node (lf 117110136348821) (lf 3457357) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 16107044966) (lf 12148170915) (lf 12148170915)) (lf 14027432133) (lf 62129722712165)) (node (node (lf 12684894365) (lf 3441021) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 6241820693) (lf 1144046262788374702)) (node (node (lf 125906229469349) (lf 16107044871) (lf 125906229469349) (lf 125906229469349)) (lf 17114325179) (lf 139103053766869) (lf 210015244632126))) (node (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 125356808634426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101424440460528091144) (lf 128108474179749)) (node (node (lf 3825410069) (lf 3342685) (lf 3825410069) (lf 3825410069)) (lf 11363464596172608667668) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 12819095707) (lf 11275378728) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 14094483606) (lf 132507192074449)) (node (node (lf 783718705347707014) (lf 1573009) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728441) (lf 1827035) (lf 141304358969537))))) (node (node (node (node (node (lf 286727) (lf 17249050873) (lf 286727) (lf 286727)) (node (lf 31339370061861) (lf 14630469649) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933595545776) (lf 2089183)) (node (node (lf 1433735) (lf 3195179) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 138550948364346) (lf 7449485359) (lf 7449485359)) (lf 114912455614601) (lf 1062975421309026468)) (node (node (lf 101715094462613) (lf 3162467) (lf 101715094462613) (lf 101715094462613)) (lf 828761849185206420) (lf 16040730831) (lf 132507057873069)) (node (node (lf 8191210140627843104918) (lf 1572869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 8120868889) (lf 132507057856721))) (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 92369177608216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235326147) (lf 17248805025)) (node (node (lf 1812111379) (lf 3211577) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 3178861) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 14027432137) (lf 9298240007368015970476)) (node (node (lf 6644129827) (lf 16644087928) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 12765570287405265141786) (lf 1859795))) (node (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167022243) (lf 12886278184) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 6913024067)) (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607913) (lf 131956025983066) (lf 132504104607913) (lf 132504104607913)) (lf 5436448837) (lf 13355938164155175485482)) (node (node (lf 6241361947) (lf 3408249) (lf 6241361947) (lf 6241361947)) (lf 136902151184565) (lf 1728707) (lf 69826438291535)) (node (node (lf 55528357437477) (lf 13422362631) (lf 55528357437477) (lf 55528357437477)) (lf 12953575611) (lf 51133398294557) (lf 141304224653533))) (node (node (node (lf 1679517) (lf 3490077) (lf 1679517) (lf 1679517)) (node (lf 90673421238059478307651620) (lf 125356405981236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13490512067) (lf 1603340847750594596)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 136355146301546) (lf 12550824099) (lf 12550824099)) (lf 15906611405) (lf 59930565189709)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 121510330671253) (lf 62129856946225)) (node (node (lf 8412526040113556504708) (lf 16912539772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9371810785588751483038) (lf 16980353237) (lf 140754603065566)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050817) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724719606218145800) (lf 835601) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9445602263833815416992) (lf 14967070927)) (node (node (lf 1695919) (lf 3178801) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 14631305306) (lf 4228243495) (lf 4228243495)) (lf 936859236700815496) (lf 1612345298024710182)) (node (node (lf 101715094446217) (lf 3457381) (lf 101715094446217) (lf 101715094446217)) (lf 12819308711) (lf 14966972615) (lf 139104127639757)) (node (node (lf 106113677893785) (lf 14228168788) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 1549304248150851608) (lf 141303419314353))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 58827831861283) (lf 109961363914776) (lf 58827831861283) (lf 58827831861283)) (lf 14161633475) (lf 140752388325584)) (node (node (lf 10134659219) (lf 3440955) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 139651399532616) (lf 62125695672361) (lf 62125695672361)) (lf 129206509461699) (lf 1117020815994978472)) (node (node (lf 120409073885339) (lf 3342703) (lf 120409073885339) (lf 120409073885339)) (lf 12953526453) (lf 8855378520966094717072) (lf 62129856929895)) (node (node (lf 12013838499) (lf 17046741118) (lf 12013838499) (lf 12013838499)) (lf 139100905971885) (lf 121510733439179) (lf 2039929))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944579064422562) (lf 125355600674856) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840344261) (lf 106993846205060452603936802)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187619) (lf 15301656676) (lf 3557187619) (lf 3557187619)) (lf 7315497029) (lf 129207851638955)) (node (node (lf 6241624093) (lf 3506553) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 1744981) (lf 132507192090831)) (node (node (lf 99517145063587) (lf 14630838362) (lf 99517145063587) (lf 99517145063587)) (lf 12953575599) (lf 68725718556701) (lf 140754468700348))) (node (node (node (lf 385041) (lf 3178789) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 136351522422836) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 130307766132963)) (node (node (lf 10671562903) (lf 3490133) (lf 10671562903) (lf 10671562903)) (node (lf 33538661834773) (lf 138554572243056) (lf 33538661834773) (lf 33538661834773)) (lf 5436465223) (lf 68727060930661)) (node (node (lf 4228112407) (lf 3539327) (lf 4228112407) (lf 4228112407)) (lf 103916399648939) (lf 990909030104334484) (lf 13577312605488510795824)) (node (node (lf 56628003266595) (lf 10201735192) (lf 56628003266595) (lf 56628003266595)) (lf 141300197744829) (lf 139103053717709) (lf 140203706269886)))) (node (node (node (node (lf 1204359) (lf 17248952513) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 16107044881) (lf 128104447402121) (lf 128104447402121)) (lf 6644342851) (lf 140202699612319)) (node (node (lf 270353) (lf 3326257) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 16107700336) (lf 11879702695) (lf 11879702695)) (lf 50032947060803) (lf 132506789388489)) (node (node (lf 828750302635278472) (lf 3408231) (lf 828750302635278472) (lf 828750302635278472)) (lf 12819161239) (lf 1712209) (lf 132507057823917)) (node (node (lf 7084274890716363292816) (lf 15301910628) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 52233044189211) (lf 8892402629997261095088))) (node (node (node (lf 319495) (lf 3178761) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 10201382936) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 140752388227232)) (node (node (lf 10403111059) (lf 3211583) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 128657088397396) (lf 106114751783085) (lf 106114751783085)) (lf 1053955576194228418) (lf 61030211084363)) (node (node (lf 120409073868947) (lf 3457393) (lf 120409073868947) (lf 120409073868947)) (lf 12953526441) (lf 5704933395) (lf 62129856897071)) (node (node (lf 15235080355) (lf 11274616839) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401697948) (lf 8191345281055680184474) (lf 17181909176))) (node (node (node (lf 368669) (lf 3227925) (lf 368669) (lf 368669)) (node (lf 4094009387) (lf 136350717116456) (lf 4094009387) (lf 4094009387)) (lf 8412634141899923931268) (lf 15772442819)) (node (node (lf 99516339658901) (lf 3244363) (lf 99516339658901) (lf 99516339658901)) (node (lf 11289668610479358230546) (lf 138553766936676) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 12684861595) (lf 3375485) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 51132995624981) (lf 140203773485263)) (node (node (lf 125906229436579) (lf 1106022) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117023) (lf 16980353243) (lf 2089087))) (node (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 12684992677) (lf 109963645616186) (lf 12684992677) (lf 12684992677)) (lf 44535120453641) (lf 125909316706469)) (node (node (lf 1302679) (lf 3391835) (lf 1302679) (lf 1302679)) (node (lf 11363464596172608782356) (lf 139654889193596) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989323) (lf 68727060930605)) (node (node (lf 12819112095) (lf 10200743941) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 14899888326) (lf 132507192107217)) (node (node (lf 11342766243) (lf 12080783412) (lf 11342766243) (lf 11342766243)) (lf 141300197744817) (lf 69825364451407) (lf 141304359002305)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 16912449553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570650179) (lf 17248805085)) (node (node (lf 1319057) (lf 3391797) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 116561655005256) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 128108474212521)) (node (node (lf 50031738740763) (lf 3359083) (lf 50031738740763) (lf 50031738740763)) (lf 104465954029718) (lf 14027448525) (lf 139104127590573)) (node (node (lf 6644080675) (lf 15704563818) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 12765570287955625001034) (lf 811091))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 138548666662936) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 7181475939)) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 139652204838996) (lf 132504104607919) (lf 132504104607919)) (lf 5436448843) (lf 58830516477995)) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (lf 16711622825) (lf 14698586323) (lf 61030076833871)) (node (node (lf 1351717) (lf 12482723847) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 999919527894007962) (lf 208915598770236))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 7315267629) (lf 12886376500) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 59930162520101)) (node (node (lf 6641530511650192507012) (lf 3359055) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 16643981414) (lf 12148170899) (lf 12148170899)) (lf 14832771277) (lf 68727060930667)) (node (node (lf 14832378013) (lf 3473789) (lf 14832378013) (lf 14832378013)) (lf 33539064487979) (lf 5704818709) (lf 1080995317913600174)) (node (node (lf 125906229502117) (lf 16107233392) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 121510733455517) (lf 210015244501054))) (node (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 12483084346) (lf 1433647) (lf 1433647)) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 2214797321) (lf 3162463) (lf 2214797321) (lf 2214797321)) (lf 103916265447573) (lf 100949364644900102929465414) (lf 110016824881924623630434348)) (node (node (lf 14966579355) (lf 12080021509) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 14899789974) (lf 132507192074417)) (node (node (lf 1384489) (lf 13422362641) (lf 1384489) (lf 1384489)) (lf 106115557105825) (lf 14967070927) (lf 17249067249))))) (node (node (node (node (node (lf 286739) (lf 141304224751809) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 14630920282) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9445602264933595545760) (lf 1826975)) (node (node (lf 1695879) (lf 3244331) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 139650460008506) (lf 3154468903) (lf 3154468903)) (lf 128106595147913) (lf 1062977070777794724)) (node (node (lf 101715631349911) (lf 3375461) (lf 101715631349911) (lf 101715631349911)) (lf 846776247694688404) (lf 13893198023) (lf 139104127639781)) (node (node (lf 106113677910173) (lf 1572997) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860077) (lf 8120770585) (lf 141303419347153))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 17248788689)) (node (node (lf 5570207763) (lf 3277113) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 131954818023496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 1117024664621449416)) (node (node (lf 120407194837147) (lf 3309933) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119897) (lf 132505178579145) (lf 9298226494919463764140)) (node (node (lf 87650737709102135901454371) (lf 16912449541) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472885) (lf 122610379350227) (lf 1859763))) (node (node (node (lf 110512261243017) (lf 3211535) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199746654370) (lf 109962437656616) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747289283) (lf 6913024035)) (node (node (lf 46732801155093) (lf 3162439) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855234388183685070992) (lf 136354072559706) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241787981) (lf 131407546245323)) (node (node (lf 2214830101) (lf 3424633) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 1728659) (lf 69826438291503)) (node (node (lf 55528894308389) (lf 13422878792) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405487) (lf 68725718605901) (lf 141304224653501))) (node (node (node (lf 1679533) (lf 3359011) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 12080431156) (lf 11879686315) (lf 11879686315)) (lf 13893181639) (lf 1603336999258325028)) (node (node (lf 10268893331) (lf 3375445) (lf 10268893331) (lf 10268893331)) (node (lf 12550824083) (lf 138554169589866) (lf 12550824083) (lf 12550824083)) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 4228128799) (lf 3408255) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 120960574963908) (lf 62129722499121)) (node (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 14832803997) (lf 140754603065534)))) (node (node (node (node (lf 1204357) (lf 17249018097) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 1187942) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1597507) (lf 17114587355)) (node (node (lf 927837191354318982) (lf 3211569) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 15302393956) (lf 7449468967) (lf 7449468967)) (lf 1044949476249747592) (lf 1612349146650951718)) (node (node (lf 720660063086346376) (lf 3506533) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819308695) (lf 16040714439) (lf 139104127639725)) (node (node (lf 10805813401) (lf 14630469637) (lf 10805813401) (lf 10805813401)) (lf 11658617006051033448476) (lf 1794139) (lf 132506789224625))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 10994520702001000833058) (lf 116558433779736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 122060556337312)) (node (node (lf 10403094675) (lf 3522875) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 119860995244116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314800843) (lf 1117024664621220008)) (node (node (lf 102815008776339) (lf 3375473) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 1728595) (lf 69826572574827)) (node (node (lf 15235063971) (lf 1187975) (lf 15235063971) (lf 15235063971)) (lf 139100905971869) (lf 121510733373595) (lf 25233924152))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 11275124776) (lf 1417261) (lf 1417261)) (lf 125908377215173) (lf 15772459235)) (node (node (lf 117108257235091) (lf 3375433) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 128658162139236) (lf 3557187603) (lf 3557187603)) (lf 7315628109) (lf 1071986469458690250)) (node (node (lf 85837127663781805736280084) (lf 3539321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184537) (lf 5704933445) (lf 132507192090799)) (node (node (lf 125905424130211) (lf 15301640199) (lf 125905424130211) (lf 125905424130211)) (lf 12953575583) (lf 12839352759550854397980) (lf 1153060608667254972))) (node (node (node (lf 647185) (lf 3227941) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 138550545711156) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 128108474425541)) (node (node (lf 1253527) (lf 3178841) (lf 1253527) (lf 1253527)) (node (lf 29140480991253) (lf 139654083887216) (lf 29140480991253) (lf 29140480991253)) (lf 6376005711) (lf 62129722662989)) (node (node (lf 6375858207) (lf 57349) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 120960574849172) (lf 1657386792661942320)) (node (node (lf 10846892702916925472774) (lf 11274616849) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115691389089) (lf 139103053717661) (lf 141304359002361)))) (node (node (node (node (lf 1335431) (lf 9482770506747171700928) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 16107315312) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 17114587343)) (node (node (lf 401425) (lf 3195187) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 16644571256) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 132506789388457)) (node (node (lf 828750302635262088) (lf 3424615) (lf 828750302635262088) (lf 828750302635262088)) (lf 104465954128038) (lf 62127843434569) (lf 139104396091597)) (node (node (lf 1335331) (lf 835589) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 51133398278219) (lf 9445818464107209818288))) (node (node (node (lf 581639) (lf 3211529) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 128653061865496) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 140752254009504)) (node (node (lf 12013723795) (lf 3277119) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 131955623329876) (lf 132503030849709) (lf 132503030849709)) (lf 1053962173398221003) (lf 61030211084331)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953526425) (lf 6107586627) (lf 69826572574799)) (node (node (lf 12013887651) (lf 11275395112) (lf 12013887651) (lf 12013887651)) (lf 9298023808194401632412) (lf 999920078253867162) (lf 16712007864))) (node (node (node (lf 630813) (lf 3277077) (lf 630813) (lf 630813)) (node (lf 7315234859) (lf 138549740404776) (lf 7315234859) (lf 7315234859)) (lf 8412670170696942895236) (lf 15772442787)) (node (node (lf 117108525703317) (lf 3293515) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482931) (lf 139653278580836) (lf 1482931) (lf 1482931)) (lf 14832738507) (lf 1071985919098699946)) (node (node (lf 14832345243) (lf 3391869) (lf 14832345243) (lf 14832345243)) (lf 34638710399027) (lf 46734814781461) (lf 140203773485231)) (node (node (lf 99517413531813) (lf 15704342535) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 14832853149) (lf 69826438225983))) (node (node (node (lf 647199) (lf 3309863) (lf 647199) (lf 647199)) (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (lf 5436416069) (lf 130307766132933)) (node (node (lf 1253401) (lf 3440987) (lf 1253401) (lf 1253401)) (lf 11363446580124630417428) (lf 7449731147) (lf 68726792429645)) (node (node (lf 14966595743) (lf 10201636888) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 122059885166742) (lf 132507192107185)) (node (node (lf 11745435815) (lf 12482723857) (lf 11745435815) (lf 11745435815)) (lf 106115557171377) (lf 69825364451359) (lf 141304358969585)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 8560081976655523119240) (lf 16912621692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97322144410151951708749891) (lf 14967087265)) (node (node (lf 1450129) (lf 3424565) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 119860189937736) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 136905372803273)) (node (node (lf 50031738707987) (lf 3391851) (lf 50031738707987) (lf 50031738707987)) (lf 104465551376534) (lf 14027448521) (lf 9298240007368016167116)) (node (node (lf 2886000675) (lf 16107044869) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 12765570287955625000986) (lf 811059))) (node (node (node (lf 1630343) (lf 3260685) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 139648178307096) (lf 102816082649251) (lf 102816082649251)) (lf 97926090784102505085681668) (lf 6778806339)) (node (node (lf 1220629) (lf 3424579) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 125358956118106) (lf 106114751766697) (lf 106114751766697)) (lf 5167996997) (lf 13355938164705535475786)) (node (node (lf 2214830107) (lf 3473779) (lf 2214830107) (lf 2214830107)) (lf 16711622809) (lf 14295916739) (lf 61030076833839)) (node (node (lf 29139809902627) (lf 12483354682) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 1810525) (lf 208915598639164))) (node (node (node (lf 1417361) (lf 3244315) (lf 1417361) (lf 1417361)) (node (lf 4094009381) (lf 109963242962996) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 55531981545509)) (node (node (lf 7822122132367603810436) (lf 3457359) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1532083) (lf 16912449638) (lf 1532083) (lf 1532083)) (lf 15906513101) (lf 62129722712141)) (node (node (lf 12684861589) (lf 3506557) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 51132995510293) (lf 1144046262788145326)) (node (node (lf 6641602578041397330052) (lf 16643981319) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866527) (lf 139103053766861) (lf 1720444884026638398))) (node (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 128655343566906) (lf 3288719403) (lf 3288719403)) (lf 128106595147973) (lf 1062977070778040516)) (node (node (lf 84626873552489231146975240) (lf 3318163) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 103915996881045) (lf 14027448523) (lf 132507057873125)) (node (node (lf 12819095703) (lf 12080685108) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 122059885166742) (lf 141303419363537)) (node (node (lf 26940786663461) (lf 13422960712) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728417) (lf 17114587355) (lf 141304358904001))))))
set_option maxRecDepth 524288 in
private def p2462588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x280c66b89fa92731e8c49c883319b3226c48382f70aba199a66bcccb19ab027404d8cd381de0cdc08a4cd1813a026c19083271999333e3988a0e999b27b40778114999716144f64cc9906624e43d14cc78036007432c4cc5838e2e2a661c43308ba1232660c72b0d1132fe50b8cbd8e5e1f6265dc54b026d32ae31e86db195532e619e831a996f2cd43324cb58baa1f32655c72f19561f62659c7230fa132c631e8664995f12d42de4cad8cb21eaa655c963106632a64838664994f1cec3444ca595fe3252651c1ff0ed52bfe57f890a99431cec3454c9f8e561a2a64ec4390cc5326e37187c0993320243e94c978c7a1b9421e8662992b1b8c3de4c938142027c36c86e30f36202c50f4c918c7a2c8e36d8662903b254c40e481f903e10dc5914b1b963601ea647c6c50d82130c24f4c8d818a0bd241cc83900b5322e3ca8a1696032c044a34c898876198a589c2cf1037206c5894c87877a0dfc2044c858dc61eea641c0c705e932063318b0112152f0e2a18bc298ff08a4116859f0b3a046c08f849d092e2c3a468c95111a10ed621184d508b10ece1da8063076531f629e85b6976f202c63d8ba50e2e2eda63dc7cd0f9617bc6054c7985ee0be41908c7786fe1032606c52918192e961d58ba498eb150c29d85f098e70cd418b4c6f98de31c62f4871b0f9131be5de8c6a98db06442f5863098d71f243e585eb174931a659f84b298cf139403485eb0e4d3196270845298c7138422c4c61813a028431a4c5d98b61c6c38e8c5c98bf316c38c871718bb178403483ab0f99316e3e487cb07521782590c17302fe10222f0c5e1164124763e089551066247449c86bf0b361e8a62cc7510a421e6262bc3d10fd131561a68193022930ce1d38302913b30cc44e4c538c0618b2628c94b0f5d2fae0ae84e517d5313e0fa831a989b1ea418c4c4b8c063126233857c987f30fc44e4c478c4a0452622c5e51887113c2b74c4193361b8c4c94c3f905230f64a287ae98770d2c3da4c3986421ed261bc7bb186b2e544aa4c3392b221ea618cb61120d22de03d83c3109624ac45b4c2f8a2a18ca616c1db0d2e1a02615c64f0f5530a632786ff0d0113c627784f0984f0d045e84c2586822ea247ec95111f9213e16c83910601209e03d8827109d308e1c2836498431e9c3684c1f826a16f25f6c54317d930764cb8c111325306e19987b6983310842354c178e2601a2440c3a70f9920c64188880982b1d143ec487d929221f2609cb95120d304601480271715303e227867e981b1c4c3cd4c0b8e2e2faa604c3d1175d301e57f889e980b1cc4601c63b0d11300631d868c97ff18ec398868a979b0f145e64bfd85be0f6c1bb4bfb8f6a0ce44c24bf98542023a5fbc6930f652fd619987b489e313c43ec4345868a1ed25d1cba30f5d2fce4ac889c97e317cc5f7cbdd0fb12fb62fd8578921325644844beb8e3201a242cc90310b12e663d7873117312fa65ee87dc97cf1a7c3d946918e761a425f2c5e317c7112c2b34be19056251a42dc95110b52f7e3ed8bdd92c620cc5edc9430f5d2f6641589470f5d2e7e3528b9e97af1f7427d87da908f01ec091884710bb254c42e4bd585be0e5c1bb4bd38dda2d6a5cbcb970fb92f46162840a979f0e741bb4bcd85be0c625e5c963106624bc3b54bc988a201a25e3c2d706660c6243fc82d10fd2f163d1889b12ca24e25e1c60d095e16f25e0c5fb0b6d2efe2238566977b1c740344bbb91362ee641989630fb12ede2f687c8976b25644ab4bb390261eca5d8c3cb160d2ebe16b832d06312eb629d8bab8c0a15e25c4cb8910fd2ea6162840c974f14f42e885b6914720c44514ba5875201a25d1c94512b2227417b48ed85ae0cbc18d482f905e23b25d0c90d126e23aa5cfc3490f6d2e7631d82f70cce2e6e59288a097331f6c5cbc943172b25944b14b9396c2250a5c8c947129224ca5c7c60f0afd2e362308688971718ec3334b89926e252a5c3c5230c6521d64a08874970b0d8c454c83311512e0e1658b81804e009417b4b7f86721ed25bec69516f7113c2484b798e0e1f2a5bbc94912d12dd63038634919725044654b738c861e8a5b8c44f0d092dbe22e868896db14ec2bd4b33966622725b5c53113152da616b833306352d9e40787b296cb0e9c3e54b6385960e141794b6192ca244a5afc4e100d12d7621d866696b718ec3324b598ff21ed25abc5310f452cfe26b8b3e96ab14ec2bc4b5384fe08ba5a8c6830d02138c38a8068969f1a0c34084e308a52d0e2878b42969b091436b4b4b8c7a1b6c3604b498c7a1b8c35f4b4792aa2d164b2891c96870a940474b418c7a1b1259fc4d90f912cf63d4836f0b6d2cee11a83789673194c3d54b378ea21fc43f24b3592122cce4ac8944966324dc48c4b2f85e62cb60de8684965718643f64b29826a16da593c663164b20b44864b23903a0032586c00d03922c32590c5df00d12c7e1d0870c963b1b4436b827909b201a258dc8471633016c41dc81f10752c5e396868a962b206c0618b1390320032588c65509621b52587c00d161b016c40c895110712c2e03d851b108a2544470470d8e1e1c340344b09895e184c2d94b0785b20e441bb4b05801a01ec40e8953108d2c0e423807a96031eec57fc82b12b52bf63d187af127225944a14afb884a108c3674af981de15ea57bc0d90ad5) (ReplayFast.packedGroup 6 0x18ec3228647001a072c40c895110d937be03383ba9bdb12bc2d94deb895e1b526f4c60d0b652dce0c9863692c7258c3ed493b92b224ec5b9418d831a10326f3c5110a061e626f2c7930a0a1e6a237c46f0ed1378e2a18574924724dc4914de18be618ba6efc047022d37760ec82249bb71a042268724913f252444f491f92b2247a6ecc151080d375e22284309bab11343434dd38a5218ca5f5c7cb17d61f326e8c7030e0a01a26e7c70d0f95373611e8374908b211403d4dcb84da09226e4c6050fd1371e1c687be9b8b03141c682f49b87052c17a484180b623fc4204dc182c218ba6dfc6d90d0936f636e87bc9b7711742ba4db9997a36de61a8d1c9b6b1a6c3db4db3832210226d8c63b1561207640e800c90770abc02d883b111d30866108374918b250446248c392a6230a6d7c6db156936b6057815301c136ae0d581e4836706cc0d883749b53011c08a4da7986a1ef26d2c26906e9368e39d87d89b4309141ba4d9f85b20dd26cec4450cfd366e0ed884e9b3317cc2ba4d9788ca15d26cac60f0fd9340e2a187aa98ab011c62a49139a06244a6c9c4690c0615d26c8c4ad0861363e40a852b0f3136363b587bd1b172ed44984d89889a19fa60bc37d06ea055458e47218e2a305a38fc71f00ce1c82675c0bb19d5231e4a888c69b0f1994335863f087d36162d9827902aa2cfc0344d8382fe060c5aa4d8196660bca6bfc5ef0bda01a26bec5e90bd601a21f6c3fb07da0c5a6bdc06500ce0ec26bcc7af17261a326bbc3050602057c06f4d75879e03ac18c4b4f969e00c43414d7392761e8a6b8c1cf0d0135be0bf857897f300f45fc4d4987b635226b6c75307ba1f9a6b5c617166d35a615d87530f31359e30287e498f714ec63d8d65805a00c42b54d639386023a5abc53b0ad12c9e21d8b2716ad35861ed87e69abf0f8c6aec6190fd12e6e0e38b9b19d1356e31d863d15b121164a88844964f2c9c49f4b9b97360bca6acc423096930c63448c310cc5355e016815f1815355601680310ad9354e0af85689aa30b2c1794ba19742199a6a7c3db063d353636c87ba9a9718ec6894d4985be0c7a474c94911d1242e4a4890a923324644b5434590220d1269bcd49143620a469b48338dda20cc6024d4980ba150c414857901de27b42c285d11405351e4b487da9a8b007405a8cae990f321c3ed46cd8d9a0df26a1c0b9026d350639686889a7f0cd42064d3d85ae1eaa69dc63b0dda3222696c2df0f55245e39586d080bb20a4050809d00ba018448b85f11a5e18d248bc5e5122d342e0e382f696ef117469249478f461f645bb893c922f287c41480a1013a18d44a38a0b0b7e255c50b86ed0f76256c4a489170a7627ec4008a230aea334622e8c05141d2dee50b8957902a27ea4a3c8290142027431a8947144620044fd49479a5a017403085f1143e14ec41480a1013a18d404f807f12e602042df87d51a6e286c5078b7b13ea33443d78945128e25644a4895712d21eec3df89fb0db20dfc40a8a170ebe1cc468e87db14260ef432786cf080612cc00e8423084e15ac2bb810501b92dee2df882914361f5429d80a1013a18d450f89af010215d468588171a7611ac34a8b7a9a7714ec69d4d0b8a76342c69dc42108ca15ac4ff80d90b0e27b2685c973135e0204235844f16f615ac34e80d301b227c401089ed065a0b5c0ea83291a160c0269cc3ed060134de050809d0c6a34d640989fa9a671cac3ed4d31877a0c5a696cd2d1a5f20344fd4d2d90523182695c96b0ede24d649b89349a5320143d94d2785b21eaa607c695181d349629d85749a471b6c6584d218d2a1e6a424c84900f5246649b89190d11347e3fa8c569a3b1b743dd4d1b884e15d268cc01d026a32ba5a3cb470d81345e0de8d1585ee02fc2b54d138dda198a688c5bf0f7d343e1c287be96f7028404d8b7a9a1b1a843d94833922620cc4aa87ba96031ebc3768b009a170dfc684ccdf0f7d341e5b089549a0b1da44b1c9631a0725944974cfd85b20dda416c0d9022d20a63028a23105a287c2f985bf10520c844fd861d013e0274205840d077a0dfc3ee890d986a1efa414c82919fa2432680c7bb17b730d43ec482997b6285c302882d143e288c2f985bf0142027c4a18945106620a44b189570fb21eec39586d90c3a1e5a67fcb010f5d2f6e302882d143e33f450d8a230be616fc30e8bdb19fd337e5ec895a97b7337c1908bda99ff33fc66f895499ff027c04e87bf06fe10344fd4cfd99fa18743da4cfd867227ea67dc0ef067e0452416c5e5105933e639686430d112d3632b8b4c99ef0b7c1ba4cf5877a1f9a679c45d198133b605f8cec99e303bc5b64cef81b227b2676c4330ad533ae66387aa99d3071c5ad4ce787a21f9a416c6051059339621d8cc30f2d338e39587d899c3288c2f98cce9057245c41589690fb1337e4198963199f333c3ec4cd78ebe1b3a661c6d90cc524363d78a1a91cf031c17b482d9446280c2f985bf0c3a17ec503853119ae286c3da87b317ea27d4670882d13e20d443528cdf13d920b65078a0b0c76071c4738a170d3e27fc21d8b5d121a20b44758561018e0cfc4f648e783fa283c505863b0ec61aac39880a101360cfc4f680c70fb2258c4b488331056239c48b856119861a22670c69913fe0cfc2c189ec99bf160c4ff4cdd92d2336e4a4891699af)) (q (ReplayFast.packedGroup 6 0x29546c28e2712d23a4c70a83ab174a2cfc27185bb1d0e15b2713c5db0a7a35544f88d850be629146358c5f1c4e2942749c89f1d230bd405f85689d1f2bb4746c73115bd3a2e1918e2e908f0a2c4234d858f9a1f246c285b69d1314244364e87815e37c2742c53d0bb615a2741c64b103a2c0c1df87430fb53a061928e518596394273fc2f70aaf1e742ab86669cfb14cc29a881a9cf718ec5484e7981de044273bc539104139d60e3863b19d230543338b03099a2c62739c98713f62a4c3e587cd0bde1c32738c6fd00b624a2737cb7f153139b670a87ae9cd728344e98b1a99db14ec6764e69838e33b64848bf30cce33b417b4e678a76399607785789cc725140d3894a9cc3192472fc5371131069e59882cb0c86226429c85371cba1a2c39f8849104208b40df81a69cbb07ac0f48b049cb71cec5f74e598d0619fc13b81de9caf1c443c84e558ace1f4c2288ba49ca703bc18c4e518702070c1794199841e08340cc81f09c9f14e429b811d1609393619c8a889c97234441c4e498a762d5c2b380bf0cee0bd41bf87d29c8f293c4a3c6430e76251a722cae3152a285c4d08c6a9c8726645078a9118d62b62720cacf0c862b3271fcacf0e762b3271ec66516061b9458c4e3b87820efc58d4e398e762b7271bc3250f5d38d64d28a1b18d62b92719c7d90e762b02718c63b15c138be3da8339067e28aa716c33f0f6938ae39d8a669c53047c5874e27997a294a712c8551079388e18e83190546386a635ce1f0bde17b43868c6a917f281c00c8015002e22fa710c2cb11310d3e1a787b49c3f1f243e683ab0e19387644c863b149d386e17081fa9c332cfc21884e309c21f2246ac82111a9385e31d8ac09c2b29141928a5c9c2708dc3694e118c2e186400c4e0f8a0614342474e0d9bf210ac2bd4e0b848a305a704c0db074a0c0a703c3290086083a702c72100d2380e22886849c030a7c15181ba9bff09146e886d09bfb37443674dfb811a142436b8951048d37e601f803b0af532863218ca09b5736ac6fbcae90dc62b5a6facae915de2b846f9c72d0d7d37c60be81369b572ba46378ad69ae7356c371866298df18f433149cb93962b8c3718ad097ab02243af49e98cae279616d87aa93c31de43c186ce93bb14fc32a87aa93b3112c24649d585b61eac0d7830093a30c0c18482db03c1273604d804c93971b743768ace938f269450d8068938729545418a6d13662b4a4dfc56b02c2159a4ddc2dd0a821eaa4dbc0f3063126ce1c286ed12e626be60387bc935b00ec01e831c9313019409b49838d9e2544394497f920606c418b4949835625224b9c1c716c52596182830304ea07824acc53d096212ac2d484550acd254e258843092a31b3c13686d6929309a40ef4941838a2d6a49fc80d18dd00864d08020926f263449b492b930e24aa482c9a91209240e4d2890291ff26b447f48f5933a23d2479c98911e523c64bf88f091bf25dc46f48dd9332237246dc99511b5235e4bd88d691a7260c46948bf932222fa49ec3c517a922ee4b988ba807300ac01c408f805e36aa026c02b009901260158048809700ac0254023812600cc01140198032023a00bc017011d005600a808e80432774010493793960082495c9c3004124164f280209207278401048ff93d2008247ac9d9004123ce4e3802091e326ec01048df9366008246ec9d50041236e4e8802091af26dc01048d3937e008245fc9cd004122ee4d78020810b021401040838106008201fc03f004100f601e8020807300e40104087810e008201dc03b0041016e45d805a912b22ec44a407b91fe01ea006c8ff001922f647f88f0916723fc46b483f925620fa412c92b1049208e495882290432504410486f928221ba42ac94110a90b564a982d4915f254c469488592a62212429c95310a519364a8864c91572544459488392a2220a3d1c9490f45107e4a4841e913325646b9489792b223d2445c959115521964b2886490972594425486b92ca23ca132c8bd04c9213645e884c90d322f4457414f9206053a27ec93709f9134649b84d0834f24dc0d347a3927a1e8a433c93f0f451936482864c89fb237c27e486591ba13f2268c8db09a1107e45f841e85ab225c16a486391320b52132c88b04c9069e43481a6909b21ac0d3484b90ce069a0a7c865029d210e431814e80f7213403d483f909601ea02dc84300b520f641e805a904b20fc02d400d904a0032411c82300192086410800c9af318f45934c318c7630c25f5c09d17d533ae05c8cea9a8b152c6a24d198a96346262fc80b18bd206601388189aeb18ec6bc46918c861a42636c3371ae92f3e16c8bce8a37203463642b1812e0ac2159c0970565032e01280ca855f025c15741cb804e072a0f7c03503dd07c601a81f088c700dc231443f805210fa022c0990a35008e01180449b5b1a643db4dab84d236aa6cdc3411b35306601f8c1898cb00c46324c638062318a235c03f08d5115e0188456809b00e4026452d814214b206ec02d01b9037e01680de81c300b407042c7813e0b1a0cac09d0329012601c8048809700e40254b5384a22d4a5a1c03f1685114e018845281c700b407141fb807a07ea22cc03108b11156018845488b700c422d41e5805e07920f0c02f03c1078e01781e283bf00bc0ef4d59805a36b2436c4d51ab10ed601883b49033) (q (ReplayFast.packedGroup 6 0x34945488ee908ba30145474d17901a2bc45768f5f128a252c4a18b9503ff07fc7464901833e08c20ffc5f3077a07fc7a38a3c83ff1f5c1df83c117e63a04598893512120c9450f89a7135228744f182cb191a2b7c0ff8f2d104e38ec48084bb1f4e2b542fc81a715ce345c2c28aba9a2f113c29d8d17137e01a20ffc5f509e213e4564876f180a1a3c2a18ad503fe3ea417b80c715753eae2e8853d1dd13ea62e88ee89d1f3a3c4b48be11ebe20347368a969d1f1f6475787d9101a3a3a7d3c1c70dde0bdc33280c11d9934ae39c82ab1a553e961c487be9e9f0b847a74fa3870e3e8637a87bc99472ffc3768ca316b50976158825d070e1ef27cfc20d041609641584d2b9a561f6a7cec64703d21a2a7cdc5671f33108c7cbc4d508a93e562278f938a76159a68bc44f1a2e38f27c8c64515c13e3e48f88970b4a1e743624f8d90c222243278b110daa12ac7c481bd05f2030c2aa81230f4601d477bc1a51ded3c2e16585bf0b2a2d5c1b280bf1e153c3e4208889070a0b2c7874f8b870a226c4518b9512c21f6468787bd0e6e172c2e686f51c753cfe581872f1e7d3d1679c87da8d7725545ca8f4485170b2c4aa88a906c60a2c1b2895b113e3e0403d883f1606222443086bb0a6a3b2409181bf1db93e2634086850d32114a603cc071a1d320e1918c829efb301c17a4f0f96c63c3c7be49198e8a118448c8c149f0f113c2b54eff800e029477f82309f0b30642b54f83855a1bd43b54f81804a009c17c4f7f9cce28e20a3c0970edd04fe39c823111122834420405580aa0b2c0a3813f05f23df61b381bf046139ae4cb8e6a9ef73b0c5124f79867e1eda746ce8d0fb53dde46484629eeb0b8c170892a9ee73a343ec4f71864632347288b1896df18e45b74f6f9d5a1f627b6c8c708c537c66f885ba9ed73d345ab4eff85960e0477f4f699d8628f27b3cb571e9a31f27b2c50709693d4e7a985b29ec71bfc33f4f6195ca18f45694d0b817e342a7afce3715e13d762b38ee90866331456946df8a321b7c3b44f5b85c23d6632b87aa9eaf3d342b44b3985c22ce27aac59f098216923a1c7410e853d4e0be85ba9ea30b8c17084b112553d3e0fc83169e9b054c05780dc9e971cc45604d558a7a176c6aa85670ad231f42d980bf02a602bc09b842309aa0bd4045807d06fe12d438687d09b870b2c6e14743838e1d0a7a4ce6714553d1e19b8c4d81de3134732484785960bd41b28363018605ac4234f459e721f627a1c7070fa1370e1c18dc29e832c0c79fc88504613cf6213850708d53cee0df82f6991b0b2c1c18c8c9e731cc45274f3792962cc43474f358e622b72799c3671e63089c3684f2f870e1ef412b83629e5b0f041df8b029e571be44a04f2993ea005400c801711e13c9e24a859c9e4b2ed46874f238b7e2d5a790c9451286222c5ca83650b2a1f72786c88b1e193c7e2e18f149e3b113c78dc53b0ad53c6619b8e529e2f0cfc6d64f1599be343a789cd0f0b7e15a2788c28304193c3e0b48ee09d230b2c7484f0d814a029c1b3889905123bda5c2c2cb070a343c3de84cf170a3c240a2814b06ca3c2e17a889f11593c262e7882511f122760e18e5104ba22741074f0782963c1661f82f491f7133c2e788fb00b630fc7284f03802e235a780c01712052e161658b849c4b38940654d738d6235ca71cce3915c93bfe0e182f89dfb03bc18c8b6d063a0b841718567084200f277dc0bf16ad3be619c8dac9def1ae41184ef593820d3c4d84ef38f5e2862778c44f0d0d3bbe07781129ddb2ae4775c53d0ad13ba622785669dcf35447288ee5837e2c3a771c4490acd3b861658e5105ea2094052886102451aee165895b12aa227c3d188a906ca0d8c0d286bb046201540e1812301860be276dc2cb070a3b7c5eb896912ce227c5da888b1d3a394468783650b963b6c42d88389dbf0b2c1c2883f108a218476f8d0f0f7a172c2e68839170b394412b8b8511353b7e165895b12aa227c4548edb06c93b7606482f89db70b2c74e82f50186048a73dce7b19913b6619287af1daf0c941658385128a250c5da8bf31116343c3de8e811aa23a7417a84cf037e030c2aa8839107a2084664885b110619240918ed584620d9a769ca6b0e62299a768c7cd0f961c742f04ecf915e2c0a40fcecd1992199c168881e9d9b190431f881c9d97209c48085f89d9314cc29a881c9d8f193c3404ec58be63b0e2a18e649d830bdc31e8bc4995333246544ebf85c20b8c47f4ebd806600d41054ebb8126025c107428f982a2b72142c285051e081a75cc9a5143631745694eb78a86399451d4eb586fe1f32759c52f19913ac621d866a9d5f2a54756c73115213aae5498cbd15293aa65478a910d261cc454a4ea795261cbc54a4ea58d321eca751c5431b093a8617b80c71c5d3a7e32b823b0da13a76165838301920bd274dc17708113a6600c801500793a5636084c30d89217642e888504620d9c05281229c7b193c38586849c4f1cec56f4d538c7a1b9436047438c7a1d0c71e4cbf9c4e176c3e6837f0f9214f46aa83551aa63a5474b8e9918ba1c1c3888cbf14253a6629e85db1aaa282c6358c5f159e32f45684e97838e30fc6a84e958a7a176c6aa8a1b1c6a317c65e8aea9aa7176c3e687c904f214f46a983b09d0f071c3354e278bb61f341bf87c90a7a3554165835513e2) (ReplayFast.packedGroup 6 0x24d4165899d0e5e1f6c1e08f35028e3dcc36f8fb91f4e175462e87cd131a3ec41bf8c8312ed051e04c81469f7317d419287af12862e5475a894517e60b2c5c0858113922c0c7d88f71145d3e9e2c08aae9ee72a747d8858514593cd62a68b150be63184655499d8be626740178ebd954a160455a499d8bca267404e80a10c652676017899d19553ad61df8e558e721f6a655ce550a362ef638d8bbc995310ec64849c79d76071c50447cf945e1af60c98337080d170636c87ce84cb32a4554826515a6071c65589cd19520da4554826515a6071c50c89df134638d455c8f3512d2242c44f8fc513322d721b4c3231f6228ea132ca1b134a3efc5728cbd12da099450d89a51f7e2b943978cbd12d624d436f8c5d158e0b2c4b38e61112e222c4b48a1913be268c75e89c7157214c43d1864b1d6a170441c8e3b0d7a206c08f8368938f286c4d285e5128e395436c871b0e3a1da44e385151ebf056431b4ebd9436269462e8ac71f7e2b9450c89df1346145c24d87690db2395455c85310b82192c3d14e558bca14ec72a4eb585960e0c08d83670d7a1692654c9cd064a1ebc4a2894b128624245f9887f172a1f743ec87310e6e32a44e68829005e3ad475cc54d162a31aa75ace81064a0b2c5c08e8d1d3a2b340e38fa71f8a3aec71d8fb113613a365588fa71f6228ba017cfbf0c9e1c1c01780310d0932a619287af12862e5465e8aa51f62161c51b48299052318258ac02d006226342f2856e9053027405088290c6d26862c08ab6933318fc3208b14928f17945ab41ff95d62a9c4e68fb10b0e28e20d3c1a715323eb47468fb8834f345c16589470be626840d389a514362bc428d81ff15a6071c5f48ac713322ae42988ea315ca18f436d8ca89333179471a8fc30c5a1cbc36d89090a2a24c43b441ff8a36286c4d2893e834f0c943d789451296250c5ca81ff064a1ebc4a28bf31d020b2c5c0894b10fe242423681a71d3a266475a81c71f8a3aec17b8b19018e155c41b8899004618fc320820b006a2c5275ac3250f5e25140d382cb0be62654505851b17d22afc29888991c823a8e70f8dcf075235f25f4c5d51d45266619287af128a069c16585f306aa3ad429888990c7231845f4802f00621a1438389990c8626725f4c5f317d13ad675a8c6117d13ad628d800f132217542a18fc70b6e062c09b4be98a3624fa0d3c3250f5e252c4a289090be6069c0e38e9706fe281c501898d0a36373c6918ab4940f17943e641a797d20b2c5f98b810be60d5455889cf1412281c7228acd0bea17dc0d34be985962fcc5c085f306aa2fa42fa85f71f52280c4c68fbf156a280455989c9034d355639787da998b3ad474b4a078bca35543168991140e14945d287cc97d32fa4501898d18ba2aba5f4cd550a362644503893e934317cc5758aed064a30f4192899f13b611b4165890917e63a045f48ab713422b440e382f70f5e031c2ab80c31296250c40f887f106e223c0118c79841e082c14082b09343146c4d08a17127d2fa62f28fa91f262b442198cc515b5251e68b8be9128e3d7c4a18b951ee5251e23682cb1d723af44d28a1b1476064c79a896912d6242c43e889f126a3f0c55c8fc7158e14c43d18c791f7e251c5724fc78baa17ec31846e1808a016c47245c18b4a167408f811b0b822c3a132c38103860ab411486e104c931e651d81931432277c50d89a513460b2c56981c70c7e18ec3208fc5162a0c8476e8fc7163220e441b887311c6206c01180c318f20be4154837f0412101c0f883bd00f201146954fc7849e0ab43788d7d0ee2145431b4edd85960e0c76e4b158596394474e82f7162a20e27e2c43d0dde3a1a79acf350fb13af616583250f5e25144a5894312122fcc43f8b9517021f743ec8cbd0e621cdc7218ab31f8a2b340e38ebb05ee155c0618ebd103e3cb27e2c999141e2b647dfcb791f1f0eac49f4eb985960c8c7df8f8f0fba25a4485889f1f862ae40638c8305ee0dfc0e38ad31d722de45638ae50a62251a7c7cfbf1432277c4d1832305963cd43ec896912ce242c44f88971ca232347e18ab9018e320c17b837f06b60d640e38ad31d722de45638ae50a623e3c2cf84c1093638ea7e1c5e51f523e4c71a8ad3086632424a3c94715b93efe19182cb0f5e25144a5894312122fcc43f8b950fba1f6465e87310e6e390c7d38fbf1f8316145584fbf9566320c1bf8b7915b13e9e1918c8d05962e0472881c71d760bdc06389c91e5a3e9c71d4e45959e26545058c6a97d32bac576832517d2268450b83bd1c8a28e40c98337080e0ea45d28d7d0a4a18da722cfbd17e639127dec32518793916192890917de0c946468e51078239147dbc585156d391650a899f13b63ea4722874315a13ebe0c584089a2f345c7db8ead9f5a3ee454a8fbd152e1ebc4a5894316622e5475685f3077a1f5c7d78a2a9f7b2a5c7ddc58715113ee67d68a95152e1ebc4a18b951edd3ede4e6880d1f6b2bc455585871f6728f47d8c19319a53a3e29e85d10b6618bc25784ab0a59345e7478d17102e3a347d6c325152d3a3654a8e8d1f5a17cc1de87d7152e28ac19287af12962cc47d7ce6501de1ea418f857d03ce11743478a909d1b3a3454a4fad9f5a1ebc54b4fad92862e54756cead0fb53ea62f28f949d1b0c8c2f98a970f5e252c5988e8d0b0a2a2a746c5e50a76)))) (q (q (ReplayFast.packedGroup 6 0x2e144e1889b152e0bd464180bf1a55270e1c282cb11522e541b28eb517ae05ac76f45cf96e204fc2f983bd0b9e0c841918c4d147523e637687688b9f2dc409f8a1913be268c1c282cb06aa270c2e7889b114622a44b08d0f0f7a3e8c37986dd11f22b1c2fa8fc891f32b942df8a97077e28644d289a30be623e42e688391106150c5f685750b6616dc0798427023200ec1b38197046123e655c8eed18fa3eac7a681931d1d173e09f8a970fae28644ef85f3070a0b2c17a80bf0b9e257449a8eb70bea3cb447c8a191346399c29d8a3b0ad63dc422786f3155214643b44eb785960bd405f8a97158e393447ccab9190634aa2e7ce511432277c4d185f3070a0b2c68787bd1b861bcc4128e3b11f217d42e78ac719063ada09fc38505960c943d789451296250c5da8bf3111624d45ca8d0f0f7a3e8c7c082f31d6a370c37986dd037e3b541b187db0e6204fa76acdc305960e147c087d7028e20e478788830b2a3b5279cc3630d6e1f6a76bc945176a343c1c287bd099e2fcc1928dc307820efc71d85f51dae23ea5b8cb7115d53cce16583851e27156c17a4b71864a30fc54a8325070a0b2c17a80bf16e22adc6418fb496e30c94165838505ea02fc74b8ad10be63dfc29d856b089e161c5534199834e2dc47d68a951e662a5c4fc87af12862e543ee81990fb134ae7b98a3a96e3069c1c282cb1e723c4c3ee896912ce21f444f8be1176a222c68787bd1f460d8c1b286d90de61bb436e8d2b064a0c8c50d8ad315ca28ec1b4864f032603bc0268e7917da02fc56382f90b8606f45b88ab89a57051416583851f022d8c17a87af037e286458c8839104a238c4418857046201d403c82ab1a560a1c7708045041a170c0218fb89e270ef47898321064a0c8c4d28a1b14760da4077804d06320c743d482e105c615ec232803c9e270efc1c282cb1e662e0417a8e51017e3c4c4b4896717c22ed444587af1a1e1ef450c85bf1b861bcc36e8f0f0b862d5c55c4f1385960e1479982f5017e0efc1e087d9197a1cc47e68a191f7e1ebc7e189450a762ed47894fcd8e622b740ccc7370e6239441658b81077e0e143d7894512962ed443f8d0f0f7a370c3798765107a38ec019c875006606627e5c5cd0b9638ea7e4c5c70b9238ea7e1ca191e3e28027dfcb63037e394450c8fbf0f5e07c44a2887305960e1417a8bb51116343c6e1885c9e670e1416583551136228c4548b9512c2253c3ee87d9197a343c3de8fa30f5e1cac39b8ae50db21bcc4d189df1432270c3278e3b028a3cca7dfc093012e28643d78b8904193ee608f811b01953ce657583251e722adc61f8325070a0b2c17a8c83017e3ed651c8f73832639e619b8e789e730c94685c385059614ec79c82f5017e342c2b44f39864a30fa73dc56f1a1716fc78a41a7834e342c73d8a569d43064c3184e7b9a46291270fc8050bca15bc31b86310a06136c3d984890a59348e4028b7e9a17069c69185c1153220142f982cb06aa3ce461c8d0b11362a347508a8f1c3e2a2c2988e7a9c3f20142f2894716aa387c08086309d4320142f987b30d3238b47178a891c8a387e40285e5128e2d5431880ad02b20372685c8051c3e342c54582cb151e071c7504d0b85962a3c68589469c3f201470f8a8b0f661a6454485831c5d387e16588051c3e1eca7b7c64511313ce62ea86310f921f340ad827907613ab623f842108a93a8e5818f2d1a55393629e85d10ad1387670e8cb51585387663587cd0baa2642691c1a71a462a644028e1d1c5d39262f587cc9c3b2a5470e8a8f038e201416583231ede25a4485889f1956354417b837f018e39cc5454e478c6218dc281852c9c3b2014752865b1c3a25a444f82cb0f661ed41908e2f1c9a387c722c5831515387e2f28e489c3b1f6475487b29a4717040d34cab838e348a585c02f0e0e34dc3e449998fb232f43988ad88b83204c5bf41a7834e29140d385c114aa291c4e68fb10b0e28922e0c1a714ae20345298a55136a25ec4f889ef059611b42e085f30a362fa452585f50bee26645268cab149214c47518a510e5e18f436d8899199224c44b389070ed23ad464b8b0a9a2f23840224cab901a179431881931c89266628d897b13e224fa2e0ca53059617045248999149a1704524880d1e721f644b4896717c21ebc1938a2503263f1c52585311c3931ae70f85eb1d45304e30386031d312666406897b13e23efc62e8a51149614c472345c1901a25ec4f885e51f523e4c6358a4d08662944132cc9103ff304c65e41a7834e3ab40d389cd1a2e07fc7da89cd04ca17cc2e089a514362aa44cc8cab15713a36592886699573ec42c18a3a9333179429d8cab0a3618c431689470ace064c06e84db003a115236fc9350ed117062f989cd064a1ebc4a18b950dbe170439787db13323ec47228aa10b022ac2722c53b0a36251c2bc899d81e603724ccc3250f5e251448f8e9706b22d2a2e0c3250f5e252c43f86df138e250c5ca894517e624244ce89991c8a1f6c2c08e8d0bea0c943d78943172a1f6c4a28bf3133a252c43f893512122ac47468aaf1d2e13c42ea837f0b821da2722c7311c893cd60198035139e071c1054e45933a33162c08ab293330b2c5f98b81121227145508a9d038e3f1417b8557133222624cec3250bca331472246df8be6318419287af12862e544a28bf31296) (q (ReplayFast.packedGroup 6 0x17cc1de8a5300660c841938c4d14490a2e36f895c806717cc52283bd070a0b2c019828b12b6227c17a80c71e8e2892145c5f31a1e170c5258ec3027f1614512403399be26d44bc89ef070a343c3de8fa30de600cc27e405594aa294c02a8327027e1aec5128d0f0b86292c104c5fb1d8506760ce81ca827f294c35d8a4914aa294c02a8327144a0c841de897b1a1e16fc03bc53b1df9015666f89b512f227bc1c28d0f0f7a3e8c5f786f30e6e38ec019c7af1666370a002c1a7027e00cc1b480550eca106c0028321064601dc3d683850596173c20a895b12ba255443e893511522e541b183651d6a1f6c5eb816b0e5e1cc41458b03108a2124298888511de21d43d181a5046207c40e186f5055a162c10484790ee1105600285cf064617cc2ca858880ef10542c68076882b26140a0897480ef145c1c282cb029e259c75a87db17ae01dc0e386ed0f7a256c4aa890b113e22a433282f906c60d940d2863f02d60294582407780ee21720a7c38505962ed44458d0f0f7a3e8c2ca83650de60514784407782823aa43db4005882a053c3b28385059601dc268814f0eca001444d8518800b343c2e68fa30b96210444483850f7a1b742e182cb11522e544e183631d6a00141184519829e3ccc687407780ee01cc03c85f51db5053e3b2814f082b28343988963028d053e1c282cb029e1054268c95b12aa227c4548b9516c639441b183651d6a1f6c0df816b0e5e08c444485cf00f510561c28d0f170a165478589c8829f17d45eb8c351709015601987d706d20e14165841510d2256c4ae89551216227c49a8b951f0201540e386ed1dba051c7e28f830ed23a1c58c84f10876238c022405585960e14434895b113e3e044aa8b951152257449a895f12da0c8c1df87ad0b9e106c42e85190de61bd436e84d10ece17d47968e3b110a032402a811b029d1d9e4b683230be6162642e87671d862a32268c5f30b7e170c2c484d08a330b2c1c2889f1f020c8c3eb83bf07821da42788f2d108a23bc28c8d8d1f06081476e8b1890d30e143de86ed10d125b63eb83bf0f5a0e1416589b30eca173c20d886912b625744aa889f126a22a45ca8c831d3a39444b687690de61b7471d85f51e1d25b61df83c109e2211471d88ef0a3314642c548698be60e1468787bd0b7e170c36e85c109a32a3c5498a8d0c9e150c3d58f510b65105601984d1082916364fc814113d5134619185f309a219322c4c8131d41105601983bf07820da42f987ad070a0b2c3b285cf083619342c6895b12ba227c49a8b6305ea06fc05f8e4d10d222f42fa8f2d108a23bc2688f710de61052268c7671e911056060881d092a14dc3d18589082a146426848bd8b822a32434ce510fae370c27e86f3098e1da22c6c64d0836173c3b285f3070a343c3de8fa30b7e1bcc27e813d0b1921765158767902638ba326c5c1151516365ab8b55015a399c06e44fd9e1217d471d4499915a25a479c4141902638b2019c38505960da401987dd12d2259c4b5889f19b62ed444589351f02343c3de8fa306c60d9437986ed0dba051420d882510822c6441c849910c2222447185cf0282170c27e858d046239f403a8739050e1e8c09180090c9a1a3c75184730089163644f81bf034a0be42aa87a289fb01dc03c8eff024505062e78145083620e466d82cb02823c243988f9d09f9126644f82cb070a0bd45b181bf028a3e0443e882510822c6442b888911c608c403a80790e720aac1438ee10b863ee43b7820d00860112019c369093225545ca87d90e62050401945179382204c77a449980660efc1c282cb1a1e1ef47d186f30dba173c3b2841b093217247e4884110721cdc44487d9028225a44b38cdb11163e74118836709fb047c2cc881b0c8a1e8a24cc3850f7a106c3b285cf0dba1bcc7d18d0f00660efc1e084990b9a3f2c7c588251082218444487370fb225ac49a8967111625a466d82cb02823e7411883670246030c17c8201040a1a3c276876e8933106c3b285cf05963c240a5814502821cc43ec896912ce227c66d888b05f23e741b384991e81050619181411c5d126610281bf06461eb416587370fb2259c4b5888b126a0d9c3b782310a2e222445e858c8283204c5484033877e0f041c282cb0b9e1d9420d803312b6255444f88a910d62e545b182f51ca21f6465e81bf0e6e2c0c442823106ce05040528b1910ba20742e38e4f1e4d106e2e089f880670e143de86dd0de6343c7d187650b9e0efc16580331c76209441e88410e6e215c43a88890fb225a44b3896b10fa227c4458b6305ea3c3c0df8f0d0b862084065853709321e8c20d864509fa07c43b380f904191d962e089848b9f17044e04033877e0f041658dc3028a228444d887f11522e541b387d90e621cdc3b285cf04622224443803300f5173e0df819f040d0da62e08a948333101c14a8271058d04fe0d3819916e204fc50d85f30b9e0c841918fad14760da46268e6501de01341e783cd0a8e15142be890308ce005a2e7c5cf16e204fc50c89df13460e141658d2b0bea17dc2ca895b12aa227c4548b9516c639441b18eb50fb606fc79f45958bee17d41c282cb1a1e3e8c2ca85c70b920d9458c8869160625b475a4d2b96e204fc50c89df13460e141658ac71a56256c4aa889f13860bd455c80bf1c9934ae5b8813f1432277c4d183850596) (ReplayFast.packedGroup 6 0x15ec3b3c50d18311b7e3d78aa8855b2054414852b0d2a123c31b879b0f221b7c287818b057a0b0c00b81de812300cc40a882901ee01241918055070a0ef41658b631f020bd40de81bf017e03040488765055a1d9c2b4856b0bce178c03482c30812187c31487971a4a143c60c47678a761d92156c81510521c842f382ac8ecb2ae43a1c5871539024640a882907820ef429586950b12123c50089c90dbe1b6437f8721055a02443de8ab50bae06442df895b12aa2abc31a87a310d62e542f986490b3a1f6427b8e828dbf1e6c3c88681057a143c326c64f0ec102464e48a01102a20a41de86d90dfe1c8415687bd156a175c0c88955155e18d45ca85370be620743ec87411e590156019802f00aa203c73740558dbe024402a837f101e0b2c58a864d0e862a4471787b306461a4c5478b9b0db21f223a1c80f10522eda048c0910dbf203c1658369152238bc3d98323018e1a4c34f8a8f1512071c21d8b9c86d3203c5bf409186d2193202ec5f50fb101562f285e90baa01744c68ba5151500be1de8033059600bc02a89a514362bc454b880901220dfc5d285e90a521c5c31686370be60ff40c9879714761cac5dd8c828123202435e8a3b018e0c8c50d89a518be31ac5638ae50a62024456981c71d8101561de835500aa161436f8a1f153228f440a804d83260cdc20582710772058c0af8637022e14ac02646df864a0dfc2c28e970e8620244148a8f132a28cc1d486df032635f43a4c5290c6d1d0e404882905960c942c283550e22173c2f485d502c61b7c54683b10a6209ac13a87af128a11e444c8a930c7238f436a86d10a16108c63446df974a1b0e015802d12ee1aee0c98337022d173e388855790121f2202ac325077a015474b85850d8620240488519951e1af451944799132190c5484055877a01542c286c2855b2054156872080ab1d8c1df838108f20152156c191055911e619282cb0cb6071c3d789451296250c4848bf310fe2e0417b8f350186155c40f889910e6223c320863b08f10156404882900aa17cc0488a8f132a146c60587ca86b71614519409190121c443e54055864a1ebc404835b077a251444b87cd0b7e175403b8abf0e22015203bc5310b3d015654689910d7500be019802f134a286c5788ab9176e2a5a017c033064a015403b8abb01223a5c0178ab08a2f14a4316409195760c941c1838106b200bc55887af128a247c4048a8b131a280c4c589c914021f5c62f8c6b155e2ad42fa8d531c7500be4048a8b131a280c4c589c914020c941e0802f18ba2ad455785f50f5e398c5594077864a01dc74b86df15aa1ebc2f98325059625145f982f5017e14ec733856b147a113c2ca4077864a0ef4165837f0a2e146403b81c70f5e25144a58bf310fe0bdc75d83690d8603041658bf305ee02fc7268ac90bea3cb47668cec80ef0dfc1b48a1f15aa173c3614055806601544b88091143a28045db89f880ab0c941de803300aa3a5c03b8abb140626345458ab10e223e3c35dc8090fa635f416184090c521e5c3958bee80ef0c9474b83bd00660d5435d86df13522a6440a8743147a064c19b840b04e20ee42f380768e870c9474b8ad5143e173e07b85ce8dbf20242f28b1510521f245db8711151d1aee1de86bb06d21b0e54c8a3d102a1af235dc0f7064a3a5c1b48a1f15aa173e02485890b2b161c555458d85861e5a2c4c52b16f9015619282cb06fe145c28c8bd900a914661928c3f1701145e4f189c906d3202450342ad88121e2431b4055864a1ebc1de837f055a145c4b487d911ee0d6c1c08383064a0b2c4a28bf300aa0da47968e3b10a63d5429c853701963cec40e43698e8a1d042c64055928a24241de837f055a145c4b487d907020e0c19283c10b2a01541b487430b12389a1b4c3bf0782209c49687d907020e0c1bf83250ec61d2473a83688a2f2aec5178a8b10121af21b4c5170a3211b41b489cd1f662a62156c325055a1eba28cc51700aa1462156c9690fb2248447b835906b60e041c183bf07821d8c1658943055a173c7968e3b104e24b47aa879d0a7214dc40e81bf109639743a484970d86133c2d045cf92d216563ec87450e822acc2c6cadf1012390a156c37f0a2e0ab428b8055128a2fcc1bf832505960bdc0e385870a3314642c4c8090fa632fc3888abe8a332b2456a8fab15550ab605f82ac8a2f2aec501898d155e2024268c5fb17d111e60f882b1040d0da640488291c3a39ca156c0551c9a2b240d3c8090f9901562f285d1159100ce0d3800514a600cc02a82ad14aa3d142a6897913de0e14165896912ce227c5da888b1a1e1ef47d1836306ca170c2e585cd0db21bb436e8227149620944208a4d1f1a2942156c055136a27bc1c282cb055a0da44ad8955113e2f844548b9506c60d9475a87db17ae05ac3978b03110a1ebc0d28e15064e0be45128415817e3dca1b4c5f3136a25e44f783850596343c7d185950b9617345258b1906d2227c78983271ef50da6456896906ca3ad45eb816b16050ab602a87dd12d2259c5f08bb51a1e170c52587af029f0c9c1048a2480ab26d44bc89ef00aa053c4b38f44834b066c129823080ab25e44f7838505961f744b48967113e2ed44458d0f0f7a3e8c1b18365028a1bcc3768f09104a21042cc885710e21e8c0d281cb16c60be407d8fb8806729142e08a5500aa))) (q (ReplayFast.packedGroup 6 0x2d7e5af8b7f130d2d7e409898696672ccc01049af935e0bd2599c46f11b92c5e21e8437161d2c566648954961b14242dd4a9d839232c24e1c70b0e1201a24d9c0d9060526a61d683af00d126963e587c9075a0ebc5af499592b61ef24c8c6ff0f2125ee295848e92ef055c1bd4971838e29624b6c37704d60df24b1c76912c32e443d7495f82e218ba143c287033e08ba4acc1db0d01253e3d580b105ca00fa496c63d1d1a32aa48cc90b113e244e33289018f3e0bca47dc53d1c9a17447a685b712b216ea44ec5e50f921f3413c889d00d2137c316863707f205de0bb8194913b056c0af8e1e90e70f6c1ba48699d1a198a419c1db0e161c24180830502be01a23e7c1c116191d960f38d3089fb0e2c24ac6f90f7911de32082cd113111be376863b0e6213f42378689186220cc48a8cdb0052132c4848bb512662d6c3de81470ed2053412f805b09e2239423b804488df1cc427e87d90c761bb423784f9092a24cc498890b176a198c3dd84111eee132c4618559087d1af619983168b1300dc2c444958e6213f43ec84f908de00dc3ed849502de18ec37681470ed2211441388e1119a1af43318b2512ba1eec36fc4c700891af627c841108c513f6398863b0dda25a44b3896b1216336c5da893516b6198c6088bff19461eec3de81470ed6097c2658281029a20ea237c7310c761bb427e87d912d225ac485893508de198a27ec73109fa1cc437686bd08e61da235ec0370e6218ec3768933126224bc4858bb5172a2d6c3318c110f761ef43ed825f0872053424a858996320ab227ec63b0dda051c499893112162ed43318d3b0f7610cc50085bf1f25125639886ed051a0a0c5ff89130ed5107e4008dc8855b13e4147c16f1605097606082cf05e901562b4856b02c62f22026c643162d00c62258f92805b005c00c803a805700ac019835500aa1ee401683b3102a20a41c283bd0062013427e403180560154019825d0ec900ae019835500aa1ee401683b3102a20a41de80310056013451d402b806200cc1aa80550f7200b41d98815077a00ac15689cd0b020a3c51642ad864a0d543dc8873076500ae192803100660d5402a87b9005a0ecc40a83bd0056273468583b3145e0a3e19b81930816045c138815f077100ae01983550f720ecc40a8829070a0b2c295886912b6227c5b182f5037a02fc0158a2f066e064c205863704e2058c1dc402b8d2a1624227802b0ade1a1c2f38720806300cc1aa80550f7200b41d9881510520e1416580f700920a3c2c28c831146258401886b2851f00cc1aa80550f7200b41d98815105203dc0248323070a0b2c14789a313be286455c858915520ab44ad8955113e2e546468b631ca20bd40df80bf01823934563853b0ad610cc56e85191e5a38ec40e8537092a117c322841e8a3317d460a42ad86aa1ee41d98815105203dc0248ab90b120ab2147c32301ee0d5402a87b9005a0ecc1478587153a0ab44ad8be10dbd0ab629d8d0f0b7e15a42b3815f01ba02b43eb8578851f00cc40a882901ee01241918cdf00630e140198d0f0f7a16fc36c82ac805b00b402a8385077a00cc018825d051e043435e428f951e205428c425d870a0efc3b182cb0b0a320c4d189df14322a5c569889b1146097440a8b9512c214ac68787bd0b7e172c2e686f90c5a38ec2f9828e806300b41de80330f9e00c435eca97102a1af2018c3bd006622742c08a89102a00c244ec32500aa0efc1e0889d1e3e26144e089f91db12276192805510e7337c434c033102a20a429583851a1e1ef42df86d90c6e064c02482ac8f9f00b402a838500660b2c07b85851906286c54b88a30092258468787bd0b7e1b6415686b38b062aa227eca3b146604361928e96805b01541c283bd00661d8c0168fad130e27ec4fc89c1152e2a2c4c28e97151e1acc515810d15121ebc4a28943176a2fcc5ca8d0f0f7a39446e188fb1f9213f476b89191521043634a8589089e04342df85e71a1e1c844ad8687113e06f45b1410d889e3ba42b787a9021a040c18c46b3870a3a5c5478a8b13f603dc02485891f7500b6019881500aa0e141de802d0eca14643598e970d791d960198055070a0efc3b1832310d21d943e7825d86460e1416588a11136228c43f88a912c2253c68787bd099e1ebc4d18a1915522b4c02181c7192a1be4105820f04ba223444788831632051448083668f9f0c8c4b98ad30b0e2a823b2c7650f9e16fc4ad8d0e90d32ae474b8ab08f9f0c8c44f8be112e61ebc569476586461d9445088a3164a253c3d78add0a763d723b2c3230b2100b6019881500aa0ef401687cf0d661af43d78945176a2fcc68785bf0b211af635e8a3a8d670c841928407032628ea2c8c2cb070a024677d82f480631af4516402d80aa0c8c048802d0062269473d898c812300cc40a882901ee012402a83850122228c4b08d0f0f7a16fc36c82ad0eca00cc40a882901ee012402a80911146258468785bf070a1ef436c82ad129e226c19182cb0b22332436f853b0ad23d345e08043070a228c4b087bd1a1e226c5ca83230cb61d8c2c389a313be286456385c9113a13f6267884109fa249c3ec86b30df5164602a88a312c2343c2df83850f7a253c44d8b95064603dc29785691e9a1ebc36f8add1346277c50c8043113a2f045638591182a3f2242ec5230c59207e2918c528faf) (q (ReplayFast.packedGroup 6 0xc140568d76917734dc050809d0c5d084e215846a80bf34dc3d28c8b084a15a44fa8657117602b402f8b6c813f0c7c109831880bf3184505808100fe01f43d28d370ad2322c21289f50cae22ec0698f290c7234d450d8a0f0866033c4f683270f5e25144848667038e27c402f81e500c23fac04f809b08ba11fc6ba81e7043d27d6509806118c2322c7f584331416028404d89f5091e11745078c93142e1cb436d8c3099273184505806119163fac050809b091e283c22e84330c72338448a89090cc6324c4fd4ce184ca287c31c80a1013e329c3448a230e561fc43cc49f594261e946308d370ad201846458feb084a10cc69a8a1b08fe2db405688bb035e06d467086a313e233b4592894b0f5e0c941948cef13e933b6645843318c2282c1328a1f1a6e18e433186d90aad33866308a0b1a6a286c04f809b142e1aa46768f8c991734dc3d2856698c3322c4b48265143e193c6a08ffd142e34dc3278a1304ca287c63087f31446378465e4c6198c23fa46704ffd8142027c03f80810e221e543cd87f10ec1350664589690cda099450f80a1013a34dc66687c90d2a285c31787f319c1322e507864f142618e4050809b19b6322c3378d37199a1a542468a1708ba3502645ccdb141e193c50986390142027c04d8d37199a1244247867308ba1a24395872d1915099669b82649ff704d41bd426581420274132862e999f1b8c33249578f4e0cd418c426584ca255c50b4ccd93fe34d450d87a500c216042c38a0313da159c2b480cf084a3fac32988ba92af255c414426584ca27fc69a8a1b0c0a288c2f9809d0136333c4b48be10f5e161c1908ccc84cb3fec5098605144617cc3d2807f00fa02042fd8829117e3ff42b38ee90866282c1328b7a9ffb20a45098a030b8627ec40a8db9142d3fee3028a23013a193c5078a0b08de285c7d089fa99031bb46404ff9976a3fde2e187ba9feb0dfc17d4ff3941e20143fc8a1f08de288a668cde119a22cc44b58cce9fe3109422c4cd18142026c668848c9bc3028404e8de09a6b34d44144fef826a16ea7f6c46f141d3fae21284549f0310947c04fe98c0a318279dc2cd1e753f9e06c8568960f0f147f28153160d3f9619683029fc70b143c94fe187561c326cfc39d1b3d3f7e36d86be9f2f2bec7cb46c38d860c6a7eec16118ca3f6e00e80de9fb3091436a4fd1860a0c040af8fd09faf0b641808fd587320e6c0344fd385b6194c18283010d021a0c0af84e31fa309e40344e55850639527e7c7bb0f7e1bcc1c488389f9b194c3424fcb89ca058c0344e778a6e39da7e2c151026d3f0e7e185eb1afa302c1cf87ca9f871f343e483a118153efe38683af0f992406485889f1202199a7dcc52b0c59327637b8c9c9f6b0e141c583c3115620e27d9c3d50fd13eb616d82dd1e893e8629588150c6d19ae01480270cd525d64ba89eb10813e3e02d89290df53e363d78b3519212c3629e8b0d18f93e2e0af80dc934b0c140598d76801f003c4d249a9801e26a2609c00f182500b6007802c977b003c5de49c3801e270a6e7c00f1b9d134600784d09067003c4194055801e01524a7c00f129d2276007889c9b0b003c6c24ed1801e3b4277ec00f1df9316e0078c5a9d33003c74c4e05801e38126ffc00f1bfd382e0078e0a810b003c0424dfd801e37f2041c00f010500ee007803a935b003c4d64087801e021a01ec00f007900fe007803e9c1b003c7064beb801e2faa6bfc00f1afd1c8600787209afb003c6be4c17801e305a6e8c00f1ba135de0078d7698cf003c6334c0b801e302a5dbc00f176d31760078c5c927f003c49f4ba5801e2e9262fc00f18bd178600785e096a3003c5a84069801e01a258ec00f16391c36007870c963f003c58f4f8382c6055c1bc4f8189c611527bdc4d509653dc60aa81369ebb17942ab4f5584d2091a7a8c7190f9536066c087ae851f13bc1474f4986420c727a3c7f30f993d163d48df9801e37e2635c00f18d53d063f987c88f9f10f421b87ce9e7f07ac142868a98d720346354d4f801e00f401d82c90596353c4694b5f83820b3417b46c3931a0c62009c0f5063100461e8841e801f004c008800f16be1b0c4814f398d422d9a603cc0716c53cd63f887e69e671dd43194f2785962e6a78fc5f70fb93c4e1c680c505f53c3e23780209e1b1cec3ed463f886a18fc3334f0b8fe21fa277fc73b11b93bee322864710413bd62d985110d9d3b963aa86130fd93b8639888dc9dbf1fb43bc87e89dbb0cdc6b2c0ef1799263615081fa930f0cdc0c984028d87261c6b2898d0b0a1b0a76dc18b0c5d3b662e187be9daf0f741ba4ed584860df2766c86f03953b0627c86889d6f090c1ee837c9d53070c7724ea38ba215b2688c37f1a213a5e27880449d1f1bdc7438e8d89961eea741c29b049139ee1c58fa09ceb1b6467f4e738a7a15b26b2c53b1ac939be2e587ba908f211c78443e7860a0f9c18344138826127a731c6d90f85394641288b1071d390e3448e1f9662314270ec39706e934ae3b484730d11342e1c8837499db0c8410d4cbf85320b1a65bc7f30fc9328e3d4857898d317fc3f44c53901a1f325ffc1f7079a0c725f4c2430da12f662a988988abf157c17b4bc9864a071c31e8665120e244466488a30aa20bda5ddc1c7173b32dc3d74b858c7e190440d4b7d838e2e725b8c3510f69) (ReplayFast.packedGroup 6 0x1cdc02e4fc987823e8c7e488451f9d285e4a18b951d6a25145da8fa30fba2f5c2fb88451606285c7e750a18092123284fc241002d42763d481d1075a0c1a84dc64315f9425e0fa86ae9c07425c1d683af1c05425e3d48307212e158c5de87d08f1718bc3c58630a133148c31750978f52036c1835095872a0e4c034509387420e7c0345091892e2c6a701c7a500d22ef4701508f81162f52846c4330add3f0e4048fc2a11718f464a86e3168d42261e28316a10f08e41ba4fe18e9a1d3c00a405f80be3f827e5c05f1f953f4602f8fd09faf017c7eb4fc380be3f0a7e9c05f1fa531ae02f8c6a801f017c00749a980be26a2609c05f182500b602f802c977b017c5de49c380be270a6e7c05f1b9d3ae602f8eb889a3017c268483380be20ca02ac05f00a9227602f889c9b0b017c6c24ed180be3b4262dc05f18b5381602f8e049bff017c6ff4e0b80be382a6fec05f1bf9005e02f8016802b017c00a401980be0062708c05f1c2135fe02f8d7e8e43017c3904d7d80be35f260bc05f182d374602f8dd09aaf017c6ab4c7b80be31ea633c05f18cd302e02f8c0a976f017c5db4c5d80be317249fc05f127d2e9602f8ba498bf017c62f45e180be17825a8c05f16a1012602f80488097017c0254b4380be2d0a034c05f00d12c7602f8b1c8e1b017c3864b1f80be2c7a131c1c916b6098c179508580be17742ec8068999f18f466750738a760b7c5d6860501e603d43f685750a1e40c4839829f21070df40aa8138a1030cec729507f8ffa372283ec6510ca6240a83dc277060d3c0602f80191e0141e63f39017063d256602f81db12b21a0c2718fd0a0ef18c431a84dd0a592f9e4078be69fab017c7ea4f3380be1c3436847738ee63cca781c05f00323c0a83ac50b0a8616f45c785b302ae40ca839c3dd06ea0a7c3f6507180be178c2f38068a0df1b54367829f048d41b602f8017002a0064469506b8d9e1b4c32b829d048d3efe02f8fbf0f9141a602f844f1dd219fc34189bf09ca09dc0345067811a090c25b5065803e12b4124506381e60c7a819c17920651e1e31887870c5d41860ac8194a0bf1b74534505d830605ec2db505b88ce15d282cc5850b0e298452f90578c0641562338d24a0331a8c80c50538a9e199a828c1930c69413e30487510fc94136351879a856f0adc3cb504b85861032824c05f0f261e4416185291afa2e943e9504781e2020a660c63b19813f160bc80b51f894116296862ca08711bc535504180be188c0c88dd10f2d04860fb8c72815302a4090503f887630c281ec89912ce1f825edcbdb190940ee2868bf89c5738ac534503989ae12d281bcb150f7540d62de85b302ae04da819c0b5026d407602f87e9203a1f92818c05f002a00b2817c63b0cc503a607480e1022d40b60fb8316a057057c1dd502987c24092813c6170eaa1f92812c7570fcd408e152875ca043017c00b8019002a241280fc6d90d9e272a80ec17f1685406e0238224a033011c111501785463a627efc0f50af13a6602f8e98805f0ba4017402b85d200aa002c1fd000900ce3ea803298c314ec6304a9d8dce2a724dbc2e3136d1d6e02f815300d11d663ac808d0eb500be3ea802e9f6b0e347da402b83fa00aa002c7d500091f3e01387ce80670ba40194e5d806a39725ddc32517753f6631e8fde9dfb14ec77e4dfb8a2237ea653c643194d38363d28e0c851f026414742ad806e0ab27c0c6571fb12ffe19a8bfe90e70b7c4394ef784ae3bda339c6731f013d560d58f54a02b017c00b8015003223726b1c05f1ac52fe602f8bf89d33005c74c501383be1a12808c95b0f7d403e1cb87cc9773250c3988bb8a01b0cb41e88316a017006c0ea8d76a0130b943d550078a761eaa802c0c105ed026e72a809aa0070b7c1ed8316a0030b5c077833106353ffe00d80dc9ffb0b5c6bb89f100361b0a7fcc01d026d3fce58c828e935f0e144d74fed86961eda7f4c69b1a6d386e06c8347060937861c287bc9a830d041804d3786a21eda69ac1ab03c134be1ce87d099df03bc6044ced848a1b42670c0d916ad2e3e2a18b8e98a32c946284cd583ea0c5a668c01b01c1244e4848bf31225333600d8ccc91031fd44404ccd835235da665c01f08b1324e221856696f70f446394b2d8e8e1f6c1468a1a892b0e1c24a4b299212198a511c01d01b9287e48687da943718ec3454a0b85ae1af2501c5431a5927fe371863d192a19941bf81bd060127ee0d481e093eb1bc441c4829844a088c0d481e4813b1c043e4409b8e721dba02fc82916f6017c501809b13fe34dc04e8a230a763ba450589f51fda287a4f6c6d91659026e414809b13f6204c50d85871f6227b250bc5c90b8e2c6202fc9fb19aa017a509c5cd0f7d283e219856081430c6470d831c813b028404e8d37117f181431740818a921eaa03fc6f50f7a096c3b5407d8a962ca2030c1d5060d017e4f689f5143e017c050809d013601fc03e808100c234dc6658a1b105218bc3fc880f0be617ec5118a17117e170c6498a0b0b0627fc34c8a0f0ebe124439884450fb212cc4b38bb51a3a1eec50986d90d9d324e414880f1fe6285a645cff9128931863d4854701be0c1a27dc4ef09f61da24facd2f105122ee25885b284cb1d7c368405f98c2282c030805f1fe2099450f8d37117620a430288091446285c6688ccc93e3))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1457a803314dd3bae2fd8eeaa3670b5c4f8831a9dd746b477583e5011a21b46f8918f0b6546c653f86dd150146be57486dd15dd3bae1b9866f1be23bac29e85ff01713bae3078eeaa35b022c436917897072e0c4c0514d95263c345484eeb86e619ec3378df107c602e43d485490a9600f401c803b23560c6c2dc90ef026e01940aa815108a63e24183869d021e0d4a05cc7ab0b6e16cc05c91aa86e745347758df1225a04d41b9853d0f5610946fc51ab90da108c04351a9a1de3a128d3c2d70609469629e91a38c1a468600c80151bf1467e2bc8d25206246760798469007d466e29e856921de44b28ccd0ef0ad1389e7138ae6a32329fc53d8a831f1a2a02775d14d225a05ec8778eeaa2ff078c13d4b338b7604d46fc4905920a23fc59988daa29b45fc8c883b522f20f148a6860d1ac545fe6f8919122fd30ce16b8c32a2ff0ed48bc917f1312465c6f4517f876a45fa8cbc5490a96021a4c4c019002a262422c519590161e5a8c9c155206546466f89190a1df02bc8775191a31e0ed42dd914b0af602d4189803b084a1eaa8c7c5490a960212591cad515ce2c8c576518d93961ef28c4c46f15d536ae6d58af4a2a3019403383b6a29711fc21084569be3452c8a88df122f646024eac7b113a9452e8a88df122f6452c00b517b830605ec63e5173939645ec56a514ba296195c8c1514b811237c429e801b22e644b26f8d151003e37c48a586530cf646248c680170266060c2dc886d0956091422986d10d2a1d7a8c6c2e50542462e11f81baa3130f741ef8016a29737c48a883b52296060c8c0c3d7002d45ee57386db15d945de19083009be3007c00d91770f4a19bc22c83b500ca37c42d95177a2a245ec23f91810cf645dc4369183002e060c8c1801702fe15f28c3ca770b0a28a28c1c2a5053a1b428bbd1772306060c00b8bf9053a0b840dd5185800a29b28c1c5b9024e005c5fc829d03761ea42d95181803e11641da917900ca006c09b917f8a8616ea8bec8150f2d45ee00f845708a6194c33d806509aa45de8bb9179830605ec2dc51778036005c5fc8137053a16ec3d481baa2eb0f8c1f08016a2e743bc2b45171902a3ee28b7c2e122ce036c0e88068a1df054c09b410385c21abc84b90ef066a0c6c02581030ad143be17086af212e0cd40dd90ef043545b65ca8f0ca2c720443da5151a2c64544045801b161a04dc0a98eea99232b546488aec98470b2c6114c9199222b9a8b1d1630a0e14246f14113822604540ac80e0a2d7190c3455163a2a218348b15169974a1f428b3d0c122cb0cb4180515f85c2007c229909722bd458e04585b5803e006c2a185b5026e0194229916188fe15d28afc1bb00ce092a8aec6130b71456e3338d7314d2071c5284343868626ca8acc6e31775455e3fe862c9c832bd45798a5915ae37dc5dd8a709ab7356c720515395ea2b9c4158adea2a345443298a02a2a3454429e8b0d22a6141c2d88574a2ab18f45dd5153a2a214f46f45151876a150c6f4514f83ea06ea8a6c3b52297150c2d951499516451e2c28a2aa28b0c8418d5143898e3c228a0c5d11f7214ac40a8e4d20c218ba787cf0f11b544fe27286cea27b01a42558dfca27705fc0bc837ca273019403383b8a26f045c6da89cc9c9320548284e1f9c3e286a45dc549117524fe4068e49127d44d63d2857b0af21434109473f83d61cfc34550f3902a064c1a190f3081a309415e82c3226618c431a91250a5227340348161022d44ce303860321e943ce1a18193102a43041d185290e9218d47e586070c0643d415e840b21e61e5a87ac01721e91d2640a8748a2630ae4897c3cd08153d461d68f50a25b14f4586886d0b7544ae3a6874f206144a626d852ca24f0224045875ca24b14ac31a512385a63322890c7a70609447e07690309e37036478d4e29823638a288ec6190c2e3a6288dc0e706a52cae1f18b2aa23300f418f511785c2020a88ac0ef0afa37243f283e31685444e077833706393cd63a98f34a2230e146de510f83ee0c7a886c56b137e0372885c1f70639442630e8566a20f182465b5105a0e215a486f80dc9c2300642348e10a2070b8c1f081f720c54406075831ca1ef16142c08a2ca1e743cc87b50ff81ea0f3c18f50fd878a0dda87dcba50fa543e614b8796a1ef060c28882a521eb005400c88fea1e714440c182a5002d43c607985470afd43be15f824aa1db0f3c5fc82d7065a0f34818831aa1d721bc41e50e982b60652873d03107c2405c3f650e58eaa1fb2871c2d7065e40b2870c06908a2159a86fc06502b214b431750dd9aee037c03181e0a1b741c42b450d983aa0c1286bc9cd022943560ee8fd10d09384670885450afd434e1ed87eca1a30a5416350cf866e2f32866cd6d0fce1d4481850cb8f5e0c842c08aa1151e432616b900101de394c63690c798962fe2862c0471f61430e3d78327041228ca860c3a5074601a285fc1e7200142f62db85b3025a12ac03450bb8a92152c46e50b9867e0cf402450b7873e37327a3c5e51e8d42d63f98dc8a1671a9419e87b6a1630cbc16b8fd082ef18dc0bb862ca15f1f2c3e485ed135142b6135824aa15706241f180eb030942a60e7868290571cec4158ca0a14f179c6e850a5839a0c02851c7cd0f921c5c4d44fc983aa1a1250bc52316e501764a28943176a2e5475a8a171f92) (q (ReplayFast.packedGroup 6 0x481c34a866f237e384c36786d50e9a427c92bc5431ea5495606b90da9deb12bc77a5253856a09ea922d09f23c5481e922917912be19bc05b8f0f08a214f42b49209095e3cf49038c7d0af636ac185920aa40f481c877525185ae0cbc1805245a2f2257c33d847f09121a74226925122ce234c9225251902e17ec316524f84e20ee2926c0350d1d3c3e8df84531c261b3c36a923900ca006c787808b0ebd464e2fd85430b6e464c2be524b8a863afe6f48601240e16da469cebf05c20b8c469803311e137a62578de8a3c71b4480b91e30ebd49162a1920aa47f0d8c0b48122a2f3150c8bc423186ce0d941448230a2f345e430a85b712be05e4045923f089e11ac5c75179a2f24912924c2e3248f0cd44d64dd982aa3762922c543247d490e3d481f9063d49068b58ae6848f018c0958085048d48fe30785b322c246fa91ec5fb0b6548ee056803a92bf150c4af4f0f826e427c28885b892bf47c4787860123f616dc244895e9e1f17ec78752398d9e0a7c36a4f0fa3e216cc7cb83b49c6300547874d1395ae38c46894f0fa042405400b8f0f21e948de11b8085246b07cc0dd4d4b802a352a919d2170109352e8109015002e236c6a58020a40f02243af920497ab16cc25785691f2e2f5490352318eae48be11b86d0a22f0b8c88b522d82e204da915c5f31bc548a60eb8300a44f17ec6925225902e18cc0b88194a44711bc54a514ba29626228f7d1ef225a47f42b452218a1621b290fd2091d0948760c58fa0a4370e141b352198af602b46fc52178cae427c36852158cae08ec36a5213a41215a2902c12702624814034511b863e0c5c88d803aa42340cc2be520f9c2a2fba59acb3517154836034824701a20212905c57b0f5603cc32b803aa41316cc8fe85baa40f16dc7cb875b015e481674f8082a40743bc183520186320c5c01d81f9206147fe8968e8523fb05f487751ed83263e826d5c60d0c2215ec4db90311e9e37e257fcad715d22bd46d58aff190945067f385b323da45028fdcf9908aa13842d951f9838e29ba8fbc5db18c547d615e8796a3e7005409b51f18ba2318a8f7c5b31f2e47b6045886ca3ab11fc4c451d1951e321454951cda39a1cc43978ad8a39b2b6c39d8ae2a39314f469291cd0af53fc616c8ff09da31a4c34f84548b531b7454a442595a62b9431e91c886e708f436a40b7816e0dcc2128a0286e702dc8d683730b52138405b8ead1da1344e56b8aef1a262bd2768c53d07ae3b428e7c6970d4611528e6c60d2061468e0c191ce9fe30b940f14ed187b2378c3068017234537ee307898916861f924c4c60f1bc51f8e16c89888b530dcc05b91ad18c5169e8c1823d0da21b54257875e87e317841cf8ed0816f0dcc7f8866f0b4e460c05b801f1bd637ec0c18018816f0dcc2e88373016e169c7f8866f2306319434a83f10b521b3c288875e816f169c7f8866f06e602dc2d487e30d9d46965418d0f14d937ae2a491a4816f169c7f8866f23060dcc2a187ab234a0fc4842857902fe02dc6f5803aa34b007425891d08b4f3fc4337837323aa469421085a7239947ae52c8a71190628fa8e2c5d700d146968ea83730b4e3fc433791c5089e18343d5846b234946c68f591b10f7547168ea83730b4e3fc43378c6508fe47128f2c60d002d0b7616d82dd1bf147561b991e5003a15248ea51eb9a1e29ac68e8a68a3d30c1c180833101bd479e19791a697bf1cec1928bdea3cb0dcc8f285dd1fe2113c29e866f239e378c29e8f3d200e350c2de51e586e60fc68e08c6487df0fbc1f88634a2cf0b5c8b351e3837602128f0ca77157a00cc5305051900241428efc331234d47765698add0c7647226f5c23b002e195c6f551db82fe05ec04182e3017947661c28a5c9fe30dcc2e88ff0a1f30a9487c51d7867a1aaa8eac42323a1474e17082e3010d47468cc85bca39f022c0bd886d0b7947265698af119022baa7f8c37309c2452c6318ff1239147362bd91cb86261eaa8e4c549238946561619194a38b340c8d2c3130af546660ab817b026d0dce2fd83729be300fc5c749899faa0c1a1b9c98906e637c48c4c8bb00fa45ee01d803f0af926264c4917b0bf63e5a8bcc60f1f2d26261b989890cde460c6f89179030647128bcc373131219bc8c18df11176384c23f8eeb1bda00ec2be4ded8a9637b400a4eeb82f6020c2a585b69c2746fc7758452931337c41b9898922f63e5c7098df106e626248bd91a49f2f14f48cc85b69c2737c41b989890a7a0a947098afb1f2e021423f8569015a2db2835cad315e62bc48c48adc93130ed48bc8e131312465c2d98dfb0a223fc4033906a93130ed44c480190b7611643d28eeb80ce41ba709c2a51c2641aa1b9c373235a3baa8e3ccdd1e19470e03e91ab0b6546b63378a029fdf152c7f74eeba35a466c775511195062b945788aeb222229b28decf0d14fa0b2c1c284991bc146e654391b915e93bae77583cd235a0dcc6f891c30bf61a642a191bca3873bac8d68df1238e470a8c2ca8315e6461452a51c7879a47162a191a2a3873bac6f891c30f5215242a58903126e00f401d831b0b0a0cdc46f51c3a35a3bac6f883cd237a470623f8de2a37b46748de51bf89aa108c229519d8af246746f151bda06230642bf51bb928a250c5da8b950fb62a1c8dccae915de444453851b7950629b41658364a36b) (ReplayFast.packedGroup 6 0x201c47881c71716241c5ca8087010a00ec01e854323f617cc7a98ed100ce019405b8b3498a33e042d888de8d9b1e9c2d886cc966b2cd43d3831e966b3e2489e8ce321e90db61728da084cb0b9c1b6808504c91df62fd877c91bf0b9446f477d9cb6150c05c80b7086601f42d985b7217a47bc26a84af026608f49358ead0efa473c628837505ca240c0428f491669314611e813300fa2cf413a898923c6195c4824b3598a2352a3bed26b100e396c05c8543217a08f42db81330b6612bc05b84330d522cd41ba8c211fe21df413d4b3580fa2cf41c98275166a195c7058e01002d2cd648188f111b6237446b8e6d038e2cd2935c0b91cb6150c85e823d00fa02dc935837505ca49b601f803b0afd49ae72d80b90a862cf4615521395ae2ba46528af49d7f06d492e4e5b8172150c05b88071d7e396c2fd9212a4d307d418b8219037547961ba823f23c9487e8e687d8a4270b942d985b7076a04b400d87ab0ad206d492e80dca3eb1d4c3ff91f4a3530b948d451ff956a161451b51f9957a47de2c28a3ea3e316cc2db84d5025a01a272dc543017202dc8e185f31d123fbc48188dd11ea3d243078e5b11fd3d2601d803d1e9147be2a180b9217a0e7c3e84bcb997a1cbc5e550bb847206ea5a3c6dd168e36f26d2d1f914ad353e2a587a90a5e240c478803d007642ec6a788f5228a426a6a3c91f0d81237e122837c900f02e405b82d9100e237c2708565210a3f546d287e291bf201c29e856901a602e446f91ef05b202dc8f88f9923f618346a351f181b647bc16c844b1faa01a41ba87ab047208f432c51ef85b247a633787aaa2af0b641c883429dff2a3c3718a9298cb11443f148df900e02e469780b70a7a15a463288df1f3248f246fc53d0ad23bfc06980db1fce0b64244844b0d46455c7ea806906ea08f411c890311ea470c46f88dd11ae23fc2f983291cb53bfe63280d301b614f416c86a708963f540348375047a08e448285ff2385319606980db0a7a0b6433d84511fae3f54034832106ea08f411c890311ea470c2f985ff11fe278677f8bee900f02e405b880709c2318c6328fd519fa04d44f051ab976a4632652cca51ae546a600b81f9231538c65968b1a83e7462c0f98e309a8f2f1c1998d472401341e6838dbca317462c00b4807817202dc403923ca2af17fc8ab4f898e9644f275fd1ad01713a167c080871b571b3c91c875e97ab160455549e18cf60b642268fd519fa04b48f4480785b213541da8fd50cf60dd467e87e3026a1d6c11e8239235502e605b80b91d0a381475f91f70f921f443d88803100e27846bd8ead08b214f48f78dab17a9278675f8e0523ee1f444d484d513c214f490f49e19d7e38148fb80b90fa20ebc4d484d513c21f243d884570d4a150c3d592091f1244828cdc46f14f545e60198a649d7f02e48cd8e4d1c0a47c429e8ebf0d3e3c3a75fd19b1c9a38148f8853d1d7e3c3e7cc92089d7f02e42e080b90912466c7268e0523e23a1405b8ebf01a2056431b862f0f6217f43008e311e9e021275fce05233639348f8914b1d0a381405c86a52352466c22584891c9a47c429e80b71d7e37a47188f0f22f23d3c3d391d5a4761b0a8d4d19b1c9a034c29e8e0523e2112c742914b1d7e37a44f480851c61466e70283b518c648f28c9c7310d1d452e29e9209225a21b404590ee9c0b02e4742866f0d261a6c702853d229645e646987aa99af48e477a8cd6a29719bc702853d1a793c3e3d8833f02ed3a167428f0f23aa14f47cc845509c2484a836c2d70666469c3d58f89835e2592787c0b9016e1a644af4e85a296381605c86990cde31948df867b1f12019468189e18f5216ec7a98d42817302e483685d118c9257e4c48d950a1e11aa2d4c7bf08ff476453942478f7616a454940b988fe02e43e8824712be14f489691ff0b6621b404591a892bf46fc91e447f92be45e405c87d1048e19bc23f86971e1e14f477a846b232516d675787d888ff1f243e882470cf619bc357877913c21b448df826b1c0a057c742424788fe464a11bc03314b902e64af80b90d2e1a541238237016e466c2fd85b4a4cf0b5c7298ffc8b6b114c03291bf0a8616d42dc90331a8615fc18f846b24cb02340fd52638e76329c65087d9006e4986146925f89f205bc765525d862e041418f5259a4b22a4a92dce9920620c7292cc73b1521495e286846aa47b150c91e52258dba1daa6a0d0c11a81427e2a1848908fe17ec317857d0322040e81985b68173091c11b917912be19ec33780b70a8641b4357909f01720cd44db92471e9e040a05cc6af0a86205c05c80ef1c9a17ec906d0610c61481e556915f8b0e28fa05cc09f05c217ec05c509f8d5e46fc22984db213e0cd44db92471e9e457a84fc0650bf6082491285b8a0db150c2fd9160a0bf29fc6508a7c9fc30c845f74f29950200cc5354f0394fe00cc5344e93816a00ea709d05f14d5091e11b82469a8f06040bc85b8848f022c4369256846f257c3378e1308a245e490386970cf602dc84f853d1dea091c40a91671a8e1b4490b823718fa3a4c2c6826b0586188c2044e93a41a15a26a3c72b0e9e3f8400b906d21ea40847818f2912060b2c192838500563a4c6a342478a7a3bd492c86d1242e08dc2fd8c7c846f091c702823723e549663a78d62a13f257c3378e130a7a445c3d54e1392be))) (q (ReplayFast.packedGroup 6 0x293c56c8a6714fa3a1601591bc9cb7396c4f98ed114d1396e1c289f71da229fa6fad0950bf90996132866d140536de8e687da98fb0e4c136837491ab14f42b34779923e1afa2fec2df21f9169e8428c7c894f16f479e898887e31d443cb4265816e129c2fe864f0d0a23541f88779097a09942f08f43074201a42558fef1d09099632782750b4e09947a147798c9e1a5c3bc89e192921b421f8c3f10f9117f625389e11406194432988ff0bfa1a7472d8aad15e6176c5e0c581157917f6501865313c2194447f81350f4e129c2ea87c91a5e1f4403e880d073e17f43008db71be927862538a0313c241f42ea8e5a93c3280c3d284a70baa1f444f0836b1781278672d86530ca23d244f085f311b53a0e1ec91809cb717ec03e4df586fa3a0c88d49e193c223d26dbc3d721e933f61738ffa91ab34bc0ee85e0897b152421844a7894e193c5014431896210c4367850f1b55129e2fd84bd06aa396c5798af51b6e29c425387a50ca2194c33888d511fe251467e87af00ce0c847eb44a7897a0d5472d8af315ea36dc53880b7094e1a126dbcae915c22bbc3968643235e26ac5108b47176a247c68e8dbd1cf637d4360814d098221044448893050e01345988cdb129624cc3d7876b064a09fc1574b47922a24c44a286890ed21ebc2398325155a1a7452c48d595c22ba432191af15de2ed448f8d1d1ea637d225ece5b0b1e47345a38ead0c7236dc2f9921f12d2259c4b58cdb123e24d488c89a313be2b745758af115ca41f4599882b0dba028c35f86c10ed213ac25e8417093e067c46a51198be619c4329865105b247345f78321060a48ec88c869d22694466328865324760c843614db785b2473488c8db6986f30dc3ed51198ce2194c3d282d922320c847eb806719fa236a88cd1cd0f5e250c5ca88db0fb60ef48e14ead968e150c69344a783b61abc0ea81dd0a86129c67ec2d9026a33f403e44a79d5a16dc2d9812d00d2129c269803f00721232756c2d919fa16bc8bd8c1f88ca10c25a3cb470d3a3ab42fd8c1e9b6f2bac5788ae520fa470c03e83bd0b7e36dc3ed4c1f8f4a307a46dc6530ca21e946d088da9d5b2d1c05b85fb22321a140e78543229a01f42db85b3025a3ab28f7c54923cb16dc2d9812d094e01a28f1c45d19f1473e56f91c595ce33e4576511983b21a127a9c5bf092616ca5a3ce5b239a3d4c50186390f4e194c88c813523860df44b683770be6089c124837f053647145758af1168e2b928e2cbef06420c5a8e1c13500fa25b48a651198ca619443d38da122313d4e7a983c5152d46b68428566a31b45343184cf7878a33da1ffc62d07fe18ba7a9c3bd078a3d4a700c9491c02077a780c0151e0142f68a690bc97d31d3c5f4514d8ba6471289ec4af0e9a1b3a3bec3c70ef9396e2fd8e5a983f19443298c1f1f1343c47c45087908a22341584ff18a7a02dc7c5c5d10acd212e0df82cd03d2212a7c4cda10afd3d4e7368943172a453267ec5bd09ae3f5467e837b053a0922768d2631e191e2e0c9878a9d7f36843d54ead80d2129c8bd4e899e7a15d21f7c52307dd396e2a186951c0b15d45f68f3d0b7a04d46d08a02983f3cf460f803e9c0309d41bc4da18ca2194c01d4b3395ba329c572445b8a92006409985bc816f17ec59980b709c2368422d84590a9245826d0d1ad1c0a108c2a485fb016e10842de81572421352e314840899c73ab4692426586e608f42d784af164625b41328378998b09ac36a4c51a12a0de24d0c9a1154d2cf616b8d02966b33145514b338ba202da591c2e504720df2478c8f118de29a2478cc6f1d0e294246bc37505261012403c23500d11df615e84088d973dc490140b7816e108c91e45b1a4b21f6222bca61038e29220ffcae515a62bac36d8ae515a62bac0ff8c6e86df0e4c11a925281bb07dc15340b98a0614443cb40b78a8602e440380b70b62235c06e807d0b66470c59e88f1076a15a46968ebf1f15037646b85b10efa150c05c80b71d123fbc2dd836f01ba1f243d887ab1bf206d418b40dd8172235c2a185b11d1216ec1b7812d1fde1df440380b70d9603748f487ab036a115c22c8067077623763fd8b7e88af15a492e8f8a81bb02e42a188d70b623a242dd836f06fe17cc21980dd23d2356c90991cd0fb225a44b3890b176a463459140dd8b6202e440385430efa235c74485bb025a3fbc349869f1da2115c03383bb10220d3c06e46cb8c1e1b2c59948d78b621df42a180b9016e1f4446b91c323e20b9484348d78c1e235a06ec0dd0ad1235e7448f5311ba235c599ce891fde2414478c66f1a5923767448f530d96235e17291e48d971a4c32c8d2c8b631df42a180b9016e16c446b807d0b6616dc85e91ef167a04cc1b8827511ba1fb436587aa91bb135476884af11ba195c92248dd89aa3b4425780850ebe1b44337890491af16c42a180b9016e314446b83a1073e01a426a8b3291af02dc05c8c5111ae16c430780b70172314446e88f1016e02e462885430a121b3413287aa91bb02dc05c8c510a8619bc77a8265185516c62a180b9016e0db43e885b100fa49b246dc03f0afd16c630788db016e02e41b688dd0b6223c67f789048b6316c41bb82e71209237646d80b701720db42a1866f19ae16c41bb82e71e89236e05b80b906da235e3be869301721a7c7cc8fef11b61a8446b88dd0866) (q (ReplayFast.packedGroup 6 0xfa683d0f70e8628ba66bc32d14ae0ca48648a3c98bb2b6c6508ae297af43b418c4bc180ce43525a3d0b122a2494259eca8b04cb1604544402f805e2cf41328a9a92ff034c739443197822ab2132c26522be053c01784310e0e193c34282650e0e193c4bf8275168e077c5b7c2e11a052d1e13a87070c9e07544d484ab20dd10c60178b3d152e0994017814f168e0b5c5b78431065e076c1829251075e26a45de85df0d0a1e943288653241248ec251809f11da41745fc4b6f85ae0cb41d383010cf207742f087d088632d1c218896917c22f5a218c4310b622d1c8e68a9117ae17cc4a58b3116dd2d1e5a3869d22312d1e2188265005e26b459ec80d18b926b611b8a7292ff17543e8496f89261afa469c92312d510c601787110baa155a017c26522be10c4132802f15e62b8435788d31f16296457a8a8715de2bcc4f389ab144229c41658325070a3c147d587af23c2251406480c3176a2fcc3de8d0f0de615547b78ee691a7296457a8a8715de2b8457491af11a61cb416b8a9b065a25bc5da8dbd1a3a0dfc2df897f060525be396891512de45aa4bfc643123e1afc360849306ba4824297893a92df24c44a2922504061eba469cae90c862bbc3968af5235e29c48dc8bb5168d15de2e685cb107112f62a185fb0aed10c60a78b3d12de10c416b832f106510c6469896f08620cd454b44318a86234c5368b3d0c9e09945418af1005e053c2188967176a37848d286d90b7e12f466b8ef50956492c78091831e9e26dc4d644318a8625bc59e864f11a62b740178aeb0e62053c3ed87d9077a2a5c2f989b708623dd44bf9269248d10c632784b1086222ec2de815713852cf64698add005e2bac3988af104ca163c572896f0d3a17ec59e81db05ae0cbc180837f1a0e2dba59ecaa915ba2bac3988a831432277c888895b12aa336c5ca8b33243e1f6c75a846107823b2a4b7c02f11a6099454180331d0a29b2469c8d312de1a742a18b3d226a194432980f31bf120ce0ed864f10661a124b7d05f11a600bc357896f17ad039e073803a97bf0b5c34283050ca2194c8ea496f9f16250c5ca894b166247346db921f0be625bc5b78ade92df250c5ca921f0be60f041df91cd12962cc42368bdf12de1b745b78ad892df25145da8fa3129624d40a38943172a1ef43dd876909f60e242638e9711c2238c422896f16312dbe2a18b3d16de3e225efca95065a2f7a82fc26522be099454288d3005e290c5eb8a7d15021cc42c789451296250c5da891f16622e543ed87d91f1629f439889f720be29fc0f586430dba329c68e86bf055a460420b84c1115e127a7e8c6790e123f4257bc53d15ed460627d84f91266336c653516d94ea160453b491788e6329a469c265005e245c32791190d3a234a88cc26522313dd617092491ee927b65f98bb51bc227b45b1491784ca00bc48b915f8d3a44662fd90fd8a86378c2bc8f3d1f6b16cc2de85d7206536062df923c922f1abc8da891700663eac8f082091303161451348d38a8617ec6f187ab08ca234a48bcf031e521b748e6898113ee29f45218a5b0c860c943d7896317de25144a591bb176a2cc40b78dbd1a3a1cfc2638fb4805f0994017864f122e2cf457a8a870d2e1bfc327814f14e20b2c1c2868515e629645388325037a360283ece49147d245e48b802f1f17193c59e4f11810624ac042832d24b5245e132802f0dfe1a5c0a78f11122e2bc2751c53d1f15245e5368a8305960e1452a864f0056245c44f8543041228ec1918c8305ea2ae405f8ea2922f22b44b483630fb6089c48b4f1184ca00bc37f864f227a1a5434b8f109fdf0e1416583629e233c4455582091d593c462a1864f1e2217ec104907d1fde1cac36784b11e7a43c42bf80f5242e00ea83eca41144a0e1416583271e0a161405f8e4d14913fbe7fd87af12862e543ed802b1fde297a7fdc3250652289a7f7c02b1e93161c5134f1194ea0824768c5871451211e0f58f10805f00bc4238af30d2a2ab434b8bdf0662457a756c5871479211e0178697108e3a165ef832d152d211e34b884717af1ebc1908bde908f1a5434b884717ae2f7e16b85431a7a1944329867123aa44825ebc32d1521211e4a18b9512962cc442385431a7a194432988f501e644d2423c73b194e1f6422e85f30a863e2469e414f8cee02da017c2650d2e1a542c7802f144226ac5708af3150e2bd45748a5914e20b2c1c283251e0a1ebc4a28bb517e624ec6878de11d0215546e184cf1e1100be2c7802f143a2b7c5788ae714ae29bc19288470f5d00be017814f15ba2b9452a8a6d150600ac1c28f0d0a8617ec4b385b7111604648db414f8b1e053c4f98a6914ce290442387af0652082451348479296250c5988b951da1053e42387af064a053a423c58f128a252c4a18be1176a2fcc4458b31172a3a146878de1099e2f7c42389ef1da22942423c385059600ac74083251e1a1f6c3ee8bd71702370c50889d7108d3a164a58b3114fa290c53f83250e76329c5f78e5b88ba48aa5efca4f1d0a2b62017c5bf005e2bcc5438af514b229c4687832519bd00be72d8adf15e22a145738a5714de00bc5ef4e5b8b7e396c56e8ae5234a29545368a8312aa00ac8b64e5b8b7e163c72d87af1d5a0c9452385810ba22922756ca5f0b0217445304e5b928a252c4a18be1176a2cc45ca87bf1cb6) (ReplayFast.packedGroup 6 0x42c60eb9250a0bf3cf42be505d9552160c1048a3a9feb0e640eb82d906013e2e27e88389eeb195c89e8f53802e1d3c90b4c25902a309279fca5f1e7716045304f2b9a0e3b261a6819308193b1632a84b112a13a562558f8099bb05840344be9877a0df222dc655096244f45f4845a97b70584184441980b21a8c1048d0680b3106462f8059152d2cce2ae82f6883301640178ad30b1e2bc45ed8e9515ba2b9439d8a19134610643ec8cdd16651d9648a896719421d947864e95805e2b4c57885f315ba2b9439d85431dce378c48a845d1665184609a82e723862f0c1be861104860052705c65705ca382a5edc02f17b61ab2746c2d7065a0c5a72dc1e7062d2f6e2fd8bda983f19542588c1e9c97421429e80db0ad123261e282df119135ce27686889aa726a43e84d35a182101a02cc5fb00b134463a782bd078e41042044059805e01645ed86ac91930ddc1ba812d11910a1614287db05060a341034cd79a2218ca5edc52b17da03d48958bdb0e0a1e0c7c54cc3865a0b5c233846521da26dc90049538caa254a5edc5431bc615e4233846501e6485c8bd4b418906378a57bc1eb0e8e286a509c4cf0cc527fe10489258b0a28f2465c06903224632464c23d00d11a365da89090dee3a3481745e1806e00d434644e78956139a1abc38d142501660178d5b0bc2016456783571186294454987af06420ca451b82d715ee3cec4d948c3928a2424458cea30e8310cc66180b68dcf09a469a4357956a17ec2c28356871f14f449243579d8628da0e2c43d0dee198a02cc5e1005e1ab402c8a4f159a0d5c1c781c51ea62b7a1c7c94512ce1ebc3ee832106520ef451a82d71ca507164cb89d3141a0ba44848bb5199e35cc6428c95038a10cc265814d071e25a45f087af0ab20ca45598af714690e3e41288b10fb21f743a08e3b071d0d5e56686e7128a0d5c56f85d51012428a373c5f30f5e0ca47618a3486af17cc5da8c850b7e45c4548420189ea104a02cc5e1005e1ab42c7873b0dce01644bc89ef04021f644b48cdb194e10641ab8a5688331f644b3891f176a25a44858bdb199e35cc64a8b490996097c0a684f31c96104a100c20106af317c52242018be627bc4bc873b14ae08043d7832105aa2454653845d1bc50b5615687a91dcd08064a2894b128624245da8b31172a333c6b98c85192a329c5968f0d04be132c0a6858880b3356c23680590652080462f8a2b1d8a42fc4154201864208041ab82d51439080639d87d9105625a4100890b199e335c54c435786421cec6ad846d0b1e0d5c464891512ce329c78688c3120e2c945a2841891930c841ab85f30652163c4848bb51822230c598896b1e1a0ef44648c4d147923266b98f2b190a32542658559029a3c2220cc4f908320a245a08e95082e118c24f88af1191106627c803702de01ec42488b911960f0c20c846310ce105c1b086c4918732841008ccf19ad0d5e54c82d585ae3dd4156c909176a27fa02cc73b0f5e387c5f789451296250c4848b31172a3044653805918be27e4786873b055901663d78943172a3c344a58b31194e25144848c11176a1cec70f81e903d62fbc1748e5b118614f402c8ff5055b05bc27c891f03d600d403d88491172232c1e184191e7e226202cc5f30b1e01647738a1c80b305bc27c891f176a00d41568849110a232c20c889906ae0b5402c822f1aa5106627c841908c5396e786816f09f224246088bb503d207ac39d8c971cb63b247faca1d05ae0cb44ff4ec982de13e448f81e903d600d4156807b1d9222e444c83c31e7f0b4c1b08e5d082e2d0272dc03505d2163c72d89f91605396e48f8bb5006a3b2444c82d506af0d5c64a8a9885ab22bc44282d491871ebc4a28bb512121cec55d8a011ae6321426588c28dcf00bc526873b0bc2356c2c786e71cb60ca45478a3305ae0d0c57b8f3ba182138c05b4e5b8f5e252c5988e5a924b17448a085668dcf2ac437383291466249485f8ca09727064c89249259662252c86546e7939e282439d8d5b0f5e2fbc4a5894316622e54653873f24be3c32004c00908c517860178d5b0ec62e4c3dc86e71422275c4cd8acf14d229445dd81c7064a1b643d780b7128a24245f986671e7e133455a84371526202c492824f1d02178453f8b13872e1f4a492c3250dfa2494493884101923cec58982f68dcf2e4c3738f5398be2a4279fc5db1ce61f4405f8ff49deb05c40a881948dcf2e4c62f8ef485ab0b54004849f0d7e1b1437382869deb39b44a58b311de92e4e0178b9313c6287456f8ad515ce295c7138a6f064a1ebc5f78e1f1296250c0f58b31172a3cfc6534b939ea600bc5c986ac9f1317447dc48c38f5e250c5ca894b16622fbc34487db055a1044461843e9cb72fbc72d86889e7f3c3427c816f005622da5c9cd5b172628444eb8acf15b229a452883251776071c3d786d9129621fc5988f3f0b1e41743958f88a0bb205429585fb0b1a3e2e8a6862c9f131ebc4a18b9512962cc45f7868924be1f6a5c9cd5b1726293c533915915993dd648a894512ce32843d78f0d03ce0c846984d998a5639225c9c73b0a862e4c48a8967194e1f6422e8d989727150c39d85fb0aea3b9c22e8a65194e2e4c8614f6f838e333a7a9ca931cda252c5988a911deb1cec6538e5b241d3b9e48f8bb5190a3d4c5a44e9781de0d4a742c0f308ca)))) (q (q (ReplayFast.packedGroup 6 0xbc35381f3035e08242368c5b0baa146c8e68c110db2340420887af064e28ac40685fb168110464a2894b0dc2242449a8b3100ae40bc3b48c0509da01142088f6d11c1340654a825b101a3934751900f2295304666387419c9a3a8c7a6912c8a37016401786a703e606bc1048c5b0db21c3409e8d0108da1d0437087af064e28ac2fd851a8dc31cc44a2894b121224d45988c1116b640bc0a38769180a072426286e08e8318ec51c83270f5e251448487411d463eda680cc6b14b91b8627686e097b32f6451a4c5b841207cc05b8ea32292203462d4cfd8b0a2ad2663c98114c12f662c28ab29787296c1938a289773177c84987ca95ff04d40434a0d901a064c7e3499984ea09c410d48c98e1a1f423adc3a7101a32d22e6c5d50e1a02dc2e687d08c230d1c06a818f1bbd17362ea8fbf13521f1c273c52509cd06be0f9802f00b21a9c35481af0bf6470475141af8a8617ec16e85d5247a0ed410485cd1a060cbc6f18cc7085619640d78d768b9b150c2fd82dd0baa16dc91e8c1f095626a46a9870f0e1a1d6c0958307039a45ea12dcf75156d07ce0f98059005e41ac12d87af0c2229c419385cc8c23016401786a720d607cc54d86a90c2228fc2c28abd0bf63502308c059005e1a9c83581f304b62a6c3d78321219117361048a3e84b700bc0f98ad715c218ec4a2890915ea01645778bd31a261bb44d58a210b1e096c53881c9176a1ef43dd838d05d6132c5ec8f0884b700bc02c86a70bf607cc57a8ad715c22bbc4848bd30c76344c37689e71356288435482e904b6350455e81c5176a1ef43dd825f0b9a39448a0883884b72a6c0f9ce4100b200bc83586a70d5207cc12d441986b62ac212dc5fb159a2b44398825b14ca082451983270f5e250c5ca87db077a378c2328335136e22c4482425b8bf63504558825b12d22f84865835a84b70d042fd8acd15a21cc43ed83bd1bc626dc233846511623c420f9ce4100b200bc83586a70d52106456d8adf0dda096c2fd81f314ce184450687ae8c232b7c56d894512862ed45ca87bb1bc21f644cc87dd0b7e29f439588bb077a18420f9c5fb15be2b6c1a08d411566161451a819303e634043ec85bf12d618bc49a85150ed1096e12d87af1192299c506c32719f923262f98d4111872acc2c28cfc83e7011c0c9811501da1cac8e6854305ba064c0238117022a033406a8f890a8648ec0e6865703e640cc5e185b7202a48dc8a6425b95be2b6c376899713a628344a2894b12862ed449a8b950f761ef42df837f04b647344618a67247a378425588c914f9096e0a6876b0ed21f6c12d8e55098e3fca461c34115be2b6c3768945176a1ef41bf87bb0b7e252c49a84fb0a8617cc4e98a0d0b1e473439c8de91d9648f42db81650956405457f8ab3118627fe2c28a3491870ae40c98047022e100c1e390ee8833390402c802f20d61a9c3548419118627fc3d785fb041228f42c283271576350453749ff97722bb2461c05908323904017906b0d4e1aa42f989ff0ba2230c3d78d4114de0c9c51e8193091318bc2448ea29a833f1457f49ff80b21064017906b13fe116a20cc63b1c820164017906b0d4e1aa42378f991a82230c3d78f7f08321f627bfc5fb1efd350623785f311861ebc6a08fc588963a8a7bfc5d10a7a47342d984ab1a832bfc53583271efd2bfe2e8853d05ba35047518aff213d230e31d88c28c23382c30889049f33016422d846f005e41ac2c2820914713e262a19161183d07ce5a684af03e53dd62c28a389e5709140dd4e958cae06ea720c059005e365e5488a8f24462a625a0cb410c5933f61048a3498bf05640ad8302897b150c318862d090612f47e285b685bb365c16e4aff83ae07348a691e500fa24123c5c5d30a4a18b222dcab708de2aea1c7c0a7019501662fd912518be0e3c02c912515e620542e88f89155a161c3c58a3e871f0e3c02c8abd224a00bc5798aff102a3ee4356438f80b22af41c78a8715ea00bc56b8ae10c762bcc22d8a71070a0b2c8298aff14b123fe73e91231035116e02c912515e620542e9914d21820b0c22d86a31e55116e8928059157a00bc579907d0d590e3e02c9125005e2b5c570863b071e116c47f8e411eea1a8c7cc8abc91ff01f467e88bb212a23fc3818e949eeb2bcc7208aff8d463dd222dc05908b6174455e445ba24a116c1c9914c88b7016422d9124871f0164892839115fe455c51f85d119fa0e3c57990f38b0e2ab257fd12500b22bcc55e858521e628fa22dc02f15e616fc56b845b15fe10ec556907d8a56161483e5141886e154c44c82d305a2206a892c059153543d60f38e1ea1770b9485d4f758b022ab267ec07d117623fc12282e506da0dec0bd812d1ba23dd222dc5d7229a3744892823d08b61d343a78cfd21ea23fc099913d85ca0dea892c23d08b63a7c67e88fea2330f043f04e9b83063a6a87bc29d06ed41061658cc89ce70af43a79040997716cc65d85b89aaf176c63d809d0f92302c6ab8155225a39ca829c1c7064a0bcc450889b164a414c66450a18326428286ac71907521f4a362c2270d89430e84a83c7081139fe4848bf31cfe226285fc01b01bd41762c08aa099ab0cd445889b7248d11c62388ca691630b8466a4419916225a202cc419005e01643518f998ba248f47cc8ea29163242c458441980b21a8c20c905d1571) (q (ReplayFast.packedGroup 6 0x7f40b8892b0496449c12c80c90b7e200431887e903221d6a064caf115ca2bac68e8d8b019109664958171005e1fd4461424b8a8600b40b8802f0eae1d547ef8f0082e300b465786a9005e092c49581710fea16aa0b8cadd0a862bc45698aeb15ca1b6c3968a8303fa163c77389310ed60aa406485bf0b6e16cc2498b491242248c485895d17a644446de81bd06820dfc18490ef07aa05c420140c995d62b943968ad30db61dac3b48af1084a3474262895b12ba242c4918bd31be62d2c12c86ca80bf032402f492b805a2a5a125c24b196e00ba125c5430495240e3d285ad1dbe260a125c02d005e092c476cb091656316c3f6424b805a32bc54185bf23ba23b469e84330d521a9c32b8655120600bc6ab9103049523b65788ad315ba32bc57586ed0b7e1eec4ad890b17a6255445484330d4e00bc53681c11d462ae421b8d5709ce3c0413e88ed005e36548e5857891db1ac44ef89a30cae19543f68903077a028c7f78821110e069238ec71d03a61a12473c1dd0d09236e5458a5d11ce28aa2dcc50b0969129e0ed91e6805b00bc657802d094e1fcc2ea8cb7224e236c2a58cb50fd23dc42dc902291b717543f98d848eb7408c2858cba8b73142c2dc46cb89d608ac5a082ae8d8f0f843f644e789ce3652308c15500d1129e016802f0fe617543188cb70eaa1d5c6a085b90d8e3d02125c579049603c4818424b983e49b201dc4cb142500b6017802d0d922a62016c611195e092c357803b005a150c253426da2a212d2016c02d0c2232bc125803b029e00bc136875b1c2a39b436589450f4a2ed44f68e1308211d6e40088c28d97449c7368945176a46c420885bf0db216cc2db850b2046405c36587ab0d0a0b846a1806303bd1b2e3d386510ca6446a016c543005e32bc308803b04961abc01684a79aae15e416e8d451d7d00b60a7826d005a1e943f2880123b238547368945176a27b45348dbd14d500b66ab85791b2a35140bf83e1005909b63648a728497150c0178caf0076092c893826d0f56184434e84a684db00ec308869d005e092c13688da8d93200462b426d835a09b2125c02f0fda092c2a184e7005d092e308869d005e092c364803b17f21b2c3d4875b053a463c0e781ba8eb715245fc9031002e23b46a746cb8c221a74017824b0d921eac253c75b0bae129a364c61100761e9446d826d842635142bf424b805e18440a7803b011a1b2436587a9232e073c0fa8685037609b412546cb811602343d591d306263842364c6110f4a194c8ce467990023eca01dc02f0cf21d5c308864f195e26243578de9007519e601786110c9e32bc4c486af1bd22cac33c8d770fd919e601786110c9e32bc4c486af1bd2053c3f287ed1002344c6c08bf90db219e42eb88bb1bf634f43d4854b0d9616e436481bb125537ee7368945176a10445394de98eaa12bc725914d1bf526260178611029e3e5c34e914d117637a423589889bd3150c6f44d45816a35142de84d70b6d129e6a184a6835b143c83a403b829e193c2a18c1f0af21eac818817901e200ec2de81ad0d8e1a127cbc1d91c793dfe2498df29ed3119c4c44833868220ca6f9c6431be5392e25789509b03270c68948c39b021fa2308c8c30c21378e3f487e51b030a942a184e70af22d0c83a90309187392c4618abb0b0a3da26bbcb2b07c24082461ce4b1aee32bc7cb9173005e32bc35486a7100236043d783211ab6230c7bf87ed0e561d7414c82a3131211742438689043624540de8909152a2f4c5474d819ab6230c4a28bb51bc6091c2498d809f2f00bc6bb8f970eae3ede2a185791f3303d48184f97805e35dc7bf87ec9f1305d40bf81149eff00bc2a184e70af20f848184f75951e1eec7b6c6ed15291b8637082ae9e23447c2bc4edf895644fa744c71f1fe1392e65786a7091317445d38e4b02e21222725c5d11f2d39061e983d5204137ee28f808b22ba32ec0a8862e9bc7247c54986bf0e5a2a526bbccaf0d4e355e2a1905a8fe31fc46ab4d6f8ea60f4c3f54d538c6635060b8815123e534fe26b85bc9a27193c8c186d11eaa1a12680c4e30acd32be01787fd0b55316e1f08f0098231d4c8184a0d877a1faa4a9c32512e513b630784ec8eb73a242d944ed8a8613b23a0d1f3003232ba308c5ab005d17361f087e68b5726242a1860f203a15e2276cedf1bf6139e3078d6e89a30644319441987ba382c0424411a3b21ef20ffc60f0fc907ce2a48952835f2cc449a873514360a043b5405f81861f3a017c1f3005e2034268402f805e2a6a02cc585157900be0f9802f00b21a9c35481af15a62b345688731139e28242c7805f159e104451981ff14ca0c9c3d78bef1296250c5988b95194e01349308f0c83ff1d6c547405f959a2b4439881ff14ca104451983270f5e252c49a8a8f101a106436c870d00be1dac0c882a91a7d106640685d5016e139c87d4411941a2a3a0ffc5cd00c618447258418835f13b410481af03e617543a0805908222bac2768ae50db62b7439881af14da00bc35481fd0b1e2ae42d581ff1056368c5e5843d12d2259c4b582811216247c49a8a9d1fb21da415784eb1683104c370c8b3112516ae0f985ab101a17cc2ea85431b0916ae2088a968a37150c17180f30af216ac05e44ed83e610446358a96882310440d78209146a16145598e4d1e9a17ec5d3441180b2) (ReplayFast.packedGroup 6 0x28d451c846f146539ce7398a90996b1a0c13b867e977320142ea8cb51772424c26f862c89db13b43d94ff387961fa27f8c6511a793f765338a7114de410c532499b9336275c5088b1a9fa7264c4e78a0916353f3e27287249a6f0aec0fb82228d431a8469b4fcb8ca640227e3d0f706f53f163718a689eb30b947ac4fb38b7a40e42db4faf836a0c7a7cbc2df07ae40b27bed1c7194d3dee19e8db49ee33a6418d4c4f81de313a7b1cbf906353d462a18ec301de280c30682130af53cae7be87be8fbf47343ef445b88b62aca794c64f05b207547954eeb8d0a02dc3404d499d3240c46a44ee792da092276fc2df062d185630a8eb787be1fa265cc2df19712ee65dc87c88833106417381351d6d10663ab82430832195425886d69d7f1f743ec83bd0e56382a040c6550101116e22d8abc9d1337448be4e73a4462a3a725c64f1ec5388e1a48db49c2707ec0ed89f09c230cec8854dff87a64092479c0150032005c4794dfb8c9e1bfc8c14bf790062fda6f5c5050fc937a615f81d913c91bc637881c916b537567d18fce9b1703d4873489d900a2272336c66f0cd909b63b1826c9b0f0b8c8314b0787362c1a638c8091ea235f4851493f901a24fc6388ba49b0b19ac6c3402b8faa00aa6c0c623214135de04b908691af0f1c46b4d6f8a76467a6abc16121bd353e6d69136800b0ba400241ed8c8e07b26a2c6251ce5350e2b2914a9a83060c7754d1385ca462a39fc6430e7d340e19890c899d720548244cbb87b641ca4d7c2cb135d10663ab84188cf3182c33c484b8c8e212a647c7192329316e165921a9867182c8554c1f866a44c25f6c60522292c1e16b8b0697bf195c6ff45b98bf616e25e0c80b21a91c763ff8d6e897f194c38e4201897e08025d9c32d18652da6302913296830b6c86c4b2b811a4192209c4bf08252c2e2b28fdc943720345854a1388463dea4f6c2791f9527961a6901a8e6b1c1c76341ed8e6a07b434548cb814a08c20f9c8cb0d0100b6016880503e51f1e3e38dd51351136626c8722931315e474285748b5b0bd4820889a89bb03cc75f402da1fa13742a185ad005a15e42ba846708ca3ed44c4864f06161eaa4c4cd4510da12d46d0898893ab08b4647498989b219fa4bfc1db24a124160ea8fd2919746fc3c5d2391eaa1b523adc3331b5916b60168bb30b5916e62a185790aea1fe480e45ad952216e401681f30ff216b43db46cb8ff21eca2dcc80f03e516b6199833d0b59116e22d8ab089bb00b43db44bd8f360a643b040df815e054c06f44899512160c51542d589ca13743cd41f3805a1eca081cceb003a152c2dc85bc805b00b42a1857901e63ed42ba84270a0e00fc1708d030cae12d403285df0205038e4028bf4805b00b4071814f8b822a42071c02d0d96038c24490fc81c7038c016854321fa15e407980f50aea119c232901d206245ec3d883e11e9d038e16a84bd005a1d6c0a785ad10261aac3c588cb00c6038c63183b5016e00742a485bd04e607ca461c9550f8112f60a7875b005a1aac2d68813097916b648191b5118616b454d49039e522bba071c02d01c6174c509875b0d56150c2ba8bed08ce119425a8fb48b5b11bc8bc40e385aa038a28dcaed0e622bd2241cad10e622b5a0f9c27923323ebc09b40e3805a240c3d8875b0d56053c19c833f229a175c07185ad03e6195432b851b120907ce3ad87ab05c20b8c48281f30962120c2de922d0c69240e3ad814f005a45342e987b5102625fc2d6c54b0a9216b4481890504ee48524bfc97f0f4e195432b86c301e624124bfc7ab05c20b8c4828deb09623ed47118982920716fc3d287a90a96152448189050e5608ec0dd81e7236a230c2d4895b19b6286c11b8ad68d7b194c4f246718106021c042874085ab284c016426da39a1cb4574414f85aa14f4016833305ae09b40a7869b0cda2f048d6466d8ce219b45ef426d805a0b543ad826d1d120b5c199853d13d21af44ee86a523f624144bf80d3210a075c8d347fb96d22f1c0f383bd238e013216ac02d05aa1b2e34c90fc8b570b6c80542dd869603540c7913685ab1d6c016854304da0b5457a8aed15aa2aec39882dd0d4a2aac36591730b551b2e13689ec85bb0b5456a863b0eb62bb41368af50e62150c016898922e615d422e8c03122a242433281bd06661b2a16ac26d05aa00b4509875b0a861aac2bc857501ea330c547426d805a284c2a1802d0eb61aac2bc857505ba3ed42338465203a1eac3fd87b11656195c13689d4965748ec4b242d5805a0b54509c6a521f927b6016854313d21a943ad82d70f56195448290f101e63cf42358b690b7a022c10890ef23cd0b563ad89890a8600b435585750af20b5407a8cc3153526262a186bd005924ae1378271060d0a2e14587ba9187230c54348ed8ff6315a461d19b15010b56199846f05aa2b8a3fac1a900791d6e016869f21f91af619989e905ae41b43d586c30caa48ea16ac73b05ae0b5448a896719423c340f383bd0d791b2e7618ffc8b5736ec81f44e79c7e2b5a212c26f04ea1022064c53d0bb63612016c02f195e00b406482590fca37240d6902284b3200454b424b9f6a2fb20b8c1d904f503262a1802f005a03243aa87571e0203d45f640c9805a00bc47680c9005a193c01784e7229a1c2c72592311e0103260168a8315ba32bc017858f0d52))) (q (ReplayFast.packedGroup 6 0x120472c47418f523b8a338cbab0bff40742ba443b94f23784531426d950626bc53641ff8c9e270c34281dd03aa41bc26b8068835b09b4570417b88762ae203ec02d00fa05ec25781ad03fd05ee0bd807c849709cc13c840883ff17fc2a1824a835b12bc3aa85ff169a465c85e85bd1d8a2bfa0bdc5ff07be3eda03ec5ff03fe1d0403e81ad0fc901f60ff807d0bfe150c6e4817b0ce124ae37486eb107923d61ed87e883ff07fc2a187fd00fa17fc3a08f570ce217fc7b490fc8e8317fc03e854303fe04cc3a0867091ab006400a801711e922ee5228329145521b63798e6e8e8317fc3a0407d8bfe01f43f8cdc9054a1f92363c0450a430abc44a88e480fb200403e8a9683ff150c2ff852080fb150c04485ff07c21b1c1518d8703fe082403e87fd04b61fcc03e85ff0d8e0a8c801832105be21b410491ff19be1fc2436c20900fa249455d47f18bfe34746de85bf06fe3b5a3f7c7530b991d062a190d30a1e15d20bdc54302fe05ec4e38b8e8ce30054839460f8246066c1b345779f4615dc6ea45a782460d9a134c26904910aee15d8a9288772aa421d8ad28a433ecc2de41ffa06a346c0ff43df8eae1b1a0ffc08d03fe1c7c04242bb951232a4547413196a2076403441278642442c70a4103880a102c84a90c104f2056c1dc40f194e6410452e40b799562a3a03ec127210a02dc03e874b0bba374474f8ec50c1e14f4081808301e215e2081c07d0206169c05b8caf0c1e1fbc093874b210a17746e881311d3e3b1429e801524d904c629084af1a91049e29e807d16121fbc30780b70e96049c6f688bb1be1042e204810b080901f603e860f0206169c05b8caf0a7a3b942ee90850bb20f7c22784430aca04c416b8d3d0e5224ac15d92210ea219647da91751f5d0aee05b85a70a7a1b1c3f68795234614843a04131931202da03ec60f0206169c05b8caf0fe214f41ef844f089601f438e87ff02620aec2d985bd0bba42141618c5923e6468c3f442bb8ffe4884436852118b21e4416187268263282c05b407d8b4e0f7c2258443089e183c05b87f1020614f403e88d524421d4c3a885b30b7a3ed42df85dd23e60aec09891a30ce2445c0fa831e91ab01f42d383df0896183c29e8ee50bba1b1c3f691a3140501f61ef860f016e14f446a92210ea61d442de807d02662e9a46ac60f21a504c6098874087bf23542ec85dd07be1fbc30780b70a7a378c3f687511fbe1d026f1c3df11aa17642ee87ef0c1e169c29e83e31407416c3a049c79ece16f23bfc24910e50f7e30781030b4e02dc657853d138e378c09983df140616f43f48f670efe122a4e3c07d026a271c2de4de38c1e169c3f7853d20b62e9e00c801722f5280e1ef87ec938f148450147ef816e183c3a986c685770aec54b471f87c207e4170831e857739b43f78944826f0cec0238d3681bb27cc4e389ee81930aec06e40b78bfe2e9c05b80af1c9902de05b85ff174e169c7d580c90a7a174458488bb026e378c041853d1eb602da09bc0890eae04dc04286570e3d37c681880171be11ca64f6907a88332b546018ade826f022420c81368e3f019403189830e5212c491945078d3a42a2084c3e1221d02c60588f44816f169c29e85d10bfe2e9c7d580c90b661c7c751886d016e022c28f85070c5a18bc247880102a206540848e4c9f6715d47b3c507084e3eca7abd12702f61fb26d4c34d1b513d560ea8fcc9daf409476b4ee58a7a183c2d985a711aa416c4364e3d85263d526f1d0311759049e45d85b30b6e12ac0938dd1240937760ee8e3c9b2b1b643694d498da6099c3ca4c69857e37724c4c3db1311282e1e587ff0fd1262616f90d312da1d4c3a881331a91074e32981d30d01257e203924f081523b68d589448fef2b545378bbb14ad04c60988fb281931fcc06447ef976a474454c47c385ca3d1230acae515a61b8c5784613a12a0dd225acaeb15a22b8c535915514a507fe7da84b51f660194819410391da14f40ff87ef0fee183c7618b5501e603d42d3905b131242cc8ba8d8b20622ce47ad8d9514160a7c6ad917302063d9c8868873153216fc219837f151e1f0c4ad890b22b5169e3078d250a7a43f41ed8d2d0856257a276c64f20d1040e27680670a7a449c081903524424432276c53d0b4e42147ab41ff89da184c20c861503fe3b946a441ff83fe1d541ee46138c1e378a276c4ed0116023430987e90fca2d0c8e444ed98d213b43ae81fe98d307fc1528c6891db183c47650a1a1ba259284fc08901060b9c773490d921a1f62843c267049141f63978b4a9dcf3b9c1be5075847a1c143684d1988fa18ba03ec1351a3201f26f7c0651bdd34fe11c837a9a3334fc68c48d38d7e234c3ed50738032005c936506d8b0628fa2dcc44d212500b62dc802c87bb0f7c1ee8d489973140431a4bb9977240c465c4f518e56287a5dcc33d1f2d280e283848a805b17042fd802d177217ec2a1857517ce3cf42de880f14063d441098ef520cb148c31a4e05a25637443694bb98bf600b45dc8e0520c7365c54d4e058a8617ec7e589890a8617ec7025053a01228f2824c6430d81410e5da8246a07f36cc3905039832218da816c27703c9409603e823f046a47bc042502194f629f45438a8108de2a1215ac2b52185406e327823d13861b52805cb710d561eca65cc2df067a32e45fc8318a013) (q (ReplayFast.packedGroup 6 0x2a242a688031c5a3cd23ebc80316fd0c2e3eb830b18f61eac6bd8fea9ad7022c04487608fdf35ac78587ef11b5437652182cb14813cd67228a2a817b02f40414f0b9e6a358c78550d98fce060c3f24f8387aa10220dbc1571f060ddc0db8248a1af2a1c1658a70938f271c55e50d585460a543c948b389ea08bc44488b300f617dc1005045a0ee01940ae9044a1a3064c40a840ca1970b5c1e883172196358c3f58751202e07ec0c581a90816459c7fe87810bc618ca865c6050e3943263f786789ea309cc6be4edf94a21b8c5264c7d89ca27b463e4a1794820c9c5128e150642285c40a88011ea2296401990cb14850a4e16f84030526099c1ba429385be0b1c1498374942f28940c98a41142e3d4420584071ea209c465f90d11dbe1f9c52c4edf9ea200cc76f8a429ea30f441e28a590066290a50bca250326285c7a8904ba09635f27a8ca2503262f4486480150a46285c2df8a4114ae3d4420383bd07a20f1452c8a431a1e25545ca87dd0be639227a8ca57144a064c5e890c9002a148c50b85bf06fe27b486a83bd07a20fa452c8f5122f943560b18a250326435420550c9944a285c0c983cf2192101c205816321ab09c41dc90cb85be394a50bc19317a2285c00a80eb03263e8486b504b8752412a864c193079e3a642f487170f912f4615e912e8cf3315c33c8bd09a3f0f4468f86790fce182485ec299002932662f28c98a1670e9c40687d29abf409c8148d5f0029189661d834b0d360b5c67d80ef200238347e886c303623e245fc862520de15e20efc65303bd42ae2df859ea15303541988302a1471f0c18050a1880e103414b82c6a10b0cec8804e3d8f221e4c2918a131c7a1b4a6b9c74d0e9e0052399c7331ae61da283dced70af141ce16c837a8d431a84556506f8f4a41b6368850b0da93b5e2a3854501052f3619a8bcc85fb1e947ea82fd1dad3b561eb8ed4a06b022c04683e4935f3efc4d78562a0672a9c5558aa108de2a8a3abc7571ac531f61bb8c7d02ae01a2818cfb50ad23b8c068c0d10105378e6f18adea057091489e50258e8e0efc3ed44d1902a134272fc6451cbd40561ea83d3002940163fe904e9f9b150429f80830f4a3ede22785069db7181c76d4fb5a0e243827d9c1730c5d3ebe340867f03ba11440344fab81b6179c2b44fa389be1c8a7b8c27703c126963d489a48d67341c51d86b315713da61e480149ecf3e245fc454b80d20afc76445498a9615240414f5f8e5e2baa5aac3411c1243045aa4f4589c615b2780d09507921022770cab90b862b1a74cc80d174a101a712caf1121a2bca6ecc407081637649274e0d8662394a6fcc63b15f936be3fe86050fd5116602384589b1f3d7c0bb4cc5998a18b25afc531206d0bce2c38a2a829307040038b5f05e605247124d638c322f4630b801485231f6414887dc978b0d345e84b1da04e005246dc3e30029158e3e685eb1b9d10be5e288da810f1b4c58e8797085e148c25940859afe158c84e4083810e021404180149abb37fc5b6d027002a0f546ae47f18c0a1fc25b4c3ad0f952c7e6d78ab092f730543a284f90d1d24de3f98f41135e1f2a00cc019073d23ce2d184c30f75235668485bf0e911c3e2e18d0888b314ac351848e80730b143518d8e80332c7c38740178bca027200ac01500420ce46b140158032005400b8df90f5240c47b840218032005c00a90311d323c0401c802116da1ea48bd85f316d23b848a28bee876b035c0c7810e807f3d1c2f282791e8100e678080170032005401f8039206225ec7a289370b0223cc706917b0d2a3d8c2f98b69202a11641da80650af640c474c88d517de1ea48a24f638a5612327a2c53b16db005c8d048d58e561cec6fe88d492f73c0400b8019002a00fc818897b11e616045b6497b802e006400a803f007225ea5b6cb6d126d3cce2f28ee89dcb018c11e8f329daf15ac2708b569d8b302c74fc0db128d256616b89589cdf01242484d278c5a18d4662c15d032926ee287848e932b126c39e86be8e8327b40b186550d0a13842118cc500d11af629f84490ada27b434241ff8a7626ec35e87ab1a4e37e422481ff0e81246648c8994815b259405690a09bef37dc57a4e59957e2b243718ac29be32a642e18a8a9bdb18143164d83867e399c77e80ef15f20b842868d831ec5378e57a851b0fb12dee0fb8b7a92db25b481583769a7f0b9469f4b55a45201a23ebc53b0fae2d526eacc191a49361e40187b29a7714ec2b5910d015a00745aa92570af50d3e408834e93eb10cc8178ae08d432af4350858115e51bbe37789f48d43242c3508d871a762bd26c3cabd0b06352451f46a195ae1a845704d3b957a2b5c5778d3b15c135264028e2c8e1f1f343878d7c8d432af4485863b16ba071c52c86a120d9044e07781128f87077403442e785ce1f0a68dc45f08c22c1266fc7a90a8a1fd418046fb900a0e7e3e587c9073e35f2324cb850c921bea657c9ed215d088e225856e8443088c11082bf03c931661e78b42819b2b0455f846f158900f6066803d20012e9e5758add009a2b92017c07d005d2e3e04680890572088c5fc8402961307340fa822095ff0c9c16790049417242466781c1153a2ed431e8c85192a00ec175838d113220f473b8f08940714142888634938f14c456549af8bd226a24c4c53b09d9121e24387a7008e) (ReplayFast.packedGroup 6 0x40ae40a90c1080e10140c882c300d1409e6b187eaa047408c0bc801aa0473a4c0bc81389f07062c7c1501d9c923f468fa8d629d83138422a4c15982a1d1476040179012005a7dfc74517193d5e31d8909176a22645e982eb0f79197e0c988151789157e32f855e9e2f27a40414b6781a61eaa349c69316cd07fe32781fe9dc7256425389051dab19440414d3b8c0a2eb480e8d24995f34ec6578fbe8d3f201434f4ead8b8229ca33ccd8b0cf13a6e34c8d288a5b14b40458503241939fe0698c2a9b4307046d084768cf31fcc3f8867897ef064c19b840a8cf32fdc3f9867897ef1fcc30287e5216a1fbc5f683e317ee408a3f7c7f30fdd39e626f81769c8f18142ba4e419dae400473281f7182538c6162852b0d4600e43cd87010e221c646058c6709a2064470bc5111d36102415280149c2707646be4e039c0607540704e0d8d1a38c26f1c47f1a11369e16780c305ed36863ce87a11cfd362e3f98d5e9b07270c7d74d5d82d605bc8db4d05a0e2159a67ec5690a82033a67dc52d0a02180c6924cdf9be6164c3dd42b58bc641c430e861f056902d603e80b48c93000c32447338c761cca669c0d3241532ee3d6802a996f05f47ab49958c862652627c2e1189d310e097909e96b33b5c90c4b4f85b643ea59bc2d7215126de03e8cba8eab0b7c76a461985ae38322a0c53f1dc50b8e03e8e1681c314fc17140d385c20382041c0d3010504a60948082825f04bc04140f381e6020a067c0cf010504d609a8082817702ec04140b38166020a171c541010502be057808281c30b8c04140a38146020a00ec01d01c104e600e81388037006c09c445385ae114c3aa86190c2e2fe418c89b71b4234f23aac755166e0b5c6c58318966f0f8c5fc4755811a151c2d582d71c261d523faca2f14623b6451e47839be22a323aac4530af1151e16b84531c1a03bc80083e1223a15e2229c7a50f5214ec2a38ed70a8a1d5418d83190e3e1fd41e883db22ea44743c18cdf120a31245ac8453212e2cdc8a847839dae1ea43aa831b063245d466985470a8a1fd476b853b0f4a40146258c4288a72d3c22990970d0a1e0c8274c43a12e2d3a3aaced70a8e1ea403e80f50eaa0f6c80181b1210606ca3aaccfb1dae14ec07785ab19a6461c07a854701de15c476b853b0a8a1ea42978cb70fda22c490087551a0a41646828c43064e0b2c84d8cfc9a0b289c51a8a25146e0b2c7fd909a996f14ec1e891488e1f11fc3874bf78fe62fdc65b4cfb9dae14ec07785ab19a6004454b4cd39b5a044a621cbd915b92c760e7821b043a1a74025428b8e0e0a2c54c451b8a3e119c24541598bce2d5c0ac8e4685171c1c1458af11386146c29d85e716ae3ba406b8ead1555146e3838abb0dfe0a2c57889c30322146c40085850b0228f45558cd301de340c86780472369146e55d8585147a2b7c58e851b03222bb436c8c430c6218dc2f985151a0a378a621c1611cf12c7620f90271c81283e7e68ee88e1720046ae467781ae179c62144ed85ce30aa145cf7b0255053e7e684ec8257270c09585e71f2a053c3838a990dfe270c0958fd10e1614ec818828b0ced23a6531803314f119de00d85e70a762d5c6c18d25220a0564280862e8517193c37f812b031e053c8858fd10db217cc23f8da70b69063e29d8d2c82a3056c0a8902a829f270c09583390a7626fc33b87b682571c1c58e8fd10e16270c38486ff025646d467d8a988257442c383812b1fa21c2437f86d9029e29ac5318ed314c2170c7fb8c3712ba0ef449a876b14ba0aa419c88130205053e88586ff031e44340a7828b1b5a0ce454a428b82561bfc36c864f006623a478b8049051523a629785311a5a29e2145c7310d323c5c6d6833914562a3406385c31fee0a2c4ad851511d2283c248510d831e3be4545418f963a3f4438589c30e121bfc0c791e1151633ee19c881303224254850418f8dfe2734885812b1fa2270c36c864f221a22f42e18ff712b625744aa8cdb126a2e540c78033222233ec52181131a5944468228a3899f71cc4888418f946a063c67d5111828e1dac155814f117314640198c370fb205bc1e188b900f600dc926510d8b061704544510b963a440e2e08a9aa2032a342988a8a9d6f358c75b8014a1fb03d40504b1d8ff21d5c81483e3163940c62f39030a1f707540dd47578ff21fa43ab87e69fa30b5c1998fd10f6d43de28d8ade96df26dc458808282571c2c8a689c30a8648f42fd8b6f0b6e12c40958082a1e3073c91a4b6f8c9e2dba873ce4d157943860c9862ea1bf0f141cb900f20f21f2a848c317052a19e22a9c79d0f76154c331507989ca101c202815d04e601a2829c7a7063606d43614671822619c2822c1411529373e31886370c1214b26c3c0d923bd2c6e08e8b1a9a771f342f78dce93a30ebc4e84c7b9b460ec6653833f8be62dda17fc15f04ea0bfc1d840b585be0f6c47a87e70a22449c3ae9079053e21cc1be83a1016a04e2089cc7b1dae1ea419f8113189e2732662c74b1acd044e29d8547067e044a63dc5c110052fde501850519892dfe8298a3e913b41dc8228194900714ec2448a8a8faf126c848469f861622743da430b90062dfc4018bf51f86200c71687d71b0e1a7c5fb8a8b0a761ed41858d3a8faf1f5c63d50cd8bd22e9279ac01501d60f3c0504f0b8302433263dcd870d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c5228a5d0c76071c165842e8cdb0dd41ec83d700290cce60d833305ae19b480347e981060c0a3efcac50e5e2b0a3d8c7b1239a0d2457747b1a39a1ec41a48ae88f634734396834915c11b3656f8aed0e5a2b9a0d6c1ad15dd020616f80810a7a34b47ad9189026a1d542dd8b0d002a35043664019900a0062365c72f1fb11af629d83ac8d571ea42b343ad81de14347338bff0c060052163c3d1066e064c5fb840704e20b1c65f85cc86133d344b64055860a077402a856b060611247d64305860a0eb418446a18196001c465462b8e6e17d45f7462586422d5c2a08c4f019d0eb63d386bd1f590d466bf83ad06a115963298ed486a317bc6bf8bbd03ba0d4418384bf8f4e3eb4208c4490d090d466bf81dd0bde2ef42b28685097e3b521a5c0670e36404a18ec65101e5085610a880510260b761a490628577288c7ff8b58842b1ed48eb87b282832bb483e8ae68227044c61d834b1fda050429d8fe71e360364315861d0bc6353c6714141822605041a482151fd20b744e682bb069603bc5e39001206a3d9a15dc02d1fd23fb461d8805069641141a482d901de2f1c1ec90010c4a1b0c1de801b036241cc1bf82bb15ea2b7c3fd8ae685772a6c8e68783143d08560898fed06961aac109cc4f1c81044e3d88113100a402a089c1130fd2084c2868e650c062ee2109c14115323ab43d883491ef205043f48fdd06a22dc408990450a1a03bc57c8e650d963cf42f98603042a30641098015063a44241de8b43053a407c36b84110576256c4b387df0d411fa67bc86ab0f633de47f489cd022638b43d880ef0d97311c2bc43498ff20d2434986cb0f6a1a643f48c3b02262eac0838802913b172441e48038c0a15d465c90768fd3237430283490d961a643fc8693100614342ba889d0a02349a3abc06920e218b426d85668ce302ec656434993361fe430287b5069219c4045851f1896280c08388dd1a4d19c630287f90ce241ec8ba87e88ce31b2c3fc899b137619c43f880148ce3449c0bf875686931fe44cd86cb13761ed430286ab069219c24ddc6050ea61d443bd80150c6a05d46e4499b8ff2359a435d10721b2173400a47678f82165c35f42bb92120aec545471d8316101c20583a3058d1b8e7a6856a8bff26ec3b045a18a761ff430285ff175914363038fde87e30cc44d943b580ee3bfa1b4ce650ece2be21a7c0650a5213840bb4345901e2fd203bc7b900ee0da20a1c7910f2e0b14356407793961b641a7899b0a563f4436c89cb102a266c29587b909ee0d143d78943172a050c024834f0be61eb46fb87d90e5645f43c8858d057a00bc72c8077215241c431b921d03220054034850d13b10d3e0a19031076a1ee41a781432062272c40a86d90a5613dc1a287af128a2ed41f882c317510fc638e881507e200540c58cd71f0513de40a82c510d50d3e4e588150f5a1b8c6ad86d90f7237dc27b8edf068a1ebc4a2894b12862ed45988b950bc230542d0909f0a563104161858d0f361cac0178bef0fb61a2c72c8c3903d60d3c02785c91f4a22da620c9cb0b42427c0a19031102a2ea65d48585215130e63d686d902de17dc3ed8e590e5600bc3c845898dd6368c7868589194d0d3e6ad86e30bc231047e2834f18721cfc5674ba9a0e23ee24cdc5a1213d21ae295904c8b43050c2c3903089ef272c0a1903109ee16823f2c3351f2d1ad62e48dc68b43272c16281432062205436c879b0d460ed227bc52b076b161c84f4143939620540c9814321520ed45c986b51d42392416185bf0a4613dc2d09097178916863d689cb0db21ee41a286ad1a121e4c69c837f054a102227bc7b9028642a44e58815076a3a8472485230b7e1ad416181930e3a00541ea8f83178a0dfc4cd43b58326272c40a87ad0db20ed46b182bd07a62f142d043b58db2272c40a81930be6050c85487ad0f7237dc27b834517de1cac1da86370f03163483843b5902a14a429585230d5a27343c982c3057a01a400a8181076913de36c89cb102a064c1628bc50172425a0a1c7e50be6064c4e588150db21ee42fd8e590f0214ac80e8df700ee25544a18ed90f5e0dfc1908ba9068901de29885c31f8a272c3dc8b9510d61f643ee829100ee1674395816909ee00e41a7834502851f964e5881517261e062c0909e8d6b41c475045a1a3ea1d4c29586ad0f250fc629183f08b3f1ff46b68d630fc910760c588150f0214a47804143809e172468481430b42167c20e84f70d6a12844eb8ece9f8b1bdc3748ace87e31ffc1f84d398f2637943b046e3959a1b8c56c499b868a3422408c2c320e10d3e1a78acf0df2266a1a7c6eb0dc63f4a1a2c811069e0b5c8278345064245cc36c8619200226340d48d39200218644c681a9210603bc16b8fc507d20c027e2cde5017231243564c398dc61be45088e0d15b10d3e8278345069e45ca408d059209e45cc76f8fc5064a18544088c38a1532ad43718ab0a13f2a943718aa0a0b3413c190917314ae4164537832522c6185282cc345209e41648415097879a0f3c00a4bd785ae2f5a841d0ed0c3141668419059068a425c8008c4903ce17cc8a9509781de0d12841c34519de413a82cc9cd068a3ec4827ceff15310d161a28eff068a40c476f832906d318541b491729f8b3f145324345a2e6295c51e8323065229bc54c83450c2940c651b86e31465) (q (ReplayFast.packedGroup 6 0x3e3c12b8f2f06ce2b3405286470c8a208c006886110ae22242d385779db2032a280cbb5070a1efc0a58de1099e00942c8888b059613f423b88251082218442b88890d4208c42e18624882b02441c28bf31aa208dc575832714722a54165841505f106763d287a901c2073c34d914e812316444458bf3176a0e141658de10f7e36f473d84cf0a0215342bb85c90122354417c8025104a210442b888901f61a82048c57711162ed41c284790ec636f473d87bf1bc2133c2c885c9004e21044448b6d0b3221c428085bf17e60b2c44c819d03fa001460d80908aef14042a68bb5070a1efc6f084cf1cf616445f985770f06009c4e583251b863c224e5c5770f062ed46f086ed070a1efc73d8dbd11162d8a4cfc64f1dd515de1aa8bb5046e378436c86ed070a1efc2df85010a9a2fcc1658ac715a600bc65a8eec8a032ed42c882371396268c23c8763157215dc441885b06ae2bcc28083850f7e37844458bf3059600144cf82f90aaa030c31288990b4e0d924e5c501176a11e43b18de10dda39ec1c28dbd0f7e222c3c189cb157a00145b1c99f028a316c5b6819b1d9a221a4cfc027176a378437683850f7e133c73d8dbd0b22222c16588251082335c4308871111222640e58b6d0156267a4e5c783004e2ed46f086ed070a1efc2678e7b1b7a16444458bf305960d5c2bb884110b6220c4388b6d0c4a0bd419281cb000e267e0cd923e8c4b2ed41ab83850f7e378444582cb0aaa030c44c812302d218923c1cbb5070a11e43df8de1099e39ec6de859111162fcc1658d5105f20c9c012814b104a210441e886110ae222435085550186226431285a713ce3bec57045a7877e0f0477b85a68c4b3fbc6118cbf1ded14065da8385046e11e43b187bf1bc2133c73d8dbd0b22222c5f982cb0b1e3b642e48ee1157a262c4e48825108220f442b8889000a11f46a882f9064e1a8223ecbb5070a1efc2e48de1099e164444582cb1a62267a23ccbb5070a1ee403e847d0f7e11e43c141a5834a3fba23cc47908fa2a545da838508f211f43df8bf300fa14043128dc30b220b2c5c08de1099e2d8c130854d10822224412885705ea02fc0de888b1b7a1bb4350858713952db61c282cb06ca316c14481a493972a3c6568a888c4b0e143df85bf1bc21ee41748e15064e2a543c18a2b0dda1894547499f99ae2262280c237152e11f611b847907a62ed41c28aeb100201f4302870b15ca1b743e085bf1dc214ec2ba8ded0ace11f4280912887a730441e9880116d90f4e5f9838505962ed44cf83d305ea02fc03e89ca98232fcc1c282cb176a267c1e982f5017e01f460889cb8f7e16fc5ab89ca982320046ff43d390020ba41908325064e285c3648d6307a60ae42058193205228da4cfc80108f22ed41c287b905d20d546de899f06420c941938a5314720f440c98bf71bb2101c60f82bf18660ee46b18015204e28360b185050c65267e03e8479070a2ed46de8ac513b6267c5f98b63125716445da83851bc21efc2e48a0d125528165da83850f7e16fc5024a0d899e164444583850596192c698889888f311e4305c7fd219118263fe8cc488f330445da83850f7e378426786d90ffa01f42c8888b059626144e08a8d113218e423c864b15261b441138609141a0d8a304c2cb070a222c3fe8bb51bc21b6460884790b221efc2678985138201f454688990c962a4c67a87b90f0616fc304860b242e284c07085668c97192c3758ce288f31d2c23c8a9298232ed41c287bf0b7e1ff403e888b0f720b2c3c18a8d0b320d943028bad077a37b43188daf0a4605cc6084d4f880a44e40814b0593be268c5824b1b846e268c4ef859111163fbc611822b02362c6a6a1c93b15b9350634b82c5066a0892671c88b1cc21ae46714d318b3239dc0cd8c5a99eb1b4c1138cf506c5338e714836699af0984875819c846f08dc1a491028d37089c0d88d3106c508de2e08cd717e62ed41c28a951bc236f437686d915262a3c3278237064236d4019423785d22d8c0de86810d3608da66bc5c119ae1a4c5474cd78b82203c5f98f39148a3a2c4b94cbf80ea048a2c8c9f90b22170450c4cb9910e08c265ac0bf05f206f477586870c9e350a502cbf31d21197636c8de08b2319745008f250b7e16444fc8325064e27bc35e89ea8b2319745008bf30b2119765da8d0f0b86281432e802d143119762e1858513d60824502419d8cba0672656c44f0ad615bc3d285bf1cc61a12265c4cd09961f02425c22d1095311e2e48d089883203475c4c3b857a20540c990d1081627b487c498d85ae40044c68e529873110c511856a986b27740414c1ba20629641928af297eb1ea40308ed6978f0e0c1184bb985ae45925c8cb910ee11c9633f8cb50e492eae1688cc8965f1e9c1648b2e97533acc2b34b719dae1432586c0cf0ad5261e84b89869337007c32b87f88b131ba42c448b99df21d6e3ad899b1d361d6c88191cd005a297454c8a9515262a3454585c30dba34744ad895519b62e544fc8a4515221cfc45c49d9986a3fda4e5cac30b862ad24ddc525089a12424cdc64f0d3204ac01686810cfe252422684450ff125b606c805491bb0e1479547fb8a521fea3d9cd2d05be277407082450ff241bc3d948cb83163c023fdc5e302ed1fe636886d50a1612ca3d9cdef0cd910be3d986991d5a0c847168a912202) (ReplayFast.packedGroup 6 0x344458fef1846066c2cc807480e708dc0158a9680e3181c00a402b846e024403889df00e60034013859111162ed41c28de10f7e098426780ab00563fbc0cd80cb038e3e3c35c800d004e2ed46f083850f7e133c130859110720b2c49588991cfa3c22065cbb51bc20e143df84cf001a09840138591107a08dc4ef82cb19ae11f403a8898805700340138bb51bc20e143df84cf04c216440398071015620944538857046e03dc5f982cb0056335c19582f5113215541c740ab846e0244575888b17e60e143dc82cb05d20d5409e81451b860d94190881503260ef44af407180e6222c5f98bb5070a0b2c17487bf019601c40a28dc301f60d9450b83bd0cbd01d60068bb51bc209841c287bf099e16440138841111220f4437882510c2222c16581cb192a08c4055812300ea05a40d24071801a009c5da8de1070a1efc26782610b2220944308839019601cc44582cb05d220540c980fb19ae067444c8a17178a0ef47f78c23033602ac2cc8f09024601c473e40cb80e602444ed800504fe08245624073812208dc0398aeb13b628e4002827f0b0a2ed46f083850f7e133c0068261004e16445f982cb064e37147844073801a08dc2c88385059601cc0e180cb14762ed40de81c715a62fcc6418ab906460bd405f825d1b8a0d9c20a8f230f81126637f899e882b1b64374849886cf2ae44ef80271d5210547268ac6819708dc0e1807306ce1ee4174835514aa205419a80ca89333b1c57241c380e60d9c5f98bb5070a1ee41aa87bf01f6070c23dcdc30339070e40a82e90642032c50b419d859616440068027176a0e143df8de1099e335c44c852f04c22fcc17a85551e1209fc50289c881f700345da8de104c20e143df84cf004e02442c8888b17e60b2c4a98cbb064a308c17a8dc31f1e03ec2aa819c80e7003401380910b222fcc5da83850596070c6f087bf099e0984039895319760c946e187af1f1e2f8424c4073846e01cc4d8827f005e28c213fc00d176a378413083850f7e133c013859108fa2272039c00d176a378413083850f7e133c013859117e60b2c19385851b8a1404784883d00e611f20e1c367001a009c11b859111162ed448483850596277c51d802f158e070c52a86970d462b4c5548add0392070472f863b1132327473b8e29110e20f411885c91935070e11b800d005e2b1c2c88bf3176a0e1416581c706462b4c6e2825d0d2a15dc5548add0996171c02187c10992130c0e184610bea1d1443288cf08f5070e11b800d005e2fcc1658385038e2b4c5da8ac70b220c8c6e2825d0aee171c3e086d9037a1ba4572864f0d0a284c0e1802713be06fc56e8e5f1042221c4458231023a207434a8aa9008620547968e5d160a3fbc13e827f0e8e089c00a820d0da6062c43c877b172a1f842f986348aef277c0138ea9082b397c56e4367902a148c1b38415046e277c274808b001a009c0488591176a0e146f087bf0db2133c130802f158e172471d8b1b15ca3e3c6b981c70f2e0b1452a441589d200340138091046e16445da83851bc21efc2678261005e10542a68501136228c449585c91f1e20f40e3847c8a0300345da8de104c20e143df84cf004e08dc2c88bf305960c9c6e287af1e12252c7908b31078200ac71d83bf19ae17847354415801a2ed46f08261070a1efc26780270b222fcc3dc82cb0fea0c9c2c28dc50f5e27245578e3b1e410d9e2918815176a0e146f087bf0db216fc3c882578a2218b2012c193004a43420cec5991e11032e16290970816353c0c584f7002a029e0258d36804b148c6f287991bce27b43b9400d97e60b2c1c282f9004a3544048859111162ed46f087bf099e052c006865b014e032c4128f8f10c2215c0ce832711321ae41b1836702d202942bb8122833b0b2c11b80a70b2202445da83850f7e37842678bf305f20094006865b0296032c6a18f8e81f72ed46f0823711160b2c44c802b0d723fba065cbf305960e1417c8bb50f7e156c5f982cb070a0be44458bb51bc2095c1b380a502323cbc0b483bd0dd6029c00687bf02961b6420a80bf1aa20c8417480fb064a0c9c44c8a17019618e4428885b0246163c0ce8a2f0cbe2a2a0e7c81517ed067634b8355033a1a0433f81cf0892034c05e80e7208e28dc5158d73102a38f207dcbf305960e1417c888b176a378412b8367014a3cbc3df814b1aa211e411b8af3157203ec0658853114a00ac19540fb882a2ed46f086d9001a08dc3758ae50c9e303c165888b1e5e11e45798a97077e2fcc1c282f904ae0d9c052811902d2029c05f8d510642164407b8323009629546a08697033a073c33f8d3715ba112444c86470c8a034c58280bd09d2411c00a40a797e60b2c1c282f9176a1efc0a585bf1bc202fc6a882370b22222c2aa80a701f6095c797836702d21664091885f10aa032c1938eed158d03ee05385550a5e052c2df84cf017e0094412885701960c9c2b48ab8801b2fcc165838505f22ed43df814b004a35440068555014e140407d80ca8a032ed41c287bf1bc2133c23c859111160b2c428885710b6209427e82571e5e2b5c1b383c10b32048a006cbf305960e1417c8bb50f7e052c6f084cf004a354411b85911132003419380c113be2b4c5c28f8a801b0b2c44c8bb51bc20ed43588bf3070a0be43df814b099e009404884790b22222c28089cf15ae))) (q (ReplayFast.packedGroup 6 0x2ed45ca87db077a309c815840503160dfc6b987bd00ee039634b8c0c81bb1a744ac40999c360734070409781b2386c0eb90da804327e404989ef004227f40a285870b0227ac039c3ad1401008604989ef004201cc86289ea80e7024c4f783270b0a27cc50080730a762f92010c7ad012627bc2a284650a1a2be42ba89eb0c060c9c010909721c627ca04ac0d308861aaa049c41b1432024c19489eb13f20c944f9817f1ee5024e4fc809900d601b4028806f009e014c73581bb0e76284439580970126106c50c8147046228743d7894b10fe08340f381fd012a0cb44f980dd01861bfc32789f705be0f147058c170d9e43fc18f80f3048612b400a4095848227ac04b8093083628640a38231143a1ebc4a5887f041a079c4a68859034a06f404a826b13ee030c4f982d7062e0c6c07280ff017e0f9a135c2df2111090604b8093083628640a38231143a1ebc4a5887f041a079c4fc8337200235944f980c313ed06ee04c841b14321ebc4a18b950fb60ef404b8093129621fc10681e703762804120858513d5090688989f88377106c50c809917de17cc733853b13d601ac036805100de013c0298e6b012e024c20d8a1901321ebc4a5887f041a2fbc2f981e7166206940de85870aea15e44fe845d08ca119c07a8689194e034c07980210c72284412081ba828f0264035806d00a201bc02780531cd6106c50c8a150e6225840a34231846231c44f9426185ae0e9c8b2423183fa0ba4118894b10fe3aec06e81bd1012106c50c826113d61c4404c87d501de09ac4fe9135028a0da4342426b8e2214ac34a8c4b1cae1cd425e42618b0e16144fe8fa9140108c620d8ef2813302641188a1c84a70cb413090ca8133106c50c8099142a288412987af06420ca44fc89eb0ffe098662b8d6303262f42129ca210836286412989f304c20ca44fc8cef13d5098612989f3129621fc5108097012608340f389f904bb0b5c8064253929621fc04c8a151442106c50c809701260c94061820d13ee079c1ed82df063e27e43ff8f0b1fe502661188a1d144227e43b1841b143207f4400809906520b1c4f540998836286404c870b142108c64fc8a2104621fcc44083a71afa17a43e5827722cd08c64f9841b14320c940d289f9038e24fc50441c3835240020dfc5850bca280204cc09701321b740df417f82fe340c4fe417f8b02161c0bf41a5834a1eba0dfcb910f5d06965c48eba833b09ac6be419b888615aa0bfca0101b227aa0a2c5810a762802091ce55055d03ee57a8e270831032e51f910300b22bca061c0071f7902ae041856880eb0b5c7f240739f5a2d52017c18b0c5235cc8be402b8682213a013c2bf00d10096034907117c50036390871524a9001e1c282cb176a2fcc11b8479001a06f40038af3004a296460d895305ea2b5c05f802b004e323474e8a3f157a32b44e686ba804f00ac5f98385059611e4003802518360bd405f823715e629644a98ad7001a06fc740809115de279c01381bd0b22225c5da802f00e620f473b889900ea1f042df85c316ae2af203ac64b1f1d01ce2c7881518360bd405f82e90b8e1f0436c86e909862ba40398abd138e47ac2ce85f30b022e4c55640738c9e32b455689cd0d0a11242c38a3f0326043c29d8b5701ce03b486d85e7047635cc1618e0522fa13fc509402f97e60e141658479000e009460d82f5017e08dc5798a5912a62b5c0488aef001a06f45da8acb005e01cc3e085cb21cd01ce374849915d100be23c800717e608dc579802514b2024456583850596306c17a80bf001a3a044f38591176a00bc3e090e7004e21044938839037e39f406188990c923aa2017c00d004e2fcc23c8237000e2bcc0128a591d02164441c83850596306c17a81bf13ce3c2473e80c311323e44754402b88f2001c54d402588f2001c54d84790122001c57782c5005608dc579800d0b22222c165881500ea0c841938a3f0cbe425c1de80251fde308c017819b04a62b2c08f807280eb11e4048800715de0b1400681bd17e62ed4484838505960bd405f80ab00ea2b5c34b80cb147e012c063821f157a2d5c34b8815058a41c42f3871516a23f8c86a8de50c99032e23c8091000e2bbc03a8ad70d2e0e1400681bd17e60b2c17a80bf102a0b1407d407588f2001c1c2800d037a08dc0488aef17e60b2c17a8075014a02fc40a82c5005616440e481c100e6032c51f80fb83260d3432f8025043a2fe40bf811081970b2c11b8479001a001c0488aef17e60e1417a8909176a06f457990f3015702fc16284f70d461b644f287c1147e16fc0638abd195a2b5c4fa856e80eb2fcc1c282cb05ea02fc23c8091000e2bbc11b8af3001a06f44458bb512120d941de865f147e031c55e807509ee32b436c8ad70f822b842df908d205d01d61de865f240d01ce0fe89e7004e242401786970d462b2c56b8aad15c2206472f8c9d161d00ae23c8091000e2bbc11b8af311162fcc5da838505961efc0a28dc306ca0c9c54d83bd0cbe28fa003cbb5005607f403a8357000d00ae0398bb5070a00ac3df8bf305d2385407d847a80eb01cc5da838500561efc2df888b17e60b2c0fe8007028a370c1b28321064e0ef45158efd1515001e5da802b1bc20e143df84cf001a0984013859111160b2c4128cd710c2226405583c1138209fc03a80070c1d02ae5da83850f7e) (q (ReplayFast.packedGroup 6 0xe411847302de15dc43a854511b216443988df32092000c4ad895d19b62f8449a8ca10f5e1dac0cf820303dd000e3de87bb029a09542608593097a000c24f46c792ce25ac5da891f126a1eec6f98769098201121b3c8230e6223844728367112a1f645f7882b1796259c1018bb5123e0abc3de8255209111ce41186430e621f6c61b8f7d1732234c4b4896712d613042798cdb176a247c49a8ca10f7a41243b5876904aa080c23986c686cf190c463855502de3df41b384629047190c398884512d6355472a828910464892422c731126a2cc43b5828119412106398894b128624d45ca88399caa1daa3d8c7b1107100f6328865300791c4e389868680570734015483f84be20f60a6860e90770ed43dd48399ebe2b92276cfcb09da310a413c53d089213b48964825848a3a52411cd47126120866d88ab2903b1664245402180422c1240dc0211f1d1f5e01091428b1300842c44035804200d43eb4819806a008445b4813804200d47064803806a008445946ef80421bba0a4c02102911fd601a80211a351f3e01a8021162d1eb6010803514151e66010883a8f0700847384773806a23fa02fc021006a017a3a3c0211ca11d1601a8d768d73008401a8eca8d4300d40108e288d3700d45c2405d804200d402e464d806a39da325c03500421f3a147c035051d192601a8e7c8c4b008401a8e3a8c1f008478445e1806a20722d3c0350042393a2cfc0351041166601a881a8b2300d40108b028aef00d401088488aab008401a88448a8b00d401088268a0300d4010883e80f700d4010807a899f0084420405b8042016a265c021107912f60108b188917008441c447d8042397223dc035004231fa23cca4f149a11bc529434f869e159a20dd07116ad0d3e1a78454882b2a3c6678a9287cf1a8c24542bb9f5a0aea1a1cccb03c10ce6811857a852b0e9c850829516d10aee01e83028337066c1a14295881a09cc8504209832608247d0419b9f5a1ea406c819a84a720043028630841314ac7248c3b00e3180c03841279002094c163403593a600d41f387b50672270201ac9df006a279c00889c0822b180c73240378676313a01ac2bb024e03bc6258035002a14343d48c6d138100d615d8295024e04540778035006e08243d785f3129639945988ed708fa1a4492189db1bf6275a104c3e7006a20ac5f789d70e561cc44ed852b0d2a2642093c035138a16044e482090a76399c678850d0be6180c60c801508d6049c78d8567137e26e42df85e50272278c684882b070a275c3aa89bc852b0aec01a8037139e0a544e28581139214ec733850d0c06049c6ba42958576105408ac32101de0f9c62581270312181c08a8635090a15f2093c0ef07ce005420d8619024e444c14a8bf68837425c4e04415806e00d46ba42bb806a00dc4d88415136a0ca415d89b90b0e16144e289c90a76106c6ba89ce88373eac7d4844f1dd23ed44f1856b0b7e07742b28dbf19fd0aee4d88329136216144e4853b0b0e27141748035006e35d43d789cf128a252c799844f1dd22ed459889e30ad626fc2df8d0f0bc20aec51189bd0c72253a20ac9b1006a00dc20a89b9064e35d44e785870b0a27144e4869d0a76090482b8f33131241a42278ee90a1a3ed461c89e313ae194c2df801503b21a440798687122a2ffc38a9042882b10542c38585138a272482b90ed1381105619782d70632438c45880f5002a3b5c6c980f287cf10544ef847b1372270423c84bd139e20044f3873108fa106c598832112d61f6c3ec83bd0be60f9c4da81db05ae18645d790e3116203d46b789f087cf0ca41f344bd88f22704406880113c611bc4f3447988f2270224cc1db24a20d0434b81db058a089448290c1074a1c4c5a886870ca24484226803d009511ee4e0847b1002279a23dc41513be270423d8321064e26c46b289bd101a278c003891508f211f601a8037232511ee4e0841b08f320544ed441b882a277c01a80370e623cdc3d74415902627021f3c6191361003e0ed800f0d0d0eb677881d91afd0e3e3d286530ca22c321b3c73b1efa105c469432b848a08f40978125095201a2189c08b0cd90086010841b14310b86396896284ff25144a18bb5172a321c3de4241889e3f344df42318a46379c31642138a460052106c5e30e9106fe400880283771b6c4b141a58d4614ac6b48d63007213dc1628751002a062c7c189ed0c6504a63fe80998b3e35b43a88eb6812715942b6406f858a01ba039c4f71c621c5c5d2406f869a4062036cc7d0f9501ae1bb8053825201a2028d0db01ae3ed2010c02113f1013e0c983350d3a31540238ddf1bd203ac4dd806902be05845c780150a3e383c8704021804202643d480d300a2024c4f7804f062631544fe858100e5013e04c87a901a601441708093009e27ba028c9eb0b0a161c50089fd088626fc61c404f866a03bc626911317fe304a010c09313de0cd4010809313de420418c8317116227ac07a81f7182616146b78a0080430144029806b00da01bc027809913e600841de83c507a2425c4fb8a211cd62e6450a8c3d0a46001c50e8603102a392431681bf13d505fe23389f10aea073476b4147865e1a747714099812627bc0a389eb0b0a161c50089fd0a76143482b801521c6425c4fc40978132025a0a3c09313de0516197821280ef205416289451286) (ReplayFast.packedGroup 6 0xca452580b985ae2d542f18167102a1d2431680b907d622c445fc0e1177e02aa05cc2d716aa0b142028301212e073405c80e11a01066e0c9820d105a4304612819b139922e643d88b3151922de4e68fb0916722f456385810b0a2a7c6818a3080ef1cac03b48af8c763054409487b90f6298a178c66505e21ef243dc8bd158e0c9c518832514962a3442cc03701de3b5c5ff80711cc9209e0948aca901f2ed448486ed131e347431e803b1132154c41e447f917a2b1c2c3858508fe2a7c5578147149511fe45e8ac70b0e161423f8a9f155e251429d844f1f2a2ed47d58fb50b7e377468e8ac2898f22f456387af128a2ed44c787310f76258c263883c829f1a740a74805912a0dd205ac7f31b1602d23dbc0071879191e323859e8f6b22f43d78ac68edb1614518474580fa29e420fc3cb083d1c4e1e684088df71b54368908f0a16405a352c6531f6d0566032815885a706047d940ab81c202aa071c89905a6038a34fc713165d1a662e38698886b10d4331469991ee256c479469396d61932313cc2f0ed1178645e8ac709231614557447f86521eba20ec60521a5094e0c982528527064c1988391078a101c40a8292882b2514048805d14c50ece3fe82bd0eee409a1d8c58715450dee20e863484a301ec44942378d2a113c295820f09220764024420f8d2a113c2959071141e39ba01ec0d5007a2d42105d0931e86384c39a418d869a06320b6c0371dad059e19685290a46425c815412b8a563e8407fcc8f1af903061628ec8810f205434b82c5207e3f8a040c7b90692440c0408d970182021c54440c19ef60d246d68ea52172189a043c34922062a4404085e10f72365c7bd80331d5a0ba434c812b15262a5445e80c10dba3abc1d980870ed103065988cdb12d6227490f4087922e440a040c34922062a444c285e10d26203c6868be7151e38bc5228a89038e010c043853b01022a4c20a873b120e2e545b083b10fc1020640787b50642071c31d8e2d17ce1a4c1a4910305d223ec04088bd1d5a08dc165897310f6245444d820b1f7e2bdc4548cc903d2169c61140878a76203c3da83211a1a29143498a8f038e2f9c1a4910305d20304043873b12322a4c040847e8183203c6868be71512291471780430f6a0c843498a8f038e18ec3b1834922060ba41da86f901023ab411b83bf078221ec48a820f1f7e1d12043c80f1a1a2f9c5448a451c5e010c3da83210d262a3c0e3863b0692440c4c282e919d2241c487891116c22d1442c883111463efc7ce868915ee083c4b98f1308ba117c40c8ead244e05b40b38081117a03fc54980c1169241242cc849704a2122a040c2df13ba02044078e2d1a5a0d3c2f185e720e23fac6e8823d0ad63d341be837b07b209c46b98086810317447518e4d0a7a020478746998ba23a8c29e88270a823f2c09a45e182262a2a296c24317d1126e00a86031a4d12260b08636885f005429186031c910cf600e80e68227044c19e85c10911044e19e81131c590cf61a4842f0d26153419e442f97ce1ee41a491030b82365a211cff106290d863b988e0805b363c26d852c80331edc00c85c100590c2e16983610bc21f842fb859081c72d1466486bf0d820b4424e849704522072016cd4914562a2434f8e4480331edc6a487b71a521a946918a450f6e348c1858a950032348c2118a928033348c0718d290d4a20143da802d00321a7c2174423900a2fec69180e31a521a641a4802d117a11b48818a5d08460b3416782cb1d5a1bec36c8a8f0e5e32ac4838909168a24c43658b4b0936127424b85e10b3e238c443804516a61db2211cd2315220d24881872f100a2fec6918d290d3200b445e846d151e1b6c655892d120e14dc29c8b61168a300c7ce89950845229e0978376904b07d44124113901e044a452c69b0ccd1ede2e08a9880b7011402d88e48ce719cc3d5418383062fe20e1c0d91b0e070c4b2433d8d321edc19e88b890eb1c8443a44238bc23dda0d4c1a903f50b6e32884230cfd018616d8060910b22142c8489d8dba24844ad8cde912b0554811488988d23642440cad715d23e345774875889e0e3c607423b8bda35fc2ed823b1335219619288648a4f1a8c293849090df132c326889890cb071c5d147b3a2fa148c29488cb00291d6e03382c3047a266c8bf47378e6e1642313c80f0eb61a6422784910c4e3e4a095c64f02561eca42fc2d91a15216e2bb887503dd20ce419845116a9215e0bb8195117e205a42acec5193100d611582290069214e0c1903a8f3327a461a43b3926624bc66d8b9518f50c5606980f30d8505ce0b983b302b60eec00d90bb062a2c8a1d6c6db151d0a06140879884831a747ca8241177a0eb2042c08501c1214630b9054909f14ec69e48498c9e360a422c1cd23cd0fc616b83f0905703644b68b4101c1208e1d38c528f8708b4350471388920b9a36fc8af0b210d1e06c834703b60c12363c4510e2513ce2bc8d571339015629d80d906620152260c7c322cd0f861f088da893f07d44cc447381b61594473806886cf1e947e480e085ff155468b425585fe1a120cfc6951de1000e10186430e62067c12a8cbd0006248448f8cdb126234aa12ac96912d6336c49a8d2a8407190c39891810fb225a44b38cdb123e1a242798df2833f1cc41b386c7197a000c491891f12ba24c43dd86df0ed1)))) (q (q (ReplayFast.packedGroup 6 0x1b644f68297157e40e4390429783762b140cd88bd158e0a5c525865f00720fb45184297842e2b24015807714c6071c48c429186fe06ec5628217159200ac40a88bd158e1e5c1fe8d090b7e18da10bc19b03762b1410b8815052e0ae414886230f12102215cc29703762b1440a80ff11b61f4a14bc1bb158a20545d285e90a521c5c3cb83fd0c6d085e40a8217174a17a429487170c660ff43cb4217902a085c1488c0b0f1236ca148c529102a33ac8b4878f1a95085e40a80ff0fa6134460541bb917a2b1c03b8a630ec6085c564880d05222b0c0dd8355127e339c55f8acb0c7a1b6c3ef8297173a3e343d78bef038207244a2891f07ea3f645a58289100506ee0dd8297842e2b2440682b900ee298c45e8ac7064a0c9c5258a3108762dca0ddc2911586085c56488bd158e01dc53181bb14961ebc4a2893f121232ac55f41bb866a01dc5318a7905960a445618217159220343b1819b117a2b1c4c78027097617a414b87df06562afc16d81bb17de0dfc1c0838309de1894463432b842e24fc56442db958622f45638abf0c7a1b6c7c687af1e0a2e74219894300be2ea45574297842e2b240cd880d0fce2b2a148c21718d62b2210bc19b00ee298c4c7829705222b2c1cb8945082a2ed45f98a791c160b6c73d821685b700ac1c687bd06ae1b643768aaf157e038434f8c2a85231c2c14b4217852e0ae40cd8077131e0e5c4a2894b128610545da8935172a29e470584c70db21bb455f864f0d9e1b4412184df05221efc1bf805306ee0b9c16d84ad15f60054342818b1c02086410b840280a7090c11e832b002a129459580528523263c379848b11fa12f42df84ff00f217e414844ff8b2213a476d801489bf090c11e8165002a129459580531be9131e5da87bd0f763d2c1e9c8bd158e00ac4c787d90fb60f4c41c84de87a700ac2e584c715810a5e1e9829689bf12f41478962852f0a5c56543d395861b7445e8ac700062b0215cc07705722b241e98acb131e0e5c20a8a79117a2b1c565802b0a2a2b042378731157e258c36c86dd1586193c36786d109fe134c11e9067212a04960348015024a17f21e9c8bd158e0ae4564807714c620041cb894507a6358453c439780561ed215cc80d0a2a1d8c0cd88bd158e01dc53182b914620c9c2a58a4b10d62b2c3d788e9128a0e5c16f8909127e137c55f88b3195610245618191216e01a22a5c2b91462066c19a854b004f20345d28e99080a0644013454b917a2b1c29283ec857320343b1819b00ee298c19b819317ee101c74c8d1f072e14745658a7900660ae400a908503ea2dc20cdc07710f6066a21dc80d0bd635f42f483a90a95066e0cd88cf158a0b46291909683370a5c56583bd117a2b1c0cd82d11589066e45e8ac7107e2b240cd807722fa1b643d78945176a0f1421d483f8336203441f88cf158a45f407f88dba072302a467c2971596232e1de83f4918f22f456380650bd21f4c3868ac317ba355241fc29715960ef41fa8ac5176e20fa45cc5871461137e2f484df0fa520fe55788bd158e14ac2c08a9e87eb22f41688ac687ab0f1c7b442979002359a0cdc8bd158e01dc53183f5052e0fa40cd88b907960f5453c80150a462b1441f8ac90123024461e483f907e1f3245ccacb0336145414b88bd158e01dc53188b3058a148c3c787891496005467583c91592030c53c48b3855222f45638ac50f5e252c49a8f4b0edd20fe7a887ca83370fcc14b83f50336358c31a419b917a2b1c0cd8ac5077a2b2c168cb991581066e0cd82971ac62b2c2f982c514960ef403b8a63117a2b1c5cb8e3683370fcc1fa863480ef066c562881500ee4324565426f917a2b1c01587af128a242455f8c9d176a263c56183b5107632541688cce80ef066c5628815116600ac45e8ac702ce1ebc4a28943176a2e5413782c500ee45f441f88b9184a2b041de81911e1a3744561426f84de22ca45cc2c50682101203bc34100ed20fe1bf90c10f7a14a436c917c905b1bdc25e42d1991220fa149c1911ba1066e56088b305a22b2c45e8ac7005611bc5cc8abf05ae0cb40cd8a79077e00ac45e8ac70f5e250c5ca894b166220b20cdc8b30722366c03a8293033611fe06f85fc85a322cc1688abf10020b5c19683d121222fdc23f8a3085a322cc17482d1101f1c2c56142d1917a2b1c01587af128a2ed44848943131e36f47c6863d199e32140a6825f0076183c245880f0e8e10dc168877291672b241308ac9127e208e4068c6b16ca208c13b8c66905b00ac45e8ac717321cc41de83c10fb20c5c415c6b903ce25ea137c19b11662aba0cdc32d05ae382401588bd158e066c4d98075060228c4024882b22de130403480e101063dc455f826f105a2a7c22185670b7e2c04562816722fa3d8c62c902a905b22f42c38ac69057178c51888bd10562b1a0cdc32d117a2b1c1d190c120e2066c518882b8a76159c22583ed8b0e2a7a0cdc3a320e243040c980d9105a15bc22589cc805722f4563832110f622e45578a8d0056292c1948a31019b064c06c882b1b0e0b5c416807504ea27ec4e690c120e20fb42928b72805721ec45c8aaf151a0c8416b809716aa178c45f802b108a07340fa8301019a20cc2b28b1d169e0ae485640cd90f60b5c45c8aaf151a2d542f188bf03ea097456580cd10f622e45578a8d064222f4563819b1462) (q (ReplayFast.packedGroup 6 0xc6c66686c28703195c676437b83fa0d4c72d8ca086a30cc416b89a9166e428a195c5650cea3192049c7a506a2114404942e38c320f84077861718910b6e3288410857310cc8174299859e167a148c28d10310a0e1c882d9060e0c0c1a081e084a33b5c122906e8497055400d4217847a35f20b6c16d1cc906be2958d268337033c04183528163038464980aa810f090c3278c1680ef1e4c310879480d70b7c3368053912a0df2015ca8d117a2b1c029872b00d617cc0438acb033601dc4068ac900562fba03bc077117a2b1c0438acb00d617cc029872b00e20a647f0840a80ef22f456380871596014c03585f30e5601dc531819314620c9c5f740878c0a01ae03b887b010e2b1445e8ac7158201ac56580530e5601dc53180b1157e0b8c40781438f5e251448486f112962cc449a891f19561b6c7c686bf0ed61ccc0d786e1082502c60358acb00ee298c45e8ac70f5e251449f8ac9000e1d12035c08700ee092c1288ac902860a0c76e88bd158e01dc5318087158a00ac36e8ac30dda2afc327828311961bcc37a898f146202c4035837f212a085c248854d08a2183c34281bd187e3c4a10bc02b117a342456340b194622afc327805300ee02c410b836d20e2038411e837306f2142c50986e2816322f456390950bc61242035c8bd158e01dc0438ac500561b7456186ed157e0a0c4658a31092222f4563807714c630fc327836d01c202c414884490ff20b9c11e806a85231a142b681bd017e3d3417b82c906ed02c6070806508a215b45118f4d01620dda141c02b158a22f4563898f14f210543d74251849620343e488bd158e09440c98a310bca1242128c80d0496021c03b8251073e23a2128c8bd158e09442f2843b0eda2aba128c80d0c61092e45e8ac700ee298c36c81431592203412587b5064a0c9c5258a31032610ec318424b8db2050c5648087158a014c395807714c625144a589430496242449a8b9503221c345de8ac3157e32ac65e8d55153a1dac27d816f05060944091424b8db2050c564880d010e2b14029872b1296250c49a8b950c4e20340438ac50bd635f4386824b15860ef46aa4143810e2b14029872b00ee298c01588bd158e33fc3d789451296250c5da8935172a39ec3de838d07a5021e0298815010e1dd40dd8ac9028616fc31680530be60a4456587531ac50a46029808703762b24015872b117a2fbc56341bb8eea1ddc40a871718162e942f581910812066c31941438056021c36c88bd19fe2b1a043c1bb0b7e050c5648087153e13dc295881500ee298c1488945176a001c53c82b9042e41c416183930f761e6c34a875b07690ae645e8ac700ee298c0438a9f09ee292c192852b00a61cac6cc901d0be62fbc5654291917a2b1c03b8a63010e2a7c27b8e37149506ee45e8ac700ee298c0438a9f09ee292c19287af02862b2403b8a63128a001c0dd8a78842f178451841bb917a2b1c03b8a63010e2a7c27b8a4b064a14ac40a80530e56209c5f8862c828722f45638087153e14ac40a814316e628c45db8490828722f45638087153e205402985e51afa2abc1d482c30b0a28c40c98e171b31021e45e8ac7010e050c5648217010e06ec45e846d0d5a050c56488150fa645a4294879b07fa1d220ddc8bd158e06ec32f88b88377021c0a18ac9102a014c84b851105221f4c1f581ba852322f456382178bca3e9a0ddc8151ba645a20a1c8bd158e2afc029872b0056050c56587af17de252c4a18b31172a2b043ed816f0c762cb460a86b88287014c3a58142810f22f4563808715922edc7d340e5858a03920cdc2a500e1021e043814395862b0401588bd158e1ebc321802b00a61cac45e8ac700ee298c4a2894b1286001c5988b9514f245ac3448461104e2fbc3ed812582de0a3435c4087902a014c39588bd158e01dc5318a1b0e9635cc5648acb031600ac3d78bef128a17cc003837b14f1014e03b8a63033606ec562821715920a44092808702862b0c37f864f072e25140038a7906da3084367894900a60ddc1738afb0d09050e10b8ac902860e5a14bc52b0d2a1e420a1c1431582066c0dd8ac5052204940438a4b042e2b2440a807714c625144a58943000e2cc45ca8a7905262b2c3f5902723ea188c3be42938e7e190c60a8f0d1b4609be0b78818828722f456382171592066c0dd8ac5102a0a440928721032210241d98acb0f121b6401587af19fe250c2df8b950c6617cc7194125842e2b2455f8293153e0494561863d04dd049603b8a63042e2b240cd81bb158a2afc1498397128a001c53c8291102a0a5c6108143048608f429185290249050e45e8142852f01dc531819b03762b1410b8ac905262a7c1cb8945176a0a4427e8909102a263c36c8dd10f7a1eec0c88409058a292c0e38e8f1d6220f2149c29103762b1410b8ac9005620540cd807714c6263c29580391496071c14b8945129624245da8bf3000e21fc7b78a7915860db474784fd05260ae420482a9040e0b6c36c89130cca3a1c3dd879f0abe20f216dc1e706da308416f85fd00a61b3c32a8e93063d0ae60dd8ac5007214ac40a819b0322062c6e880150f2e1634200806903f612946fe87a7062d0a4e40a82bd0efa0a4c8be429780ee298c45e8e37158d0a4610b8ac903762b1403b8a63052214a484a8a79000e25141cb429186fe06ec56288150522) (ReplayFast.packedGroup 6 0x14f42e885b2806f117401b412382460aca252c65509490526196814880030b3400040a98f4202a2001c6dd000516ee031901a8b1f163c2f8401b8b1e006a09cc58f027112e62c784b8896f163c25b44b38b1e12ca09dc58f027500ae2dd802a8b6716cc01545b78b6e00aa09ac135005517662ec802a8bbb177401545af8b5e00aa096c12d005504ce099802a8bb7176c01545df8bbe00aa300c601005517ee2fd802a8baf175c01545d58baa00aa2e9c5d3005517462e8802a895f12bc01545498c1a00aa251c4a3005512c6258802a895712ac01545438a9200aa29fc543005514f629e802a894b14fc252414985ae4242000c001029100b6585802c8d5f022438e40b9868202e2356c53f18711aa603287fa8b2b165413346a7866e3cd234fc7f704cd19d6198898c858f20041634671901a412a014c0290f9d19b60388d6e82430f3409042e585ca209205acfc30169189e32a888881bb0cbc06e41a58ffe069230bc53b20d118561968bd68bf30cbc58445e193da41e22e5c65321e101ce40680728b830cbc4ac41378d4604da018c5ed006116f63298b4e84b7096c14d45a397860fb22ced16d07d9157e75e82b48a97285c1844037806e3b5c57c4183a102060c19d45078b7a00aa14ec0ef006e3b5c7328af900e207dc708833b053a0a943d380d3084e1b5a281c50f202e1d84152831e867703bc19d831a89ff194432980f289db03bc708437b81a603cc18f401980320dea272c0191c71066e00c819a89bf006442b402180320082263c0191ec112d600c8d5c89230064712446180321aca20ec019174d09b600c826c82f700640bd4413803212d2208c0190c290fee00c906a87eb00648c84371803246921a9c01923090d2600c8e34868b00641a943338032205a184c01914a90ae600c89a2856b0064572429b80322baa133c01915e1096600c8aa88497006455c4215803229b20dcc019147506ae00c86ae8303006456e417380321a9a0b5c01915a5055600c86a882a7006435641299212042615c8566820f3b0c01540a98b3a168c0b580a88157038404180ab1d8215aa04fced70ae901f616f925d061101ae02983db05be01f404f808900d60c7c38f829b06ea0df43388155027101ae04f808d07b601f4035829f0839027e04f8d6311e9027e16f83db02a60ddc1bf809f00fa0424083822700a604a4208818082530b7c03e83db013e04242309003020e06e43d5812900a605cc198857121a63e6400c80490ea2143c28286a90a76123c683417380320b7c03e83db013e0424230900302a60ddc1fd810703721eac0948e9682a70b7c03e83db013e042423090030642041c0dc87ab0252089c0d581792046344c03281530fc605cc1fa41b780322a5a0b9c01900a61cac288875111ea45cc12c81319ab61ebc4a2891f0d8229445678bbb14d104a603e812917fa04c4811412987b622c42b890d3065e0b7c03e846118e6041c0dc81ab047205cc1dd80f50251060600c8af115ca422c569413187b622c419d857121a60b7c03e846118e6041c0dc81ab02f23bd40ab8129898e344a084cee70302201204fc05307b60b7c03e831f013e07d47738129196e19c4248813881d72b5415a8ade813f0b7c1ed831f00fa07ec0d8824b06fa04a465b405387b60b7c029831f01d606cc439829b03f6014c16f83db063e03ac0d988730536372c124806700c6099c084826917fa027c65b8681042a00543d285110a1e15fa084c2df07b60c7c0fd809f02621e9432884ed002a1d4486985030f2903ae16f83db00a60c7c07581b105360dc477340eb82520b7c1ed837d02aa014c18f807d01d604240fa8cb7042a04e400a85110a1e02ec2bf40eb8252014c16f83db06fa0c7c03e8cb70496499416f83db063e405c20e405387b60b7c03e80eb00a60dd2075c0eb07b60b7c03e8181053e434c07985710ca234b20c0cee70492018c81140eb87b60b7c03e8107047e03aa083d13b049503ae094818105be01f41ed8461200603ac1988d630d92434c09481ab0472194c00a89b7020e43a47ea84c709c23f3c342410797fa037c03040eb9ac61b24869823905be01f41ed846120060ccc0758107036e0052199c0190252358c36481ab04720b7c03e83db08c2400c1a989b70032194c54b8d070d3a376c283424b86ea092c1be41b7898e0eec0db801b17f90bf62198b2885bb0b9c45342b580321cac5788319063e0c8487a42159ac61fb2064c24307ae03220dac5f315362f742d8412f8a7634b416f81b5017a04bc00a83d706320c7c887829b0cda15e400c801516ae0ad417e8352836b0b7c0da8e83063d00662e08018822701f4015408180c603544e840358d8200d435f40198032044c5458081068a104c00c408185ba3dec16e8081173e388c10a42dd85ba0064199841285bb00643dc82dc810300643dc834901023f72268c1f900e109a60d58268845f221411740b7948a02dc54944c78a2214143174339847a0dd41bc87a705ce0dcc5888427067112b62728d00894b1b3c57d84a9137e01a2248c06302aa1dfa1ddc16307750606893818121a511860d88053036510ee75f921e882b14ec16f89dd1eb203ca1b5c36b0179104e0408a5c88231cac1facd6321a50fb67568a8287d7440c57943d3893a125c40e43b38daa1b44285866c87530b0413d439785ae))) (q (ReplayFast.packedGroup 6 0xea62bd831f0afa134476b41cf839e08dc13383a9127e06da214c1db065e46ca213c69d0efe3b5c2bd84ff1b3a03ca212c3e121691046732819f16ae14342a0857520c2426423543fd8c06067c5ab85670a82306459c8b5887f3399428690e90c6108fe4a3815f101215ec57c87e71339046e3d48ed7047e490c0fc8f4f01de046a1f4c6070c5d06867e183ec832f065c0d08ed70d210df65d5877286eb019c031858e839f01dc0db41638afa10a4235411b8b7a172c1a240bb88d6306416d856b03ba288a03bc0770176092c0b185e520e21044161811b039e0dd41bdc19f0bce178c26085e518ea15e411a899d1f090dd605d824b02c641c403b88150db2148c2c683118a1e08d62f185e70bca31d42ba411b8176092c0b185e50822067c12c85e70bc6130410a82b504ce1ba483882c3049e174440a82b90db20ef41e883c5212e0fac1f68de509ca001c1c282cb03021a5c48a811b0c861c7418486891f3a1cfc3d185f70a721fd20b1c0bb04961b647ae88150176092c03b8fb90822349431685410a4611aa05dc077102a02ec31880bb00ee20543168193037214ac21340bb8176058c11a881517d508d60b18d7d058602ec03b88150812419484b41b3902a1e6c6f286290189058e20880bb102a1b640b1860b036608d43cd8d390c521c4a11ac54d058a0dd20d9c54d0d2e0dd20bcc5d30bae01a20b1c41100ee1b6434a88150a561e6c15e84f71b32012414b860b0bfd02ee03b88150db202ec866841102c614ac34a879b07fa18d20b1c16302f215341ba417982da0cd434b84f701ca012c634806881770dec03b88150db2182c0bc80bb02da0cd416284f7009634dc69c4179879a0fa469c40bb86f6205436c80bb0f221e4c29182bd07ee43f400a40bb8db2153405d831105d20c2430583eb09ca0dec1bf88151ad608d415e82a3039e1e6c60681b3037214ac8b483ed018e0c8c13382cb05ea001c44d817912ce22a425a9118846b01dc11a801486f702ec2a686970d2a0dd64e68fb108c105e618482cb190622844918b31056a0604321825902f214c429a85330c16083c39f83eb09ca1e52188c815042a0cb40b392671d1a095c0d44235902a21720bcc0c7064616b205dc077102a104428b8ba480ef205436c8077082202ec40a87d31afa187c30d80ff0586385a062d097081102ee5d285e90f910236338874922d101de49f80770d2a01c41e682bd039e205436c84610a7602ec30d8257011902ee2a0856701a647a2046c61f079a14ec838842505b62ce41bd4077902a0ad436c81810176425c046872b0e7601dc1f582bd0b29023636c88150176425c15a82670302190c37486eb0be60ae43038015057a073c3cd8793037214ac0b3861b0c461d4c12c8215011a307c5e8840907d60fb4184832106fe001c48a896722d6329c10787e108be0f0431285fb08fa031429c85ac8177148c2888790811b205436c82df078a023405d86b70bfa0dd4096817900d20b0c11a82390f6600542a185110a1616ca0bcc3c505be02ec1ba86b7102a14a40bc80150a9218b205dc3c505be205484a852901760df409985fb0a7e06cc2d9825709460052072c81501c9023636c808d212a14a440a81b304ae01c43164257857a0a8c3cb41b3a12a09ac1fc8748817742542948815017605e615e829f0f2d02ee1c9824900e206c431983f904d5023636c83c505be20542fe8375011a0b0c15e824903661d4418f840102f200540388b86811b0f1440a84090322062c00d813901760f1440a84050812062c0c88257011a45f42948069046a0a9c18886230af1023604682df202e0a7c18f837902723a4a12bc8150f66005428282568d6f04cc30083770f5216da2c1c5d51a5d109e2c1825886cb14ac690411d884e3d9208dc8ad12d20d941b1811d02361adc115848b0fc217d42aa47e78d5226a23efc0d3033647523e7c44d13511f2e67892571ccd1f0e19889050ce91ed634b877e8f2b151401088d913a91a466dd86908f1f0ef427f89568eff194c6b8422f851208ba3bbc651089219fa195c69703b630b419586868eeb01ac1f6476d9eaa108a3adc4930b651d461e2837504d6235c20281b3210d09a68398fc704d11d2e044826906251d161ce8d9f179e037c1818307065e1b9a39ec80b16251cce30085490029177e3e587c90bbe2e9238fc32303711c763f0903d12ce14dc44583650f860d8a0bec17d02751c562d991fd00551bd632684ca81d719dc36c86d701d624dc8b9860507bd03ae33b86d70dea03ac37a91730e163db454746f58db224da1d6ca95075a2a4a075cd630cee1b5c16b917301d643941e88a988cef40141f0907e81d7358c1f080150fda03d407545958ffa409a1d4c2b505361b6c0b5424d8b2a28f211bc2b50dba0a6a107c6430e7a2e320ecc6970582074c3c9820f03b20ea2107c29f0499067e0cf867710e9067e11b820f0e2a067a1eeced704a20f741b640e3928a038c4a146e18d3a1a1a36bc01114b91b2633f86850d3a2522361cd6301ea03cc2ba846900291ace17483270b46001c51e460d8a622c5476c4111869a10340af81108b5b0b2c2d644c98ed613243b7417f80e205fc00a42a1a0020a8430c44ed94ba0c9c5158e15006e2a4452e832714563854306808d09da0a741de83e115263df454d460d945617c6038816c8567) (q (ReplayFast.packedGroup 6 0x8ee29f821f096239fa11cc7550029016e02d876e845f076c0d542238c9e1c1c28885d5044616542559092844717543e841b1836206da10fc5fb0baa14fc2d941f98fa235f42f5823883cb2c7c5588a610c7a13b43d78b9d128a252c4a181c90382247c49a8b95010906c6132818e832b18643a2418f802e2a2a0c1c31701de0d1209ac1950b05021665e8d550e5e13ec0b78084822b0a1c441848a81af0b3414c40cf8c9e063a05ac2cb0c9a1a844438bc70995024e22e8cc0807f12ac0158031826a04cc6b940178062179400b87ef1e8e02d401f8f410fe6362c6bd80690e46057c0ad8c451af6373a00bc5e5019e024c2e780168127251c2f280930aae035c6054017822a005c0db41158a7617941b48566802f00c42f2853b0ace10cc067850d128e202400b834f20c2012c00f8421144618dc318866d047e018c2f98c9903ca1b643c28789022a39b44a2894312122e5447885b115ad04560fb821e812720242f28092819f06c407785e50a76159c57c842101a6143408a8015128e033c0fc831b064249741eb8e65030600c41a98223153506d67a48a5e8363251c29d850d20c200c42f28567036a08bc2f981b1036d08be68c8574844714ec2bc81bb8be6069a0dac9470a76143483085e50ace0c2c31785f3036e00c40d8ca9b09da069e3d78943172a16d20cac12d177905de2fd853d1f3616ca049c52b02ee18dc0ad81a6810b08bc5a54031806226a42f68ce100620214049412f83621bea049c031135206ec04940b198ba2bba049c031135217b404983af036e0a7c29d812f0ace143421984db032a220431785f3075502164d485ed075e1fcc73c893680630fc40588031010a32bc3e2823b0bde176c05e822281630954018cf47044600c42f28417016215a42b7909d089631c4659403181b6088c01880690a7606dc14f85e510aa3e4c058844303a23eb418087590a1a415c00a81f904661f4413982a7061e06d42bc4239847234fc189801a882f380c79942238bca088a1d5cbdd1d550c2e26d8cfa84470b5c3e8853b0ce63e4a0bec0d9044504be16b853b0f32251a05ec2d713ba3c5c66980f308ce04bc05e817d0af1095674f88c8812726a41ce8e030e36114404982550ad904ee4ee8f17060d019629d806505ae21142b6844701e62dbc05e91db02750a7e19081b7061622ec14f85ed0a762f8c29d85ed0096159c45f84ad08a207d40e685f9043605cc3c690ae86170a7c2f68ce0853f06dc16b832113520fc4181830101b601a40eb88ba8377202435441a1917e01a2095c193041900867ce8020806b092c29886b1039e0ae443387a3207a248c47b83c10d8200d42e2847a81ff060428480ff02561794230412b90122f0409582c90376302c38b83ab0322068410a8167065a12220d0c2cb034106ee859873d042a0b2c1f6412b927e09640b5873b0d62073c321812b176e092c0bd8b2718de241c2fd8b4512de11f2095c16b0d62073c321886908663e4c0bd40ff830214240dc86b1039e03fc14f8c0b03760644095429f80e60c2440490b30fa61cf449f84a3042a0dfc1f68f2702d503fe0c0850900e60124184852b0e761f5435881cf0c860ae42ea85e51afa433407f85eb04960b0c38c8d6b0a6224fc0b5850f0ec209f4152829f04f606f45ad8907172a2d845a28cc9194e3e7435f9049132a0b2420b830b1c3a0fb2287c16b049614c439d86b1039e190c15c84e90a1e12342198c6318de21a42078139120e2e545b08b4515ee3e74824830b127a0fb2284c8090a122e940c986110fa618dc3c48523130d18460c983370ce114260c985e90e91135e3e487cd04f216cc2db8b3f0c2112e625785b2848b135c25c41518a46007c1738bdf169a09140a883950a1225dc319448980d2122418143f383220fcc744440d8ba605e486082c30e0a00bc206421d84360874351804a8c2f3eb485280828bff1e9c32b86550fd112fe0ed84bf1065172e2e18b5e826b04b42d78bdf026916be25886550d9d03a602380e91b510dce11e837307aa16bc62845ad895e0f520b8c2bf072608f40b84595a4723e0400a85430c0216ca288c4af0b763e04288457b8e721cda299c6cf20ea12ac034414f80e23c42057c14f015d045e2998116831b0b14605880b031914d602386a3105209dc11242af8e720aba178c909176a0bc208bc0471b5214d408b8015067a057c5c7453581da36a2299c0470d3a147c6ef8e0f1b8106361d5818c8a2f01a409685b68a2305e42a1850b895e15242d9450587260e547da44d1895616ca19eccd1067912d62e8853d1dd10e3e56d86dd15bd090617483250a950246571809114fd02be120869d089e3e4c2df86170f4e3c742b286a50ca202bc5ac845d08ce3f3491d85790be612d4268838f035a3f343528f1d0d3a185c328923b0af2358c5ac84670f4e4054887438f84821a7430b86391e3a1594227838f0d4a19445ac845d1f2616fc3d380af08ce3f3491d85790be612d426885050a162eb4570450b8d1224545da8bcd236114161338adf14de28f436683271c8513468e687d912d2259c66d8bb5239e24348d8837f07aa0dda25acfcd0d4a3c7434e86170ca248ec2bc85f30482113c7c985bf096a47343ec8967176a091c54c44b58d4a3c7434e86170ca248ec5d68a9a89470c8c0db90b3042911f629785310b65) (ReplayFast.packedGroup 6 0xdcc25785ba83330a840d49000832f00241e28e1c832b0c9c51b418f945e0c9c53041838a7e1ccc08e412f8b7e16da08ec4b90b6e04cc00a40819e7a16ca036c009127e01b4577800915ae03c455e85850b0228fc5568d0314e23b747d890d7008e31ac52c8ae90db62f22036c009127e00246358009101a03c408e806d03260cdc7d880ef139a312c84b8bf70332444a036c0f1023a0024406812f219a17ac0c18081078a0b7c036418380122ecc1968fdb217e0c52097c0f1023a0024406812f201e0202097c009101a2ecc130832d052a42cc7b88191217d020609a825b23c202042c28033144d04760c1802702da1182013c183023a002419a880d0eb204bc31685e9004e425c23385130aea10b4122418380120cd44068071079a04845ff8b6f004e1e9c3d485731c3104be00483350a3e14940974137801220341d382d7216204846be807121663e8c31641359ff6152a097d097004d020653d8a5b14fe0fd453b87af0a9e020208ec009101a175410f85fb03f218b4269811c81e31794004880d140e1f245d2853b095902de60d8327147e02160c98c1f0be1020636d808480c3002440685e5201e310429e85df127e281c13c84d9174a1c547a2403789aa12ca00bce5f0c8e2262007c8211131002600480170fe642d45f684250fe20f8c230851f093500260db8009006e018463887011012063c2c2800f151e2a445398a5d09da28ac31d82cb053a29140e380810a62410466c40818baa14fc2fd83f90fa50186380880900c100de54d80091012005c01b8711151616042c28a89145614ac34a829701de1e6c6b58c4b217900de0048763002e356c040800f130a2a2c5498a8f152229cc2988c7114ba13b40788e21120e21e444d89150b02325c54e8e9d194e12f42c28837111e28ac0118037148a071c63c40b1946a027609b85f0810301ec00440618f921754638870110123f0c3278b790f9202046bd80611af90206404809d033a158a03dc8090baa14fc2fd84d680c309d483686d50e8212ca00cc1330c0216da007cfc3001306dc04081b10f72002400780190516193c03089ad1535018603d8d3d1dae08fc3e78f548033003c004806112062a6c70a91cd1e062a443d78b9917de252c1de85f3166233e452e845d006615f42ba8a4301de1ea400c4061801e06c4040846d002e2a5403d88bb23f247340308a9080f70d4433a871b089a3d52030c7af17322fbc4a2894b12862a4c0b785f3123e2cc45ca8643182a328467c81e7051a11742a286b90aea233476b84630b7a1274362400f801202040d880170d3a003c03087070c9e08ec39a8427026a1e2c23284671af612ca030c4ed00c22af45748ae121ae426c2c28531147e17ec0b6406189da47345f785f302da4522004c08103620024383864f042e02dc8478061230634b4128875e80c3082c111870700c23d0c1b68d7d0bd63b5c19c40618c9e424c1d0844d0696006c46f4009810208a4004812f1c29002611481b1002e00240308abd15de2ba457087af12962cc467c81e50099018616f806115221ebc5cc894b077a2cc403d81e703060c7a03dcca1152501868e682df15c6294c56d87af1296250c5988b950162329c3ed81e708ba0ef40ca8018801308a404081b1027211b454d839d05d20d5400b91cd00122a445cc8bef077a17cc30c8bcf01be2fd40308d3d063a15e2004d1cd15c62adc5298adb0a621ebc5f78945129617cc2fa85f712762cc40cb873f194e01ec2a28863119a0022114c0172292075616f908107ae17c209cc53f0bf634b427f8578826b1f447098680801f1a7425381db12fe057c3e38bbd001d04be16f8321073a04bc18183011176035413481d50e960aec09c81348417193c383869d1b12082a097c39d12fd02de32787071dca1b446be86c90b723d0a040c1b7016e005c1148321151613b42c28a2b053a03bc04090010cea414c386812e8457290c14e8a2884532a5400b87af1296250c5988b9515162a6c5478a91180a11742da85f30afa03bc8a3420582de0a420fcc53f0bf615d20f2c1e708ba47dc0cac2df01de2be4625831f1d063b5a02dc4c900b5050e2c88555097a1bbc21e902e816f06c400b80b7036e2a6c0a18a8f08da26145458ea715262a541d684ed14ba29cc31e8b9d12c61ebc5f78f8d038213bc4a184c5086e0d840224143951e11b45458ea715262a541d68a73028625a44b3896b12162f8448f8935192e32c43d786cb16961da43b584eb045608a402282050a41050e2368d551d6a0b5c1de83c10c3207e419088bb0632438c07a817e816f2a6c1d68017032a0d5405b81b703ca2a4c6ad8a8f239a2a442768a5d02861ebc298808483f3258c7c684f1087a0bfa05bc0b7239a0a6c5688adb09da387c0f382df0676096a05bc413036e39b44a28909016e29720cac2d9073a07e40d891cd0eb209cc0db8d5b1526005c0ca8255159906561ce82d9032a35544b4890b17c219943d781bd22ed065600b83bd032909ce1ce82d904e607e636c8d2f0b060e7c30e81f91dae34b42ba842b0cb109ce5688ae30c7a06c400b8759239a2b6c12ac195077a0f5c1ec88d31efa01c400a849308ba147c289419585b20652042c9451296250c484891f08ee24d45ca8a9d010907960f28ab4842f0b641ce8d2f042e0eca11fced70fa235f42f581d118c1))))) (q (q (q (ReplayFast.packedGroup 6 0xcd409b821d03ee07d480b80711dae416a011c0230a5601840b581810c76092c10a80290866153c2ae88991992245444d82f7036e071c184803901260f9a014c02300c205ac0c0824b042a00a40208309036e026604c84f6808318ec0e38b8b16fa241c2a88cc88053008c030816b0302092c10a81b9018e2df418481b70c7613dc01c86d90e5621a4618853108ba07e2011c06102d6085416782cd08da092c15c8169086e1664477802301ee162a011c00903020fac011824b0aba099c0dc8029008206da014c2cf059a2d6c48888a305f63c4c1c58028808310cc16782c9038e192c184813d0d4613dc01c81210a3637443b0402380120b3416782b9049610dc2cc883501ae22442ac855d08660b2c1f682c90a5611b413387630db2073c37c866100520e3417d88a1113e21fc59881b709ee0c2457b8c79056201040118207091a03f40f3884321fe119c08c823882d3002410a87a1030218ec1258267031a05a4331890f105e01bc2b04169842a092c0c0863b031a1e8436c8169036e47b427b85bf061215840e38ba082d300243d0824b04ce01bc2b088eb164a199c0b481b6831b0024133855b05de0bb4480901082d3073c36c81bd038e04fc184412f80120b2c3ba4099858a0d3429a406f8b7e170c2fd810701090186030806f013103c63db859c81332984230809909da2164120409980122aec3d78945000e29dc76e8a8a806304f435a838d1ba217ec29f8d09006204ba037c00900c22ac455988211576298403780f1157a18243fe83b5013229dc1658385173629240d28a8a81e300242958abb13161ebc4a2894b12862ed400387ad16622e5427e8a77156a30540b4852f0f4203c4409816505be34b47ac8655151603cc40a8197078a312c18f8c7d04ae00520b4c00915761ebc4a18b9512962cc460a898b128a1eb455a800714ee06340048abb13161eb455a8bb509fa225c35a88130bee2a2c0b487dc831b14fc0fc80271eb23a120b4c815032e05a4855406f94c201bc0c740f1871a3c1c68440618012018408986091ab603c456a83b50b96057600486d7059601ac53d40f180c21ff40788bed08c103c6030860901e20ed408985c31ab614c43fe86d70b0a02645f6807380e628a2078c0090a56018408987fd0c121b5c57380f10c0a02647dc8635150a057416585850b1e063451e84e114ae011c293412d801216145f68a3c81e3002436b8a99034a0902030c06101e2417207cc12d1ba200c2078c0610b0a28cc07c8a8e810b14fc2fd852b1f7218bc2db88151de901860788061016207943d7846109da090440a808483cb251400384610b02167476e8a88816300245ea406181e20794105806f00c22b8431d89ab0f5e25144848bb5000e36840e284fd06ae2a1c245864911320b3c01481d512e2199a030c06f0f5e25144a5894312122ed46d08b31172a307427e835700c202c431d868d165a133c24588770c9207bc44c8d7508ba116486e8edd148902c607b80b1149d082e0048adf0c7601bc3d789450416226429882138bf6041a105c00905962a1476e8a9880df13b41208d9908b201bc429865e83cb03c48fb81b10a56079419084ed026a0c9c40a84f7058a00e405886d90e5618ec17889670fb61f641de85f3080a17841ff41e58f5e25144a5894312122ed46d08b31172a307427e835700c2161451a8a250c761a34596897510ee28ac0f78c9f007106c60048924832f14ac7dc86371a8a01c2078c0f1030f160452f413f902a0b1419a8137043a35cc0fb821322f903fe40a84f7058a00e436c8dd10e5635cc0c3827e81e3260407c8a5c80f73324483889b166619a2039c38500db41044614061838e38dc4a28909176a2fcc6d084fd06ae3a3c6d3848b00522292013c5fb0a7e15e2007c39501e10026004893f001e06c4004400f80122034013800f0bca3104807806d061208540b5834907da071c165807305360184655892d120e24445ca8b45114607945ab87b10d9602fc5a5859b05f20d643f0406d801e01cc036400f801231ac007806d02d6092c10a84c703ca01b414d802706120ad46558907168a1ec43658b4b0926089c03d8531043d01ee01383091956241c49690410592065c1f6400f801231ac00787ef01fe0faa007c07b001e04fc004860b157904fe2c2813f0fde28fa007c00f027f142400440f9866e0822007c027001e04fc524400fa3fe3f0c0138135001e28bc5138a3314520b2c0c6400f9f863f04013813500921d8c23085851316298453b845715660b2c00785390a6e082c4838911109620c445186931d020bdc44880f918f1082e165846d0c7a199c33284330dca3d8c21f845d1182329c2cc891b045a07a4426400f94ee0b2c559863d001e332448a8907194e199c22e84331ec5077e33f81df0d0d063629881c70c7a24e201ac2b5030213943218034811b190c7ce83d30d7d01ce5db8008804f0024013808d176e01ca046c009032606341a6808c80e7009c004807308c1079633c83ea832b065453440ff801203fc15a413783160f3c20540f187aa1022013c009127e009c004880d135e04da013c009127e0024635806d0cf20ad40e7816b0012203410a829b030203c4125833521be0fb416581e5004e09620f2cca91af2241c10f8b451efd06c649f882304c101b633c806c83533f6c18a419d8c9e) (q (ReplayFast.packedGroup 6 0x8c10e8f3d037a023c6ca8b5a804734940388d45183d00160048a6f0002007454c800915be1ebc57a894b1662008c0188aed21ee0014602403180120114555813100121d8c3588adf0c761ebc4a18b9512962cc460a8b2d128a2fcc484805716b6199c31f86d9099a00c40b285f700f2002c3ee821904220f041358a84806300244d385450aee24a406b803080af00243b186b1112e242456f863b134e06f40e080790a0215dc03988610c9a015c21c803b1132388405484c30cc501e600482c5102a17dc3ee829d066a04fc1de8703020501ce00481c90382242456f863b134e15142bb89290c9a1bf444c843501ad011640a8197214e13da018c2630df9008e0048af50f5e252c5988e2701f6001619f8bee800304bc0968005003a000454d87af128a24245708a59038e2f4c5778ce90db2001c54388150a7604640a9850d00150006002812f025a00047398009003a1534002812d0d6204bc3d7894512122ed45f98c1d0002008c2378a53038e2e2c21980072042250c5ca894b166214ec01885d10bf6060c35585b304860f1c25586128063002400e846f14a624240e38b8b086618ec5dd86d9000e40845da84fd183a1ad445781650bee10ec0f1866d06de3412011c4fd15b6293c3768b01038e3a3c03c860f091618ac039804480031ebc4a28909183a250c5ca894b166221fc00e800115222914004853b0d1a2cb43b18bb509fa001c48481c719d22e2c36c843314e600c445784bd02ca223c6b982b10702081c33681e707ae01f42b540018f5e25145da84fd121230744a18b9512962cc42a68815000218ec60a868d004635cc086815300161b646e88cff16b61ef409e860f03820bac4374023976a13f40b2818b0c0e204c31886b50ba1002e40a8d730f221e4c2918022800320543b187af128a242460e80070a9a293c53e81190262002c00041318ba205da097c0091fba04b452e801d0a7614346b9810d139a297c7d88f48821b2054086412d800a00742a6812d076a356c3d78bbb128a25e43d68a50825b0ed45388a6714d2290471587af1c3e2fbc0988945128607ac0f48909176a247c5ca902f12821ef45a487db06b2200a08cc19720e2178c38282c301fa00bc7808d72821b065c85380fd8a561e040cb400580122b7c31d8af514ae29bc00e87af0d3e25144a5894312122fcc5988b95165a305408680fd15da001487b8b9904de2fba07ec009153200245378a5715be36945c584cd0d621d8c07e8a8508661b6429d8edd0a1a35cc1c0866d0dc61d5207ec009134e03f47408782821b002456f863b15ea30545968e2717de1f6c0b78cbb103103f61c1810c81ef002456a876315ce32440a086cb197a355414484f5040205bc36f40b38de6171c67f407391a21ebc4a289090cd6250c5ca894b10fe225c0e38bbb050a18fc3ce879f0d3601cc2aa40a580e23492022c7af128a2ed473d86b5129624d4484862b0dda2c0433585c7099e12f4265889311c623140228d8511f21dc40e382ae81330b7400a4093902a3444038400199fe17243d78945121219ac2e38bb509fa132c46284cf112621dc4a18b95129621fc5f9800080171be43d78945176a1ad437b84cf1126132c462887712862e544a5887f17e62424000c1c7050a0ac410381f1001600043208e07087e199a03cc14b029a0bea007c191001d017e0a686650076097c3074023857a005200ec009004600740b5821505360fec02f80090642099c12581130b8605ac0c0863b0dda32043dd817b12b6242c6748309036e0f444588b6f1dae1194723405f85360024133824b0226170c0c0863b0dda085464087bb12b6242c5e9805f04da107c0db40178a62005a00ec00900460074545801108b501ce43284a1014a17dc2d2401d803a2a3c011801d0082044c27680610b862c0454a406180122a62020c00920c5007600480230082044c400801d15aa357c0ae8d5b22e6172a00ec0090082044c29888010dae008c030832104820c9c6af806b07a2356c8b9801d0b8601cc0c98bf7183e101c15f8d63204e0ee4506875c803b002403080410dae090419083d1116220041938a3d0162064c62a804701ce101c35d815f0039018601180411002018408985c3160216145f68a3880c32004096404180f24174004804100460184120832710b22dfa03cc0090046010423680930f5e01844a2894b1286264c56a8ad115ae2b345da8935172a001c1ab8e7b10da120c5cc84bd0fb205bc45a83c300b701e472a805a81270024011804104820c9c8628b7e80c300243d7894500c2001c2c290211dba2dfa030c0090f5e25144848c1d12862e544a58b3117e643dc5768af515be1f6c20c87d90de22cb40b784f902863a7440c404180123f74011c06100460c840208461036e01ee40a81931f622f442f889cc808301840db802300c2085403d8041061101ee40a802306421a8c04c84f700720b140148137205a09dc6b988b118ce08c484b404186420c8c10481b8804701840c0824b042a05ac01181130c12073c15a812f00820c2403d8d7904b101ee0d281b68083182409781cf022614c431d81c700f5008e030816b004605ec0db824b0302118431d8215102a024c020830901820dfc7b980bf1ab2057c17a833d003a334444d80b3199214c42fd905f0a0d024e1658edd07d900a61628039102a) (ReplayFast.packedGroup 6 0x1ebc4a28bb5018a07ca12fc53f0bf6142c2d98f3d096215fc07a8f5301e5031637f82550c9e205429f825f0f5616fc0bc80d30f7e0b0c2d7837f005e1d34062426180561bfc12a80a904c2098e058812c84c300ac37f825501e1097e34b86ff0c9e14fc2fd850b0b6616dc8df868512921b443a7877b1aa507ce37f864f03e6392a12ac8150bf63ee41b282c302f1093600687b519f9091637f800a847f0a4c512423b825a001c53b409981f2237c36886cf0a6616bc12184af072a026211cc5dd00d1081602b813e83931ebc4a5894316622e5414941c18b7e39d202bcf0d1b460814650402b8056000402b81b6815314ec2e885fb03f239942d980851e79020604083c5046211a466a40799ed60de202bc00107d6015c00e800102d6017e2a68215057204f415a87ad12ce245463d818080af00041f5816900be0074000821500ae05ac11f86b1027a0ae40c0863b0596001c1c28de1122a259c48c895b12aa305459681c90382242c3d188a9047200ec03c405f803a000409e816b0dda0a6c02b86f70df21ac410a81810c76017c0548215027a0ae41f683710596301c4ad895503821e8c454807880bf05ac0c0813d0dda0a6c37b86f90572172402f823b047f02a41f6423b8c76001c48a8967182a2cb43128f1f0b2108e616590370c9a169c65c423185be2f340908f98801300241ba422d80120e3a114c0090499088e004858e843f0024359421980124082035c00900d5014e0048052842f00241dd42118012137a105c0090e49081e00490f6840300245bf41f1801212420f7c009206507a60048df083cb00248e241e380124902081c0090205071e0049152834b00247ee418f8012116a0c6c009168d05ee0048e2682d300241fd4165801245ca0aec00922a1052e00491b48287002463a414180120cca09fc00915cd04f6004826682630024537412f801228f2096c009157504ae0048aec823b002456f411980122bd2082c0091555040600483b68193002439340c180122b5205ac00914ad01ce0048a8480bf1be441640018012000456a87af14ca251402f800714f626dc00e405f8002299402f801d151e00245668ad115ae120c5cc8ad50f5e250c5ca87d902de17cc0018acf077a25140038a7b176a39ec4a58b310a7601cc05986b50c563f4c1468b770d1d01ce2e882b3023a12c4255824300e5017e0008a8f0c160004547800900be000456a8ad7016a139c6ad8acf076a1ebc5f78cff128a164c3bc40b58012000456a8a65003a1ebc4a2800714f602a6054853b0a1a35cc1c08815023202a429d850d0cda002c064815280bf007402bc5d1102a07e42fd86310c5a3a847dc81910a4630642358a230add00fe2ec8703007d001607c83771f8e0f5439984af0a0d000600e854d00021b5c00280570f5e251402f89b70169017e0048a9900ae007400086d7000a1534400805f0c0a3fcc61e80b59212001c60e80b51501017e00480011002015c00e86d7000a017c06086050a761c2c5d68d2522e61b3422e8c31238a10cc48a85670ad626fc5f99071017e26740828101057e31dc17a40c180121b5c400805f0c76295c6fc852f0c0a1c2c692845d1cd224548e2405f80120b2c5428d5f00d5015e000802b8ffa34ec00e40058012153456f89970f5e251454887ad1002357c56c4001801200742a68001000a00ac7ee87af128a242460e805f016a2bbc02b8e72816b18ec3d78945176a13f448486ed16023d5c5e987bd007607040a686f51079015e004805f0a9a1ebc4a28909183a1eb4003902112862e544a58b3108de2b8c02b853d0ba217ec051c1830b66090c1e384b1095601ce173861280af00240039021176a13f44848c1d0d6a015c457405f801215343d78945121230743d6800720422ed427e8943172a252c49a81fd15b62b8456c86ed160239cc3de814d00e6183c02f87d7097618e447c87710e56048c4c1888d096212bc34d83d51c16028a039c00915b62c043d78945176a1bb43de814d15c239cc003902109fa242460e8943172a252c49a81fd0166133c25e889302461dac2bd805782ca17dc21d87e50cd900ae0028001003a015c03987af128a242460e8a9b0f5e250c5ca89450a9a02d429e85d114ba001c3d68a731526006407c85b7005617cc2a484b10fba0054173852c816b1ebc4a18b9512962cc431d8c15128a24245da810d0a9a03ec52e8a730f5a1ad4549881302ca17dc6b98ebf019219b2039ca9100af015c0398001003a011455685870d7a28fa03cc5370169015e06080730002001400e87af128a03fc4848c1d00ae18ec3d7894512122ed40868943172a252c5988c1501fe0b1440a80fb00f21ad440981650bee35cc3ee83bd025602a48be87b30a52090c84a8c208257197c094ced114e901e607d87af01fe296c03c81b4821b1be43de825f0cc903ee3d78943172a252c598894501f60e2462340fb976a125431d8c150d1a204c3128f1e81831ebc4a2800515c2299c0398001003a001c53e8079146a1ebc07f83b0815337442f38191072a024c3c34079902a01e2052cbf31276371437a408185be0484052407d8a5600e467983e680f30304095909480e700141da801d0a7601cc67f87af0b7e04a44a24073800a00742a6899714ce2b643d787ad1289015e29d85d10bf602040fc4031803a011416283350d7a))) (q (ReplayFast.packedGroup 6 0x282076c02b033e1a54295800d017e043c03740a181ea0f64050409d833e1a542958607011206240768ca30c5e15f40048217013a0c4c24089491c961a0c3298248808f181c0c480ed008e18bc004809c821f181c0f48a8b0b0a28ac0c480ed0c5e15f4004809d008e120473a81de813b26ec66e810e801b02fc54d809d017e0084015800d0195034629d86ff1ae6046c1c0841b1f6a1294068400d801a2cf208dc64f1ae641d2006c53b00a2003416f8cf11cce03bc0f98c2b0a0601c430d861d056d032e7dd8a2a813b00ac05f809d0195041e0d8812c8197451c0cf8a8a813b02fc548802b017e008404e82df01de312c00a83d702360c7c73281e7054617cc04381c6813b00ac03780bf013a067c0108a8b0f5e0d544a2894b12862ed45988b951fee291436c82931526193c0e48d7313c102fe05f802100de032c1e480e5020e1182094c5870209041e303818b102a03b47248631030a14a40ab822281cb181c0c58815041a18c44088f00819702fc010802b020e041413181050a761414065907105860394126411188ba08d2083c0bf0042041c2308815032610bc15e877d21860dfc46a4107902a00ac29d85050196179c838872105860394078861f0c5245f4188837a81e30f1420440e5902a064c868877d0812005403883ee819714ec2828815103e15045ab801507aa0b9c23582bd0216003c4ce83a8817f00ac010806f005f00d434a8815019600bc0728049041202fc84a83f705a90396065819f0d2a14ac40a848f1376119c1118015057a003a05fc8151b32064c3be8070805f032c0cf881501ca0b1401c82230322280c0074021805e06dc010806f006a062c40a86070176118472480ed116e18c429482c50222088a017c02f00c200bc52e87b7017d022e04586070a1a03d40b140bf805e0084037810701761672017c021005e02ec5308035030d00be010802f01761edc09680b1006b062c40a8034817714ec286402f83162054017859d006b14ac5ba402f80e6062c40a808b0056067c3d786070a7625143188bb50b7e179c83887bf0e420b0c1bf8267164202ec2be4021805e0fb40db802b00de0854078813d070a0b2c0c083eb0042092c2e18461116e1a5c01a4021902a00ac037821501e2096409e800712ce24541c282cb03020fac05f85bf03661a5c1848129056a073c27286430e7e083c653891d0f82117c3f0895b07821e8c29c80208253179c3909071102a193c6b9858d0a4648bc00a40bf8a7604f41c282cb03022d5c2b38541103e02fc22884b305ea08cc450889b113e0ad40e784e51246256c3218767208103c609e8385059606041f58695033e092c2e181b7006b091415a81cf09ca00d4321891c805f00ac0788129005e04640bd8130836741c416185e70e421ddc3cd8de50c3611ac11a417b80c204143d7894502f6160411d417b902a1ebc4a18b9500e614ec2f390710e4205ec1bf81b30d2e273405a8cbb0fb61f747d8872b0be6163411a8523017506ce16181b282f7179c390853b0f5e250c5ca894511160b2c78280bf0ad607643378697016a32ec3ed83630e563cc40bd402f825203c42df802f12fa29c45338a5b14be33fc12a86d914ba29a440a8d730b02298483885870b1a289c30d8e66805f03c42df802f1e2a2a1a017c12901e216fc6f185bf1e2a00ba0ecc8150a76179c838856b0e420b0c3cd8de50c363752017c8150b7e00ac2ce85e720e21ebc684872105860dfc0ec8d73005e45f4168840883b307641304267866e4342094c02b033e03c42df806f02522b8408c8a71150e435c55e8385180e18340de864303922ba2094c02b00de04a4098807300c2067c09685310596047434a8245213604fa094c0f10b7e01bc0948a671bc600ac52d897d0d2a16fc1228a6904ab1ebc67f8d091296250c1c48b31172a40942c441299e2a04a20e4c695185104a601581070d2a09143d7894504c22ed46a684f681e304a452e812900c204a40e480f1005607ce29d83fd082104a60e4802b102a04a452f8f3b0a76159c40f8c1907fa3492094c1c9005604a455685870b0228fc0f98abc825307240158129020a0954131c5810259095608281f3049b161c09741f38a821f2a094c1c900de03c440a802b0a762d5c2b38541103e02fc2288015096607cc09482cb070a3c12119c0150c9e1bfc91c41f38a762054006819300a2093467e863703a608cc3bd86d304cd072601580cb14ba00ac065806100de00ac06587b7020f00ac0cf80730e1e29da065c52b102a3e84316819100e21c8415e8364818b2ed448f87bb0d7e16fc3ad40a9956617ec2c28107146901be015813900dd026652481c9156901de32786ff01f214441ea809911be35cc2a180190ba606740bc406f815201bc10980ca80df02a403781b7049614fc2fd802b042a0fb40f9813d070a0b2c73281b9018e09b479586d900ee16fc12f406f815203140378f3f0152031403780f0818b14fc2fd812d0b0a3994097406f818a297406280a90f5e25145da823b00de16a2062c0a9005607cc79f802b03e602a4131802b03e603142fd80a904aa099e3d78261928a252c4a1800716622e5453e8a43052629fa12ac02b04aa1c842eb81910f0d0956162802b0d2e20547f18d39054a197c23041f3902a17ec7dc82550bae1c82062c0a900561bfc12a82610262) (q (ReplayFast.packedGroup 6 0x81c5f7805306aa252c59880010072146402b813f019e016a01cc11912862e5410387db077a05bc4a58b31023a016401c804680a700a4037800d026201cc0a582cb00a5011e08c835512862e544a58b3102560474023820480df00340148131009e04bc1938001020e02bc094405b8b0a04b2029c00d00520474098804f025e0c9c3d7894b16621814385813f03ca426c22e852f0ae9004e0098574809f3b74006802910b20b1c0a5403989f20792014c0290072299c120832710b228d2014c04f00521b5c538800314d200340d280390642014c09a8fb101de273462590970d4e3c647a787a9090e2be2029c00d053a289c0da8585015e2982028c01303f1013e01c804f048200e41e2832104623354458860300a1013e01c804f048221641938011147d013e0278039064e0c94120802906421cc4001805b000e24544b387d90fb6409428c85f30bee0ef44588ed70aea1174029405b845629fa027c04f0071014e34786890346216a027c2410a7e17ec73281f900263cf41598460807300a402780390dae299c538800314d2000476e80cf198d011e3278943172a0ef41aa82df008e206442086d900a5016616f806f02f2174c63e819c80a714446d58015095604cc6fa4045916a014a01cc04f06aa0004014800d008a3b7401c8ae1146a04e42c28ab30102033c3d78a4f239a2b644a5894317de08b449a8b950c5617dc3b58db70556206201cc04f1dba000402283550cb600a43d7894512962ed45988e7b00b601e435a80b30072296451f807d019e016203ec9ab123e00340d691af15d23e7404682cf014900e63d78943172a252c598887f126a25145f98731173214645f785f7103207b4146868b0f3e19145c0848b1156014c01c8a2480f3013c09c800080df17ec29f80a280bf39ec43683570979016e1e282df066a33540908231116201c4028c469013d013e000804f0052299c36b8a71000629a4327800d1da62fbc3d7894b126a25f452d805d17320efc1e0853f0d7213a427d86d91b5612c45b3404f805201443d789451296250c5da8bf3123e001c49a887f16622e5473d8b8314fa290c02786b50166122c44184bd116a00340298a8710021c2c1e886050fd6024439586dd009a0a1c82440538e622e645f785f70786026c0f5805b108e11d4347404f8f5e000400685fb0a7e044c4a28007150e098432787ab009e034a028c0510052014c3db8a7c80a707f400687af016625144a58bb517e6001c49a8b311cf61ad45c18053150e200438583d10c0a1fac048872b244a0a0402640538f5e25145f98b83176a39ec25e888f12862e544a58b31126a001c0fe80010cb6003400187311732048c0488bef077a1dbc1158cd5051e103c0f6803880a317ec29f8e6500a228d45ec858700de2a8a028c5fb0a7e044c0008029001a1ebc4a28007150e000c5cc8091077a193c66a804f896216cc28381790bae3fe48478950808f0d5413e8087103234ca022c70b00a500a60068a6b15b6011412087af14a600a4000894b12860d545988b95008e28e412d85870a762a9c7748f870ba2178c2f39071144626745d68c4b15de12cc14985bb15c5011e0068a6b008a3b740144045801a29ac02383271472011403c801c808f003400080470326013c028853b015e06fc5774051801a0004023834d032629ac027853b00a21edc0338063057e1ebc54090950806250c1de8b951b6e270c0b8404f801a011c1a6819313421a7408b80e8808f28e412d8587015e2a9a022c04f0d7a268201cc4cf099621c40e58aff0b3d00c629f84d080532a040618a5280473fec38f8214801b003401184ed036d008e305803107d606dc10a800d0642205403d81b906460c241628137007206040b5800d064201ec10a81b906460c2400e813d00be0034190807b003a02042d18007122a00a402580228063003419084ed00f604d4018804500fa06d2022c00d064201ec09a801d036a00a6295804509ee004c01483e709c609dc0644031801a0c84276881500f604d41628137006200e6023803908c201f629584f7002600a433e83e680731a5c0cf80a70cd900c600684ed102a02dc190807b064e04bc51a8135003a28cc040863b0b46087c1c28915007228b4018819508e23292018c00d064213b403d804b026a0074040821f122a168c1938a35146604bc011c815058a04dc6b9802308ba3cf460081e70062086c592808f12ba19743694039858a2054022803909ee415c03e8761054a138c081407b841201ea03cc2410d7a13b2037c0131a4a1ccc09080d3012a1774356404783ea2c72009c46508ce425c66a400d801a1ff4302801300de011c230852b035e2dd40ba907e80df00343fe8bec808f1684006402b88ca375a009c60b0019003e1ec8012801b003400781b6804327643ec400f804201bc015802f001e3b74230400f805601bc010802f102a00340c083eb042a0ae409e853b01ca141406882b5039e1394321800f0b7e179c83881b30e420b0c078861f008e24540888688808f093c3218bb517e6247c3e090490d7e0e341138497093a09ec26580d7037a19ec68a400f8a761414072881516ae207c2b3801507aa114415e810b001e201c03c400d801a011c05f8b3c801b02ec00640478056067c34a852b001a022405f802100de03b404e812d008e06c204ec09d068a) (ReplayFast.packedGroup 6 0x1ec0d8401380262a3c0098a9b00262a44009800b08de1ebc4a289090d1a307401480fb0426008c1da825b01f62a2c3d789450d1a008c36c82650a7e14340fc80271ae6119c232921701e500a653980138002002c0098acd15ae29ec4c98ab10f5e252c4a18b31172a40940148ad1090601745cc87d9077a0f044158e8c80530004196807b06b5004e005801314fa2b8455989970f5e00a456d805d00662cd2014c001065a01ec4ff401380020cb400587af128a242460e8013157a2a1c01486ed15de01ec8fb40298c761ebc4a28909038a33fc2e18022803b1b641da8d730f2d004e3d7894512123074005846f0d1a004c01480fb0426008c00e825a8067000429f850d198607e200ec001076a0cb440a801d081a065a014c0010c760cb410c8a7700f60e5c7fe804901ea06f45ae8b8b14ea10cc6618f6280271ebc4a2868d12123074005801301f60144011801d031e16040f740238f5e2514484863b176a04344a18cff0f7a40bc1c4883d086e122c2a9837c803b000440a832d0db20ed4206825e802700044a18b950c76252c5988c15128a2424196821914ee015c40a8167058a29fc09b80ff1ae6339453a400b801603043d78013001a0182009c943172a252c5988119023a081c601833f0fb1003640a80010a763eac286800d212e0f34301881f1ade1d5c2f181d122cd00360008167065a14ec7d58e8d2056019c256875704ae01c2005c0130f5e2514484853b001a2b8456b802115de2a6c0008ad70a76143416b8fab065a2054156800b15d1003600d800d005229ca006c001003614ec28682d700261ebc4a28909183a3eac196801d00ba00345668adb055a20540058ad8801b00043d78943172a00e44a28909183a0174006894b10fe14ec7d580fb204a14645268ad11466155440a8167111a008c1de90970fb6180c3958e3f07e618d2011c00115a20cb4746902b03ce019c7cf802500862a8200ec00112862e544a58b310a763eac10c8a7d148620541498a7f001737446b9800b01fa054a009c01d02321ebc4a18b95128a247c484806100020b5c29d8fab006202e4090802322ce04ac00980f6806300040eb81cd20e20682014c985152203ec547402196021bb42df8108803b007400d80230f5e25144848c1d00422a6a011c001065e14ec28682d702422d5403880150bc60194692851d08d20ffc30b402180ba000401080fb151e02e4568402180022a4405c8ada803b000410c80b914e5006e29d85d116ae17ec28690ef0b6d004e2ec87330061003600081991b0d001e17480018036003400986d700c213b43d78945000e29cc03583db176a000408980cf151607a43028ed90b0a1eec87283df06fe28ac36c83dd029d0036006801b802606da006c0131536004c030801309da007400d8013004200a43d78a91001a004c4a28bb51cf6250c5ca894b166221fc49a8033130a2914545802306ae017c022821280531ebc010801b128a001c0148a7d03aa2f62014c943172a1cc43ec85f302da008e0099148804300340098a94803b004c52e401b802613b4000800d028214ec286801b003a00840ac8fb500ce33ec011401b8a76143400984ed000200340a080af02b21ebc7da894300ce2e5467d801b004706ec693402180263e5478e816114463ffc3ef401d9cce17cc0068013034d006e00680131cce17cc2da4013802200a400d802100460c240c0800d05360fac398801d0026013c0408460809f00a400e8181001a0a6c1f587310036008401183090026014c23040138036003401483eb0642085409e8079015e01441f6824b0b860e140f88a1f0be60ef400988b11dad0086006802910b2013a00ec02900360c84006801d02d20f440108023061222c4070805902e6012c11081f70c0a14346b74059803a006c014800d02d20f44190802100460c2445880e10c0a004a010c029027a08540068169083e0fb41c2829b03021c2c15a872d10020f440b586ed17ee0aa46c6401b80520604010801a808f0e4c6e6402182260034014829b042a04f420f870b07da08dc15a8007070a190c48a8021049614c42e1806c804318143858d2523c60ad200dc00d00520a6c0c0807d0612011c1aa806f04960fac3988169027a01642e1801b046e0ad40108c37040622742fb881919b61cfa00dc029001a05a432783c51a5a3b5c705836d11be423c1ca801a80b30d54006802905361cc409e853f0bf6016411b82b50c86080c062891512ce015a02cc07300b216b42dd407d808e00a4037800d02d2216423080798d3a08c41e2851b088a3352039c53f0bf605e40188516808f00a4037824b07d6003414d81810e62085409e835307da001c4b387d90fb6216419a85f3077a06e45b788b1018e3b5c023826d0b7e170c11b84b10b6501be0068029053604f41f581690302014c29d850500de0c2403980cf046e0ad4101813903720d54398850d078a01e412c804300fa16fc68e8db9186e256c2fb881910fa211a03ec53b0a0a2d5c7a685fc80f314ec78e8ee920ae3d348388b3b002901ce76e805280df0204029c53b005200340b483eb053606043988215027a0d4c1f680af000e259c3ec87db10b20cd42f983bd1a4a2dbc234844909e615aa027cedd06a5011e16588dc80730f0478f402980a6107c0148119001a0474098804f025e0c9c3d78943172a)))) (q (q (ReplayFast.packedGroup 6 0x452401180130196002c011801311760c8401280010a760b5c42883e11162438c36183188027009400583210026151c0004013804600940188013167900c6000808b00160b5c19081c280470004012800b0642010412e80231002182c01881ab120a07ec15185cc806300f402e40238002009400583d1064200c4400860b0292102c202815b0746008c29d804a806300040128041001600c41e880490642200430586af0292055420290c10a4a330c247404b8c0a1d5a020c001004a0b5c005832107a222c45bd8c091dae1b0a018c00119de00960058025006222ec19080788063022c02084610002002c012803112fe129c0af810104e20c840ed818d0d3a01b41128481084d0106000800b004a022c190803103b6129c0a3897f031a0b6c06d804b0106127c0804031804a00c4020408b828a0002037ca49065228ba012c0010116002c190806f00b216ac0128027862a3b5c328802680df0094018800b00b2015e02b806e81170004005832105ae382404584c100ce023629d8fb481170094005808b00de00c402bc05720120ca423c408b800200940058321019902262c081ef155900960008089004a076c16b800b0642051409089f1134a01c42bc4089800200944bf90c1074a00c40578064804b00c402c8201004a021e2c2818e804b0004005803100b20b5c190853b1c122d5403385e3004a05cc02585f9117d019600084a70a76159422884ad00c9015e05a8329025d00c602b800b064200c445d807980020b5c0cc82a10c3203bc8ef830100e20f940ba8f890af215f406a815d011612140a183e88063000402b81452292015c0058321000214ec16b80970a1a3eac018830102020b0410e81f503ee19b202bc05700160c84006805900d2014c039c4610013000402c8049001a00d46618f6300e6002427090c104460d0c5ed4073800200d4661805900923d8c40a8fb9103e01c484b8f4f2056110418a406f94b20ca451f4069801a01ca02bc001058a2054005832105ae0034014c059026e0484014805588c200040bf8c4a805300047cc86148047015c2304021800241c40be806880170084011812f0016018402a805a804700a4005802100de041413180010c0a03645d68f1b19c2349420d84210bc63eb40738455012e1ca40d581d28043008c03c8265004101ee000814503561f0a03cc06f0046451c010c02300422a2a037c0130015008e005802100460176000832d08a6097202bc193100218148288deb20ed008e01080290016044c01180518f5e25145da81e91ee9008e010802308c2002c3d78945176a1c2c12985bf1075008e01480210016008c02887af128a2ed440081130e16059441d85bf0b8637b45598ab50a2a0b82028c0290042096a011c001218a049a010c0290016015c01080510f5e25145da802300022eb429d8fab1f6a019c67d805d048e16fc169821080bb07fc0004023800200841a3802900ae1ebc4a28bb519c2008c2df824680a3008401480570016044c22780510f5e25145da807900ba01bc5484079800216fc8388ddd048d01be000844f1dd215bc297836701b61b644e18cff152617244c2872d0c86038a02ec05714e5014601480571529008602b87af00a22a444a289090a760084547405180522a5201ec0011002302402884c100ce00f202bc00b00ab200469d403d8bc6149401285710c5900e647687ae805319dc005401385c60002005c00b0026018200dc19f0251005e34b80388017004c54d800b0036004c5398985152a01743d7400b80262a6c0098a910036004c00b800b005100e600082d703b60cbc4bf84a70b82057c01e8fdb0f4a10a44f8846116de1434863402994e6261454981e904a9002e005819f0051005e3b1801b0026002c32d86b100aa29cc4c28a8b03d214c46848cff0f5e0e1c1c4894512862f8440d8b950d32146401c9025023e0d7c00b857680ab002c37f864f181e00a6000801300162a2402a82f28037006c0148abd042647da014c01b0152002c03180130f5e252c4a18b31172a16c4549864319423c3460a8124802700040058029023a046402b82070256004c3d78b9912960ef4598832d00b23a342d581e703c6017c11440638a7e193c01340298016018c543807900ae00a455e858500b228fa014c07b0052008e000853b1f5621240378023035501f600082d7065a382403784c080f72b8457787af128a247c5da91af15d206b43dd87bd209237cc321835d0b2e2bf203cc01b00e700cc109846080df000422880670c9e1c240328367004901b600081db0dc101960008faf045e1a12031c00100161ebc4a18b950026015c19680590b563b5c0318db7004e1e3c211406380020cb402c85ab08c2017e000864f1dae016419680dd0a1a012418a8cc3088a00ac2ba848d0c4e12a46c08621212e34d202cc0011a06216445b40578026002c029c00109320b5c196807b0b560e5c76b84dc80a3000419682d700c60e9462f897f2141004e00080130015008e000844f1f2a008c78e404f8002004e29d8012808b00042538565109d010e00084990a760b5c1968e0909821c84228876c805300041a081db060a036c4e184be804f34f40004023838211ca009cfab1f6a019c260400b8026002c09680610002030408e87af12862e5408c8023040e387c3ed81e7077a3a32011c001065a) (q (ReplayFast.packedGroup 5 0xdb402380e103c2034a00cc041000b003c0058355000a0ed46ad80190092007401c8cff0f5e05344a28909176a3074086803b0161007600980568033009400c8005076a003c00a803519160072012c0051ab60ed40078013007a22ec547853b0061006600283b5001e006401240358026002c1aa806f157a026455940258026118404285bf19fe00cc45d4019802617440428176800b004c0028201010e006429d80548033004c0028201010e001401e81410a7e004c00585d10bf62d5c318801920c1001601f8005002b004c8a440058016001401f800f002a007600987af064201ca00ac00b00f2003c01f8093102a01ec0128013011625145da87bb011200d42958d73002a007431a8151189610040564089807e004c230407b8016001400985bf0b8628bc40a81970e8500fe005853b007e015605d853b0016004c0458f5b017a2774055403f8a76022c01f80f901463f1c05c8183047a08e201ec00b001e008603c8cf70dce030a007c0210016012c7cb808b001e00540098054804b0f1c12180c680430094010803c80932b445668ad700062b3a012c02500422a3c025800b01162a6c5498a91015e1d92018ccff0f5e16fc4a282fd0acd0096040800a8043002c29d808b0096009469684150caa034418c80cd06d5004e0058013004200c403d40218042004c005808b009200c472983db0112063a000cf550001035e195800081ab11cc00040bd817a0002069c13b000103462ff8000800f001c07540ab81560002066cf170001032e141800081933a3400040c790be000203ac075000103160a3800081872ee400040c18aca000205fcbb1000102ee7d58000817341cc00040ad815a000205bc4a7000102d679480008163001c3a340af855a0002054cff50001029e3f18000814b16ac00040a39faa0002050cb070001027e7eb8000813b2414000409b9b36000204bc32d0001025606d800081230b5c000408f860e0002045c2d90001020e1cc800080f30e44000407183ba0002036c1db000101761a0800080970cbc000404986620002009c0130083182401ec06b0015004e0098021025a00f405840218002022c06c8021139a00041988eee804300840054013807a022c10980410862004c00080410662002c16c86751ca603bc1508199001e0ef403883010afa0dfc79e8b43143e2d3459a873b0abd004e00981e90083000406c8d8707e209d420d403d801600c6000833105b2400472980ef001e431a010c0011b0e0fc413a839b0041009600081cd05c9008e4a18b9512962cc40058355155a291c55182931549004e76e800a800b000429f839105b20012005c0230026) (ReplayFast.packedGroup 4 0x14009800b001e22ec03680c5016e027c04a8064801f15340078004800f000c00280130016006402188ba8007001c00280230a9a009454d80050a9a000c012c013001601e404d8097014201d405281a88047001400080070f5e252c5988935128a247c5da800b06aa008c4d58ae1235e2ba457781ad19fe412409c804d016601fc2e48114804700140078007002b0014001c00115222a4c0018a94801f0004005809b012e028401a801f01190006009800b0116033c0008c2b0e123b5c05180a5016a0c341b64007801e001c2a68014804314ec05d808c803f019c038809e803301b434b80d70d8e1c8404a80a6801f001c5458007000a004c005853b033e02ec0f98721011a178c03880a716160352000c64f00c634b476b8251003e000401b8f80800f1ebc002800b013600640038585001d00760058079002611fc03a4007800e001200cc0050f5e002c04d8007006a003c2c3819f0045003e4a18b9512962cc4009800b06aa28fc51a823f146d001e009800b009e11840178076800b0014009812f00b60014030800b01020082002c005001601ac00c80050226003c0098007003a22ec028401d8016004c0458079017e0f2c06f804706da032a003c00f000a004c00e88bb000e2a3c005808b200e14ec31c8030803b002c04580790796))) (q (ReplayFast.packedGroup 3 0x26002800102d2001403e809700b2029402f4007800a000414d4005800206dc0028053000200340db4005800206dc0028069001a025c004805908c1001600682c500ba20540488028800704f4000c00b0006000403540038026000c097805b000e00540a080050016000400780170026002c045802100ce020c038808f018200640d5802d041500660458021010601c404780c10a76143400f806720ae12dc8d4802b0335005e02580a9004100560098003025e006c002400f8006004c002812f0b0e12d40824007809e0012001c0070006007454d800f002900060008004801f001400980171175001e00380030642) (q (ReplayFast.packedGroup 1 0xc00381ab013a009a003c04510b21182001c00700060014000803303020fac3988169001208dc027824b0b863fdc61b895b077a336c06481e70839) (ReplayFast.packedGroup 0 0x81b7002200040028169012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462588 : (runProg 6 (evenMask 217) (s2462588,get4 s2462588 0) p2462588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h64 h91 h107 h112 h115 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462588 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u112 Z3300 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z953,Z3993,Z953,Z953⟩,Z1630,(R u112 Z2412 112)⟩,⟨⟨(R u71 Z303 71),Z3515,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z4086,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1829,(R Z2589 u122 122)⟩,⟨⟨Z554,Z3757,Z554,Z554⟩,(R Z1317 u122 122),(R u71 Z1991 71),Z2781⟩,⟨⟨(R u71 Z730 71),Z3911,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R u44 Z2237 44),Z2895⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1001,Z4013,Z1001,Z1001⟩,(R u65 Z1670 65),(R u112 Z2469 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3568,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1153 71),Z4106,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),Z2691⟩,⟨⟨(R Z601 u5 5),Z3805,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,Z2043,Z2801⟩,⟨⟨(R u1 Z806 1),Z3932,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,(R Z2300 u61 61),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z141,Z3378,Z141,Z141⟩,⟨Z1043,Z4032,Z1043,Z1043⟩,Z1720,(R u57 Z2497 57)⟩,⟨⟨Z424,Z3632,Z424,Z424⟩,⟨Z1202,(R Z4134 u115 115),Z1202,Z1202⟩,(R u6 Z1914 6),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,(R u121 Z2100 121),Z2820⟩,⟨⟨Z854,(R Z3953 u32 32),Z854,Z854⟩,Z1550,Z2334,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3446,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1752,Z2560⟩,⟨⟨Z472,Z3689,Z472,Z472⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z4157 u115 115),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1949 70),Z2757⟩,⟨⟨(R u70 Z677 70),Z3879,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1439,(R Z2142 u58 58),(R Z2858 u115 115)⟩,⟨⟨Z894,Z3974,Z894,Z894⟩,(R u91 Z1578 91),Z2365,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u112 Z3304 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z974 u52 52),Z4001,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1637,(R u112 Z2416 112)⟩,⟨⟨(R u71 Z311 71),Z3524,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),(R Z4090 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1837,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z564,Z3776,Z564,Z564⟩,(R Z1321 u122 122),(R u71 Z1999 71),Z2785⟩,⟨⟨(R u112 Z772 112),Z3916,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1491,(R (R u44 (R Z2244 u43 43) 44) u48 48),Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3331,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1013,Z4018,Z1013,Z1013⟩,(R u65 Z1681 65),(R u112 Z2476 112)⟩,⟨⟨(R u1 Z385 1),Z3589,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1163,Z4110,Z1163,Z1163⟩,Z1884,(R Z2695 u115 115)⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,Z1395,(R u112 Z2051 112),Z2805⟩,⟨⟨(R u65 Z821 65),Z3936,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,Z2304,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨(R Z1053 u69 69),Z4037,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,(R u57 Z2505 57)⟩,⟨⟨Z440,Z3644,Z440,Z440⟩,⟨Z1216,Z4138,Z1216,Z1216⟩,(R u6 Z1921 6),Z2736⟩,⟨⟨(R u6 Z650 6),Z3861,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,(R u121 Z2107 121),Z2829⟩,⟨⟨Z863,Z3957,Z863,Z863⟩,Z1563,Z2339,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3483,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4058,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1783 107),(R Z2566 u58 58)⟩,⟨⟨(R u107 Z504 107),Z3710,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1269,Z4161,Z1269,Z1269⟩,Z1958,Z2761⟩,⟨⟨(R u7 Z700 7),Z3883,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),(R (R Z2166 u108 108) u122 122),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z902,Z3978,Z902,Z902⟩,Z1615,(R u112 Z2369 112),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3308,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,Z4005,Z981,Z981⟩,(R u1 Z1644 1),(R u107 Z2421 107)⟩,⟨⟨Z315,Z3547,Z315,Z315⟩,⟨(R u7 Z1130 7),(R (R Z4096 u32 32) u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1851 u108 108),(R Z2620 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3783,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u91 Z1356 91),(R u71 Z2004 71),Z2790⟩,⟨⟨(R u112 Z781 112),Z3922,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1508,Z2277,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1027 u5 5),Z4023,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1687,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u65 Z402 65),Z3602,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1187 u32 32),Z4116,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1895,Z2700⟩,⟨⟨Z619,Z3827,Z619,Z619⟩,(R u91 Z1404 91),(R u57 Z2070 57),Z2811⟩,⟨⟨(R u65 Z830 65),Z3943,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1528,Z2317,Z3096⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3412,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1060 6),Z4043,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,(R u121 Z2522 121)⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,⟨(R u57 Z1234 57),Z4149,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1926,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3866,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R u44 Z2121 44),Z2840⟩,⟨⟨Z876,Z3966,Z876,Z876⟩,(R u91 Z1567 91),(R u112 Z2356 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3495,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1097 70),Z4062,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u44 Z1801 44),Z2571⟩,⟨⟨(R u107 Z513 107),Z3730,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1280,Z4165,Z1280,Z1280⟩,(R u7 Z1968 7),Z2766⟩,⟨⟨(R u71 Z714 71),Z3901,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,(R u107 Z2209 107),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z924 u27 27),Z3982,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1620,Z2380,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z4009,Z992,Z992⟩,(R u1 Z1655 1),(R u107 Z2427 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3560,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1146 71),(R Z4100 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1863,Z2687⟩,⟨⟨Z580,Z3789,Z580,Z580⟩,(R (R u91 Z1371 91) u123 123),Z2023,Z2794⟩,⟨⟨(R u1 Z795 1),(R Z3928 u115 115),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2283,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1035,Z4028,Z1035,Z1035⟩,Z1705,Z2488⟩,⟨⟨(R u65 Z411 65),Z3611,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1194,Z4120,Z1194,Z1194⟩,(R Z1903 u69 69),Z2707⟩,⟨⟨(R Z628 u69 69),Z3833,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1408 91),(R u57 Z2083 57),Z2815⟩,⟨⟨(R u65 Z837 65),Z3947,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1532,(R Z2326 u125 125),Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3437,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1069 6),Z4047,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1744,(R Z2537 u115 115)⟩,⟨⟨Z463,Z3670,Z463,Z463⟩,⟨(R u121 Z1249 121),(R Z4153 u115 115),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨(R u70 Z670 70),Z3875,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,(R u44 Z2128 44),(R Z2853 u115 115)⟩,⟨⟨Z884,Z3970,Z884,Z884⟩,(R u91 Z1572 91),Z2360,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3508,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u44 Z1817 44),Z2580⟩,⟨⟨(R u44 Z542 44),Z3746,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1294 u58 58),(R u7 Z1976 7),Z2771⟩,⟨⟨(R u71 Z723 71),Z3905,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R (R (R u107 Z2219 107) u108 108) u123 123),Z2890⟩,⟨⟨(R u91 Z935 91),(R Z3989 u32 32),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1625,(R (R Z2404 u43 43) u48 48),(R u112 Z3296 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3301,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,Z3994,Z956,Z956⟩,Z1634,(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨(R u71 Z308 71),Z3517,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1118 7),Z4087,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1831,(R Z2591 u122 122)⟩,⟨⟨Z555,Z3763,Z555,Z555⟩,(R Z1318 u122 122),(R u71 Z1993 71),Z2782⟩,⟨⟨(R u71 Z732 71),Z3912,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R u44 Z2238 44),Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,Z4014,Z1002,Z1002⟩,(R u65 Z1673 65),(R u112 Z2470 112)⟩,⟨⟨Z368,Z3570,Z368,Z368⟩,⟨(R u71 Z1155 71),(R Z4107 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2692⟩,⟨⟨(R Z602 u5 5),Z3806,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R u112 Z2045 112),Z2802⟩,⟨⟨(R u1 Z808 1),Z3933,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1518,(R Z2301 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z161,Z3380,Z161,Z161⟩,⟨Z1045,Z4034,Z1045,Z1045⟩,Z1721,(R u57 Z2499 57)⟩,⟨⟨Z431,Z3633,Z431,Z431⟩,⟨Z1204,Z4135,Z1204,Z1204⟩,(R u6 Z1915 6),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3858,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1413,(R u121 (R u107 Z2102 107) 121),Z2821⟩,⟨⟨Z856,(R Z3954 u32 32),Z856,Z856⟩,(R (R Z1555 u27 27) u32 32),Z2335,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3454,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z4054,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1768 u43 43),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z473,Z3690,Z473,Z473⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4158,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1950 70),Z2758⟩,⟨⟨(R u70 Z679 70),Z3880,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1450 u61 61),Z2150,Z2859⟩,⟨⟨Z895,Z3975,Z895,Z895⟩,(R u91 Z1579 91),(R u112 Z2366 112),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3305,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z975 u52 52),Z4002,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1638,(R u112 Z2418 112)⟩,⟨⟨(R u71 Z312 71),Z3534,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),(R Z4091 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1846 u108 108),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z565,Z3778,Z565,Z565⟩,(R u91 Z1351 91),(R u71 Z2000 71),Z2786⟩,⟨⟨(R u112 Z775 112),Z3917,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1499,(R (R u44 (R Z2248 u43 43) 44) u48 48),Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3333,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1019,(R Z4019 u32 32),Z1019,Z1019⟩,(R u65 Z1682 65),(R u112 Z2477 112)⟩,⟨⟨(R u1 Z386 1),Z3591,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1170,Z4111,Z1170,Z1170⟩,Z1886,(R Z2696 u115 115)⟩,⟨⟨Z613,Z3823,Z613,Z613⟩,(R (R Z1400 u27 27) u32 32),(R u112 Z2054 112),Z2806⟩,⟨⟨(R u65 Z824 65),Z3937,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,Z2306,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z189,Z3386,Z189,Z189⟩,⟨(R Z1054 u69 69),Z4039,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1730,(R u57 Z2506 57)⟩,⟨⟨Z443,Z3645,Z443,Z443⟩,⟨(R u57 Z1223 57),Z4139,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1923 6),Z2738⟩,⟨⟨(R u6 Z651 6),Z3862,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,(R u121 Z2109 121),Z2834⟩,⟨⟨Z868,Z3958,Z868,Z868⟩,Z1564,Z2346,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3486,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4059,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1795 u115 115),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u91 Z506 91),Z3712,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1274,Z4162,Z1274,Z1274⟩,(R u7 Z1962 7),Z2762⟩,⟨⟨(R u7 Z701 7),Z3884,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R (R Z2167 u108 108) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z905,Z3979,Z905,Z905⟩,Z1616,(R u112 Z2371 112),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3309 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z4006,Z986,Z986⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),(R Z4097 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2684⟩,⟨⟨(R Z577 u108 108),Z3784,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u91 Z1360 91),Z2005,Z2791⟩,⟨⟨(R u112 Z784 112),Z3925,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1509,Z2278,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1031,Z4025,Z1031,Z1031⟩,Z1693,(R u112 Z2485 112)⟩,⟨⟨(R u65 Z403 65),Z3606,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1189 u32 32),(R Z4117 u115 115),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1900 u69 69),Z2701⟩,⟨⟨Z622,Z3828,Z622,Z622⟩,(R u91 Z1405 91),(R u57 Z2072 57),Z2812⟩,⟨⟨(R u65 Z832 65),Z3944,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1529,(R Z2323 u125 125),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3413,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z4044,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1741,(R u121 Z2523 121)⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,⟨(R u57 Z1235 57),Z4150,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3868,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1427,Z2122,Z2841⟩,⟨⟨Z878,(R Z3967 u115 115),Z878,Z878⟩,Z1569,(R u112 Z2357 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3500,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1099 70),(R Z4077 u32 32),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u44 Z1804 44),Z2573⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3733,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨(R Z1291 u58 58),Z4166,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1971 7),Z2767⟩,⟨⟨(R u71 Z717 71),Z3902,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,(R u107 Z2214 107),Z2887⟩,⟨⟨Z925,Z3983,Z925,Z925⟩,Z1621,Z2382,(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z4010,Z998,Z998⟩,(R u1 Z1656 1),(R u112 Z2463 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3563,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1148 71),(R Z4101 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,Z2688⟩,⟨⟨Z590,Z3792,Z590,Z590⟩,(R (R u91 Z1372 91) u123 123),(R Z2033 u48 48),Z2796⟩,⟨⟨(R u1 Z798 1),Z3929,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2287,Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3373,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,Z4029,Z1037,Z1037⟩,Z1707,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z412 65),Z3613,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1196,Z4121,Z1196,Z1196⟩,Z1905,Z2713⟩,⟨⟨(R Z630 u69 69),Z3835,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1409 91),(R u121 (R u107 Z2093 107) 121),Z2817⟩,⟨⟨Z840,Z3948,Z840,Z840⟩,Z1533,(R Z2327 u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1071 6),Z4049,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1745,Z2541⟩,⟨⟨Z466,Z3675,Z466,Z466⟩,⟨(R u121 Z1251 121),(R Z4154 u115 115),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1944 70),Z2754⟩,⟨⟨(R u70 Z673 70),Z3876,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,(R u44 Z2130 44),(R Z2854 u115 115)⟩,⟨⟨Z886,Z3971,Z886,Z886⟩,(R u91 Z1573 91),Z2361,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,Z4083,Z1105,Z1105⟩,(R Z1822 u52 52),Z2583⟩,⟨⟨(R u44 Z543 44),Z3749,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1295 u58 58),(R u7 Z1978 7),Z2776⟩,⟨⟨(R u71 Z726 71),Z3906,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),(R (R (R u107 Z2220 107) u108 108) u123 123),Z2891⟩,⟨⟨(R Z947 u115 115),(R Z3990 u32 32),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1626,(R u112 (R u107 Z2409 107) 112),Z3297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u112 Z3302 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z962,Z3997,Z962,Z962⟩,Z1635,(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨(R u71 Z309 71),Z3519,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1120 7),Z4088,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1832,(R Z2592 u122 122)⟩,⟨⟨Z556,Z3765,Z556,Z556⟩,(R Z1319 u122 122),(R u71 Z1994 71),Z2783⟩,⟨⟨Z735,(R Z3913 u32 32),Z735,Z735⟩,Z1488,(R u44 Z2239 44),Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,Z4015,Z1003,Z1003⟩,(R u65 Z1676 65),(R u112 Z2471 112)⟩,⟨⟨(R u1 Z373 1),Z3582,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z4108,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,Z2693⟩,⟨⟨Z609,Z3810,Z609,Z609⟩,Z1390,(R u112 Z2048 112),Z2803⟩,⟨⟨(R u1 Z811 1),Z3934,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,(R Z2302 u61 61),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z163,Z3382,Z163,Z163⟩,⟨Z1048,(R Z4035 u32 32),Z1048,Z1048⟩,Z1722,(R u57 Z2502 57)⟩,⟨⟨Z433,Z3635,Z433,Z433⟩,⟨Z1207,Z4136,Z1207,Z1207⟩,(R u6 Z1918 6),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3859,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1414,(R u121 (R u107 Z2104 107) 121),Z2823⟩,⟨⟨Z858,Z3955,Z858,Z858⟩,(R u91 Z1561 91),Z2336,Z3198⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3456,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1079,Z4056,Z1079,Z1079⟩,(R u107 Z1774 107),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,⟨(R u121 Z1260 121),Z4159,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1951 70),Z2759⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,(R Z1451 u61 61),Z2161,Z2863⟩,⟨⟨Z896,Z3976,Z896,Z896⟩,Z1584,(R u112 Z2367 112),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3306 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z976 u52 52),(R Z4003 u115 115),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1639,(R u107 Z2419 107)⟩,⟨⟨(R u71 Z313 71),Z3545,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),(R Z4093 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1847 u108 108),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z567,Z3780,Z567,Z567⟩,(R u91 Z1353 91),(R u71 Z2002 71),Z2787⟩,⟨⟨Z777,Z3918,Z777,Z777⟩,Z1500,(R (R u44 Z2249 44) u48 48),Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1022,Z4020,Z1022,Z1022⟩,(R u65 Z1684 65),(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u65 Z396 65),Z3593,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1176,Z4112,Z1176,Z1176⟩,Z1890,(R Z2697 u115 115)⟩,⟨⟨Z616,Z3825,Z616,Z616⟩,(R u91 Z1402 91),Z2060,Z2807⟩,⟨⟨(R u65 Z826 65),Z3938,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1525,Z2307,Z3052⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨(R Z1056 u69 69),Z4041,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1731,Z2511⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,⟨(R u57 Z1225 57),(R Z4147 u115 115),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1924 6),Z2745⟩,⟨⟨(R u6 Z653 6),Z3863,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,Z2117,Z2835⟩,⟨⟨Z873,Z3962,Z873,Z873⟩,(R u91 Z1565 91),Z2348,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3488,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4060,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,Z2568⟩,⟨⟨(R u107 Z507 107),Z3713,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1275,Z4163,Z1275,Z1275⟩,(R u7 Z1965 7),Z2764⟩,⟨⟨(R u7 Z703 7),Z3886,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1459,(R Z2168 u122 122),(R Z2882 u52 52)⟩,⟨⟨Z911,Z3980,Z911,Z911⟩,Z1617,Z2372,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3310 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,Z4007,Z987,Z987⟩,(R u1 Z1650 1),Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3551,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),(R Z4098 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1857,Z2685⟩,⟨⟨(R Z578 u108 108),Z3786,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u91 Z1365 91),Z2011,Z2792⟩,⟨⟨Z786,Z3926,Z786,Z786⟩,Z1510,Z2280,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3351,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z4026 u115 115),Z1032,Z1032⟩,Z1696,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u65 Z405 65),Z3608,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1191,Z4118,Z1191,Z1191⟩,(R Z1901 u69 69),Z2703⟩,⟨⟨Z625,Z3829,Z625,Z625⟩,(R u91 Z1406 91),(R u57 Z2074 57),Z2813⟩,⟨⟨(R u65 Z834 65),Z3945,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1530,Z2324,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3415,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1065 6),Z4045,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1742,(R u121 Z2531 121)⟩,⟨⟨Z459,Z3665,Z459,Z459⟩,⟨(R Z1237 u27 27),Z4151,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3873,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2124,Z2846⟩,⟨⟨Z880,(R Z3968 u115 115),Z880,Z880⟩,Z1570,(R u112 Z2358 112),Z3211⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1100 70),Z4078,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1806,Z2577⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3735,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨(R Z1292 u58 58),Z4167,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1973 7),Z2768⟩,⟨⟨(R u71 Z720 71),Z3903,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),(R (R (R u107 Z2217 107) u108 108) u123 123),Z2888⟩,⟨⟨(R u91 Z926 91),Z3984,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1622,Z2396,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z4011,Z999,Z999⟩,(R u1 Z1658 1),(R u112 Z2464 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3564,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1150 71),Z4102,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,Z2689⟩,⟨⟨Z596,Z3801,Z596,Z596⟩,(R (R u91 Z1373 91) u123 123),(R u112 Z2039 112),Z2797⟩,⟨⟨(R u1 Z802 1),Z3930,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R Z2297 u61 61),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z4030,Z1039,Z1039⟩,Z1710,(R u57 Z2493 57)⟩,⟨⟨Z417,Z3620,Z417,Z417⟩,⟨Z1198,Z4122,Z1198,Z1198⟩,(R u6 Z1909 6),Z2719⟩,⟨⟨Z633,Z3837,Z633,Z633⟩,(R u91 Z1410 91),(R u121 Z2096 121),Z2818⟩,⟨⟨Z845,Z3951,Z845,Z845⟩,Z1534,(R Z2328 u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1073 6),(R Z4050 u32 32),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2548⟩,⟨⟨Z468,Z3680,Z468,Z468⟩,⟨(R u121 Z1252 121),(R Z4155 u115 115),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1946 70),Z2755⟩,⟨⟨(R u70 Z674 70),Z3877,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1433,(R u44 Z2132 44),(R Z2855 u115 115)⟩,⟨⟨Z889,Z3972,Z889,Z889⟩,Z1575,Z2362,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,(R Z4084 u115 115),Z1110,Z1110⟩,Z1826,Z2586⟩,⟨⟨(R u44 Z545 44),Z3750,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1307,Z1979,Z2777⟩,⟨⟨(R u71 Z727 71),Z3907,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R (R (R u107 Z2221 107) u108 108) u123 123),Z2892⟩,⟨⟨Z951,Z3991,Z951,Z951⟩,Z1627,(R u112 Z2410 112),(R u112 Z3298 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z973 u52 52),Z3998,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1636,(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨(R u71 Z310 71),Z3521,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1122 7),Z4089,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1835,(R Z2593 u122 122)⟩,⟨⟨Z559,Z3775,Z559,Z559⟩,(R Z1320 u122 122),(R u71 Z1997 71),Z2784⟩,⟨⟨Z768,(R Z3914 u32 32),Z768,Z768⟩,Z1490,(R u44 Z2243 44),Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,(R u65 Z1679 65),(R u112 Z2475 112)⟩,⟨⟨(R u1 Z377 1),Z3585,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1158,Z4109,Z1158,Z1158⟩,Z1883,(R Z2694 u115 115)⟩,⟨⟨Z610,Z3816,Z610,Z610⟩,Z1391,Z2049,Z2804⟩,⟨⟨Z814,Z3935,Z814,Z814⟩,Z1520,Z2303,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z187,Z3384,Z187,Z187⟩,⟨(R Z1051 u69 69),Z4036,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1724,(R u57 Z2503 57)⟩,⟨⟨Z437,Z3642,Z437,Z437⟩,⟨Z1212,Z4137,Z1212,Z1212⟩,(R u6 Z1920 6),Z2729⟩,⟨⟨(R u6 Z644 6),Z3860,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R u121 (R u107 Z2106 107) 121),Z2824⟩,⟨⟨Z860,Z3956,Z860,Z860⟩,Z1562,Z2337,Z3199⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3477,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),(R Z4057 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 Z1777 107),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u91 Z503 91),Z3707,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u121 Z1261 121),Z4160,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1952,Z2760⟩,⟨⟨(R u7 Z694 7),Z3882,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),(R (R Z2164 u108 108) u122 122),Z2875⟩,⟨⟨Z898,Z3977,Z898,Z898⟩,Z1614,(R u112 Z2368 112),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3307 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z977 u52 52),(R Z4004 u115 115),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1640,(R u107 Z2420 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3546,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),(R Z4095 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1850 u108 108),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z575 u108 108),Z3782,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u91 Z1354 91),(R u71 Z2003 71),Z2788⟩,⟨⟨(R u112 Z778 112),Z3921,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1502 u32 32),Z2276,Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1025 u5 5),Z4021,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u65 Z399 65),Z3596,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1184 u32 32),Z4114,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1892,(R Z2698 u115 115)⟩,⟨⟨Z618,Z3826,Z618,Z618⟩,(R u91 Z1403 91),Z2064,Z2808⟩,⟨⟨(R u65 Z828 65),Z3942,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1526,Z2311,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,(R Z4042 u115 115),Z1057,Z1057⟩,Z1733,(R u121 Z2519 121)⟩,⟨⟨Z451,Z3652,Z451,Z451⟩,⟨(R u57 Z1226 57),Z4148,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1925 6),(R Z2747 u125 125)⟩,⟨⟨Z656,Z3864,Z656,Z656⟩,Z1420,(R u44 Z2119 44),Z2836⟩,⟨⟨Z875,Z3965,Z875,Z875⟩,(R u91 Z1566 91),(R Z2351 u48 48),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3491,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4061,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,Z2570⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3725,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨Z1277,Z4164,Z1277,Z1277⟩,(R u7 Z1967 7),Z2765⟩,⟨⟨(R u7 Z706 7),Z3895,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,(R (R Z2169 u108 108) u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z919 u27 27),Z3981,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1619,Z2374,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3312,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,Z4008,Z990,Z990⟩,(R u1 Z1653 1),(R u107 Z2425 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3555,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),(R Z4099 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,Z2686⟩,⟨⟨(R Z579 u108 108),Z3787,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R u91 Z1370 91) u123 123),Z2017,Z2793⟩,⟨⟨Z792,(R Z3927 u115 115),Z792,Z792⟩,Z1511,Z2281,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3352,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,Z4027,Z1034,Z1034⟩,Z1701,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R u65 Z408 65),Z3610,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1193,Z4119,Z1193,Z1193⟩,(R Z1902 u69 69),Z2704⟩,⟨⟨(R Z627 u69 69),Z3830,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1407 91),(R u57 Z2081 57),Z2814⟩,⟨⟨(R u65 Z835 65),Z3946,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1531,(R Z2325 u125 125),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3417,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1067 6),Z4046,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1743,(R u121 Z2532 121)⟩,⟨⟨Z460,Z3668,Z460,Z460⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4152,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1940 70),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3874,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1429,Z2126,Z2847⟩,⟨⟨Z882,Z3969,Z882,Z882⟩,(R u91 Z1571 91),(R u112 Z2359 112),Z3231⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3505,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1102 70),Z4079,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u44 Z1810 44),Z2579⟩,⟨⟨Z527,Z3737,Z527,Z527⟩,(R Z1293 u58 58),(R u7 Z1974 7),Z2770⟩,⟨⟨(R u71 Z721 71),Z3904,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),(R (R u107 Z2218 107) u108 108),Z2889⟩,⟨⟨(R u91 Z929 91),Z3987,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1624,Z2398,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z4012,Z1000,Z1000⟩,Z1661,(R u112 Z2465 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3566,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1152 71),Z4104,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),Z2690⟩,⟨⟨Z599,Z3803,Z599,Z599⟩,(R (R u91 Z1374 91) u123 123),(R u112 Z2042 112),Z2800⟩,⟨⟨(R u1 Z804 1),Z3931,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R Z2299 u61 61),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3376,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z4031,Z1041,Z1041⟩,Z1715,(R u57 Z2496 57)⟩,⟨⟨Z421,Z3625,Z421,Z421⟩,⟨Z1200,Z4133,Z1200,Z1200⟩,(R u6 Z1912 6),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3839,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1411 91),(R u121 Z2098 121),Z2819⟩,⟨⟨Z847,Z3952,Z847,Z847⟩,Z1549,Z2329,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3445,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1074 6),Z4051,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,Z2551⟩,⟨⟨Z469,Z3684,Z469,Z469⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z4156 u115 115),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1947 70),Z2756⟩,⟨⟨(R u70 Z676 70),Z3878,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,Z2135,(R Z2857 u115 115)⟩,⟨⟨Z892,Z3973,Z892,Z892⟩,Z1576,Z2363,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1113 7),Z4085,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1828,(R Z2588 u122 122)⟩,⟨⟨Z548,Z3756,Z548,Z548⟩,Z1312,(R u71 Z1988 71),Z2780⟩,⟨⟨(R u71 Z729 71),Z3908,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R (R u107 Z2222 107) u123 123),Z2893⟩,⟨⟨Z952,Z3992,Z952,Z952⟩,Z1629,(R u112 Z2411 112),Z3299⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462588 ok2462588)
