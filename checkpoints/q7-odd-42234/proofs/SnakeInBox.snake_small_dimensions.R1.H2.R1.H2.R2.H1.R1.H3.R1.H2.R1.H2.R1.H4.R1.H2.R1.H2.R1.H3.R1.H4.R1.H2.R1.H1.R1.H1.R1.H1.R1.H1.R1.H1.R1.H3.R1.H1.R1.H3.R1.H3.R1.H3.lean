import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2457642 : Store4 := (node (node (node (node (node (node (lf 141839281733636) (lf 3228009) (lf 141839281733636) (lf 141839281733636)) (lf 10920940892388331929636) (lf 127007486173379) (lf 13429788191944442740780)) (node (node (lf 663569) (lf 11275395112) (lf 663569) (lf 663569)) (lf 12819226795) (lf 8781650092566125297862) (lf 141303956299961)) (node (node (lf 87421711769747) (lf 14228455464) (lf 87421711769747) (lf 87421711769747)) (lf 1414164371881811994) (lf 9298167940976408625308) (lf 141304224751841)) (node (lf 7084274890716363292816) (lf 8523341855) (lf 1892455) (lf 3457325))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (lf 8560118009301034107016) (lf 1044953874766020804) (lf 69826438291503)) (node (node (lf 86321931657363) (lf 15436144742) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 990910679573102740) (lf 17114816699)) (node (node (lf 4093911069) (lf 138550545711156) (lf 4093911069) (lf 4093911069)) (lf 35738222026781) (lf 1144037465621479630) (lf 3350935)) (node (lf 15235113123) (lf 1441187619047702576) (lf 131407143297191) (lf 3522871))) (node (node (node (lf 11342651529) (lf 1106053) (lf 11342651529) (lf 11342651529)) (lf 3288703013) (lf 7315497035) (lf 16040730801)) (node (node (lf 204823) (lf 12886089792) (lf 204823) (lf 204823)) (lf 103916265447589) (lf 136904298930329) (lf 2089087)) (node (node (lf 4228128799) (lf 136352327729216) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 123710025113761) (lf 3162383)) (node (lf 99517413499043) (lf 141300197728417) (lf 136904835916005) (lf 3342661))) (node (node (node (lf 647199) (lf 1785989) (lf 647199) (lf 647199)) (lf 15906349229) (lf 6376005711) (lf 2023651)) (node (node (lf 119307817394327) (lf 17046839422) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184565) (lf 123709890977949) (lf 9445881521099734106302)) (node (node (lf 8191210140627843104918) (lf 125359358771296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808193998979228) (lf 1603340847951945796) (lf 3244315)) (node (lf 6912548903) (lf 13758931139) (lf 16712016041) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 15637995717) (lf 16980484301)) (node (node (lf 1712273) (lf 12483354682) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 14027448525) (lf 141303956185273)) (node (node (lf 120407060603027) (lf 126455112319016) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648923) (lf 6510338079) (lf 141304224555201)) (node (lf 2617548835) (lf 140200686117051) (lf 1612349146718330950) (lf 3309873))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 3959808043) (lf 1044953874766020744) (lf 17114718415)) (node (node (lf 117108525670547) (lf 16912539772) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 990910679573102740) (lf 25502392428)) (node (node (lf 12684861595) (lf 14631256122) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 1144036915530023070) (lf 3514795)) (node (lf 55528088969251) (lf 106115691421857) (lf 8781695141208057757862) (lf 3522875))) (node (node (node (lf 630801) (lf 10200743941) (lf 630801) (lf 630801)) (lf 7315234853) (lf 13758980293) (lf 17248919729)) (node (node (lf 86871620378758) (lf 1786001) (lf 86871620378758) (lf 86871620378758)) (lf 846777897163571364) (lf 138003676373211) (lf 210015244501054)) (node (node (lf 4228112407) (lf 15034122336) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 8302034753247350751392) (lf 3293455)) (node (lf 125905692598437) (lf 9445602264933595480224) (lf 1908967) (lf 3342667))) (node (node (node (lf 1695889) (lf 15435874309) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 7449731143) (lf 1859763)) (node (node (lf 101715094446217) (lf 105563317338136) (lf 101715094446217) (lf 101715094446217)) (lf 106115288604825) (lf 139103053766861) (lf 9408965512754617893054)) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (lf 35738356244511) (lf 13134568226422339960868) (lf 3457315)) (node (lf 96218610196643) (lf 125908377182403) (lf 199018987487306) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (lf 101716168335497) (lf 14564253833) (lf 1135037413527748780)) (node (node (lf 10403111059) (lf 1736839) (lf 10403111059) (lf 10403111059)) (lf 11215841098488869093392) (lf 15101206733) (lf 1153058410315186360)) (node (node (lf 120409073901723) (lf 102266661453876) (lf 120409073901723) (lf 120409073901723)) (lf 9224227824150620029098) (lf 8523603999) (lf 17248821441)) (node (lf 11208532131) (lf 140200551866527) (lf 13208364209916567142438) (lf 3473717))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 120410416455883) (lf 1144045712428351662)) (node (node (lf 117110136316053) (lf 10201735192) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 15101272277) (lf 208915598770236)) (node (node (lf 14832378013) (lf 136351925076026) (lf 14832378013) (lf 14832378013)) (lf 68723839311925) (lf 193520556818464) (lf 3211529)) (node (lf 55528894308389) (lf 141300197744825) (lf 1908841) (lf 3350935))) (node (node (node (lf 1679505) (lf 12080685108) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 14832771277) (lf 17248690353)) (node (node (lf 10330320810210796666888) (lf 15302008932) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846777897163456660) (lf 999920078253801626) (lf 141304358953183)) (node (node (lf 12819112095) (lf 16913170556) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 15504023779) (lf 3227925)) (node (lf 8412490009117514285188) (lf 13624713411) (lf 15638257833) (lf 3359063))) (node (node (node (lf 1433759) (lf 16912449541) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 14966989007) (lf 17114783975)) (node (node (lf 6789122479188201341064) (lf 125354526933016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864792845361676440) (lf 123709890928797) (lf 141304359002305)) (node (node (lf 87046201075363972919820304) (lf 139653278580836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 8523358271) (lf 125909316706469) (lf 3211559)) (node (lf 783718705347707014) (lf 125908377247941) (lf 1941613) (lf 3539301)))) (node (node (node (node (lf 73733) (lf 3473785) (lf 73733) (lf 73733)) (lf 8560118009301034123428) (lf 15638143173) (lf 7449927727)) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 121510599237829) (lf 17114833147)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (lf 9224227823600260169882) (lf 140202833862863) (lf 3195139)) (node (lf 11476983971) (lf 1144019871287591070) (lf 135805324288167) (lf 3408183))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (lf 102266259734699) (lf 119860593524939) (lf 17248936169)) (node (node (lf 7822230220957683957892) (lf 12080783412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 169328817643540) (lf 14564368537) (lf 1153060609606910140)) (node (node (lf 8117414157133615939732) (lf 14631305280) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 141302345490653) (lf 3244301)) (node (lf 88255274414894044227608580) (lf 106115557171361) (lf 66527500738601) (lf 3506497))) (node (node (node (lf 918828892453732484) (lf 12885991488) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685025453) (lf 15906611405) (lf 1153052362329948336)) (node (node (lf 1261025489527668744) (lf 16644186232) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170428463366166) (lf 1126021967331803290) (lf 140204578824383)) (node (node (lf 14966579355) (lf 15436824678) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 15504007331) (lf 3424537)) (node (lf 2751782947) (lf 15235375299) (lf 16712016101) (lf 3490135))) (node (node (node (lf 1187857) (lf 1187847) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 16040714443) (lf 25233924200)) (node (node (lf 7969822190145161576584) (lf 139648178307096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116998273120665752) (lf 139103053717661) (lf 17249067233)) (node (node (lf 106113677893785) (lf 138555109113976) (lf 106113677893785) (lf 106113677893785)) (lf 4228341791) (lf 1062977070778040484) (lf 3522857)) (node (lf 26940786663461) (lf 1468229558850871302) (lf 8389501005) (lf 3457383))))) (node (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 1035941177349128326) (lf 16980484325)) (node (node (lf 1187977) (lf 12080021511) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 1712209) (lf 136905775456441)) (node (node (lf 102815008792731) (lf 14631108648) (lf 102815008792731) (lf 102815008792731)) (lf 1414163272302936090) (lf 1826911) (lf 141304224751809)) (node (lf 8264866511433774596240) (lf 96114251527134608856825886) (lf 61029942616103) (lf 3178801))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (lf 1400875) (lf 972891882010476680) (lf 17114718439)) (node (node (lf 99516071190675) (lf 16643981319) (lf 99516071190675) (lf 99516071190675)) (lf 12953460909) (lf 120960776315028) (lf 16846119099)) (node (node (lf 4093878293) (lf 139650057355316) (lf 4093878293) (lf 4093878293)) (lf 68723839311931) (lf 1008928926708908190) (lf 3416479)) (node (lf 8338730055520019054755) (lf 1441187619047702560) (lf 135805189808295) (lf 3359035))) (node (node (node (lf 6198790635083801870468) (lf 1187845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094042157) (lf 7315529805) (lf 17248919785)) (node (node (lf 253975) (lf 1736721) (lf 253975) (lf 253975)) (lf 103916265447573) (lf 16711884953) (lf 69826438225983)) (node (node (lf 6375612447) (lf 138551351017536) (lf 6375612447) (lf 6375612447)) (lf 139101174472891) (lf 123709890961617) (lf 3211535)) (node (lf 125905692565667) (lf 7121298999747529801888) (lf 15638257893) (lf 3227975))) (node (node (node (lf 9961593105864873607174) (lf 15033475168) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 7449747535) (lf 2023603)) (node (node (lf 119309428007063) (lf 92369177608216) (lf 119309428007063) (lf 119309428007063)) (lf 101716973658265) (lf 121510733455565) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 1603340847951945764) (lf 3277083)) (node (lf 6912532515) (lf 14295802051) (lf 1908905) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 101716168335525) (lf 13356277897) (lf 16980484269)) (node (node (lf 10134659219) (lf 12885426183) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 15101206735) (lf 141303956054201)) (node (node (lf 120409073885339) (lf 136350717116456) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276699) (lf 69825498701903) (lf 17249018081)) (node (lf 2885984291) (lf 140200686117039) (lf 1612349146718330918) (lf 3375413))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (lf 3959775267) (lf 1044953874766004360) (lf 17114718383)) (node (node (lf 117110136283283) (lf 17046683655) (lf 117110136283283) (lf 117110136283283)) (lf 12148170915) (lf 778263) (lf 208915598770236)) (node (node (lf 14832345243) (lf 123157785346106) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 1843297) (lf 3547567)) (node (lf 55528894275619) (lf 141300197744829) (lf 9076843046387410583718) (lf 3178813))) (node (node (node (lf 9887797121271134814212) (lf 10201636888) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315365933) (lf 14832738507) (lf 15906513073)) (node (node (lf 86871553228934) (lf 15033171985) (lf 86871553228934) (lf 86871553228934)) (lf 846777897163571348) (lf 122610379350171) (lf 1720444884026638398)) (node (node (lf 6375596055) (lf 15302557796) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 9445746397716005126304) (lf 3326223)) (node (lf 125906229469349) (lf 9445602264933327044768) (lf 15638257833) (lf 3178833))) (node (node (node (lf 1302663) (lf 15436128358) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 7449862223) (lf 137455464104114)) (node (node (lf 119309428007061) (lf 14228324376) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184553) (lf 139103053766813) (lf 141304359002361)) (node (node (lf 53330676293661) (lf 126459138850916) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 128108474425541) (lf 3178789)) (node (lf 127004935774371) (lf 14295867589) (lf 199018987487274) (lf 3391845)))) (node (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (lf 101716705222821) (lf 14564335813) (lf 1957999)) (node (node (lf 12013723795) (lf 1785863) (lf 12013723795) (lf 12013723795)) (lf 11215908654132681342992) (lf 1712333) (lf 1153058410315055288)) (node (node (lf 120409073868947) (lf 105565196386356) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029082) (lf 123710025195727) (lf 9482770506747171569856)) (node (lf 11476967587) (lf 864796144299262110) (lf 1612349146650951718) (lf 3506485))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 120410282221763) (lf 17248936173)) (node (node (lf 117110136348821) (lf 11274616849) (lf 117110136348821) (lf 117110136348821)) (lf 837768498751226002) (lf 136904298930389) (lf 141304224768237)) (node (node (lf 12684861589) (lf 138550948364346) (lf 12684861589) (lf 12684861589)) (lf 68723839311917) (lf 1585320401457250336) (lf 3227913)) (node (lf 55528894341157) (lf 106115691323553) (lf 66527500755045) (lf 3375425))) (node (node (node (lf 1417373) (lf 12482723845) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 15906513101) (lf 1153052362330144976)) (node (node (lf 1261025489527685140) (lf 15435874321) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 20804255782) (lf 1126021967399051418) (lf 141304358953151)) (node (node (lf 14966595743) (lf 17047388286) (lf 14966595743) (lf 14966595743)) (lf 139101174472885) (lf 15369789635) (lf 3277077)) (node (lf 8412526037914533249156) (lf 15235326147) (lf 16712016101) (lf 3408215))) (node (node (node (lf 1695903) (lf 16912523388) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 16040730831) (lf 139654621749478)) (node (node (lf 7969714099905612644488) (lf 126454038577176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116998273120764072) (lf 139103322218701) (lf 17249067257)) (node (node (lf 106113677910169) (lf 136354877866086) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956079) (lf 128108474179749) (lf 3227943)) (node (lf 1035923583082487942) (lf 8412670172895966150788) (lf 8389501029) (lf 3359079)))) (node (node (node (node (lf 172037) (lf 3506553) (lf 172037) (lf 172037)) (lf 8560081976655523119240) (lf 14564237449) (lf 8523735119)) (node (node (lf 29139004497941) (lf 15301640199) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 121510599237781) (lf 16980599003)) (node (node (lf 2214830107) (lf 125356405981236) (lf 2214830107) (lf 2214830107)) (lf 1548349) (lf 140202833862815) (lf 3219847)) (node (lf 12013854883) (lf 1144019321196232862) (lf 131407143526599) (lf 3424567))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 102266259726498) (lf 119860593516738) (lf 16040927409)) (node (node (lf 7822230220957885309060) (lf 12482723857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 169328347742228) (lf 136903762026649) (lf 1153060609606779068)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (lf 95509714830349899919622172) (lf 123710025179345) (lf 3260685)) (node (lf 95119098552483) (lf 141300197728441) (lf 1621353597059760168) (lf 3522881))) (node (node (node (lf 253969) (lf 1736709) (lf 253969) (lf 253969)) (lf 15906250925) (lf 8707854109071898132676) (lf 1153052362061512880)) (node (node (lf 101715094462613) (lf 16912449553) (lf 101715094462613) (lf 101715094462613)) (lf 170428463366166) (lf 123709890978005) (lf 140204310257855)) (node (node (lf 12819095703) (lf 16644784248) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 1035953273856082082) (lf 3490073)) (node (lf 56627600613411) (lf 1017924579749298371) (lf 136904835899561) (lf 3318163))) (node (node (node (lf 139273) (lf 1105937) (lf 139273) (lf 139273)) (lf 12819243183) (lf 14966972615) (lf 3080313)) (node (node (lf 7969822190145161560200) (lf 98967321215016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 8265136760400524181660) (lf 17249067201)) (node (node (lf 123705863938201) (lf 139654620758136) (lf 123705863938201) (lf 123705863938201)) (lf 8523341883) (lf 1044961022799544484) (lf 3162411)) (node (lf 22542605918217) (lf 13893165251) (lf 8389500973) (lf 3539303))))) (node (node (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (lf 10920940892388331929608) (lf 14027382981) (lf 15906676941)) (node (node (lf 1319057) (lf 12080701492) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 1513254010252525584) (lf 136905775325369)) (node (node (lf 120407194837147) (lf 123156577386536) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371814563866) (lf 6510338127) (lf 17249050849)) (node (lf 8265006124671624773776) (lf 106115691405487) (lf 57731273252903) (lf 3244337))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (lf 3959791659) (lf 1044949476048404616) (lf 16040911055)) (node (node (lf 117108257235091) (lf 16644104312) (lf 117108257235091) (lf 117108257235091)) (lf 12953460905) (lf 118761551593620) (lf 1144052860663316666)) (node (node (lf 10805813403) (lf 105565599039546) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 1144037465621479582) (lf 3449251)) (node (lf 1351717) (lf 1441187619047604256) (lf 9076870068535266394310) (lf 3391803))) (node (node (node (lf 237585) (lf 1089553) (lf 237585) (lf 237585)) (lf 7315267629) (lf 7315497029) (lf 15906709713)) (node (node (lf 87421443301523) (lf 1736849) (lf 87421443301523) (lf 87421443301523)) (lf 101716973625493) (lf 1117015867454554264) (lf 210015244632158)) (node (node (lf 2080595991) (lf 139650862661696) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 123709890896033) (lf 3244303)) (node (lf 125906229436579) (lf 9445602264933595545776) (lf 128108608659625) (lf 3195211))) (node (node (node (lf 1302673) (lf 15301640197) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 6375989323) (lf 2056419)) (node (node (lf 101715631349909) (lf 98966247473176) (lf 101715631349909) (lf 101715631349909)) (lf 136901614280873) (lf 139103053766869) (lf 9445881521099197104318)) (node (node (lf 53328528793625) (lf 136354475212896) (lf 53328528793625) (lf 53328528793625)) (lf 4362592315) (lf 1603338648727093284) (lf 3277089)) (node (lf 6912598055) (lf 15369543875) (lf 16712016041) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 14564335815) (lf 139104127590605)) (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 1712335) (lf 136904835801273)) (node (node (lf 102815008776339) (lf 138549740404776) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 69825498701855) (lf 17249018049)) (node (lf 2886000675) (lf 140200686117023) (lf 13208364209916567142438) (lf 3391797))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 1663051) (lf 140203773452495)) (node (node (lf 99516339658901) (lf 17046757502) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 581655) (lf 25502392380)) (node (node (lf 10805813397) (lf 125356808634426) (lf 10805813397) (lf 10805813397)) (lf 35738221977645) (lf 53332689952801) (lf 3383707)) (node (lf 29140078370853) (lf 106115691389105) (lf 9076870068535266164902) (lf 3277117))) (node (node (node (lf 1286289) (lf 11275378728) (lf 1286289) (lf 1286289)) (lf 90673421238059478307651620) (lf 15906480331) (lf 17248886961)) (node (node (lf 1253401) (lf 15033573472) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 121510733373595) (lf 1720444884026638398)) (node (node (lf 6375858207) (lf 15436775526) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 9445746397715736690848) (lf 3178773)) (node (lf 125906229502117) (lf 9445602263833815416992) (lf 16712016103) (lf 3211601))) (node (node (node (lf 1433735) (lf 16643981317) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 14027448523) (lf 17114800375)) (node (node (lf 101715631349897) (lf 14630977560) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184537) (lf 123709890928845) (lf 17249067261)) (node (node (lf 53330676293657) (lf 136354743648356) (lf 53330676293657) (lf 53330676293657)) (lf 4362592303) (lf 130307497681093) (lf 3309861)) (node (lf 127005338443943) (lf 15369609413) (lf 199018852991018) (lf 3424613)))) (node (node (node (node (lf 873787397950718084) (lf 3424633) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222793) (lf 15638077637) (lf 8523735143)) (node (node (lf 12013756563) (lf 1785991) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 15101206733) (lf 1121531562716496056)) (node (node (lf 837756402579759250) (lf 14228553780) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224227824150619963546) (lf 140202833862875) (lf 3162371)) (node (lf 12013838499) (lf 1144019871287689390) (lf 135805726957799) (lf 3522869))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (lf 102816082649251) (lf 120410416439491) (lf 16040960209)) (node (node (lf 6641530511650192507012) (lf 11275477032) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 123709622493337) (lf 141304224653533)) (node (node (lf 14832345237) (lf 139650460008506) (lf 14832345237) (lf 14832345237)) (lf 68723839311901) (lf 1585320401457250336) (lf 3178765)) (node (lf 88253503491431971867082756) (lf 141300197744817) (lf 57731273498665) (lf 3408193))) (node (node (node (lf 1679517) (lf 12483338298) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 14832738501) (lf 1153052362330144944)) (node (node (lf 1261021641035644936) (lf 15436226662) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 20804255766) (lf 9224371956933029609626) (lf 141304358887647)) (node (node (lf 10671579287) (lf 15034171488) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 15369789603) (lf 3375385)) (node (lf 8412526040113556504708) (lf 13624729795) (lf 1908965) (lf 3424599))) (node (node (node (lf 1695919) (lf 17046683653) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 13893198023) (lf 2039929)) (node (node (lf 7969822190145161576596) (lf 136349643374616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116998273120764056) (lf 139103322218653) (lf 141304358969569)) (node (node (lf 123705863954585) (lf 138553901154406) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956063) (lf 130307497435301) (lf 3408169)) (node (lf 1035923583015338118) (lf 1630279) (lf 7315693645) (lf 3408231)))) (node (node (node (node (lf 303109) (lf 3539321) (lf 303109) (lf 303109)) (lf 8560118005452542083208) (lf 15637979273) (lf 8523735087)) (node (node (lf 1243008891927830532) (lf 15301927012) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 12953460911) (lf 121510330671253) (lf 16980598971)) (node (node (lf 1946378261) (lf 126455917625396) (lf 1946378261) (lf 1946378261)) (lf 35738222026805) (lf 140202699612367) (lf 3227907)) (node (lf 15235080355) (lf 1581121) (lf 131407143526567) (lf 3473719))) (node (node (node (lf 9739988966106397196292) (lf 1105925) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417261) (lf 1679437) (lf 17248936145)) (node (node (lf 1237015) (lf 12483436602) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 16711950553) (lf 1139548160517701820)) (node (node (lf 2214846491) (lf 125357211287616) (lf 2214846491) (lf 2214846491)) (lf 106115557187765) (lf 141302345490649) (lf 3293453)) (node (lf 99517145063587) (lf 106115557105825) (lf 1621361843598295080) (lf 3547567))) (node (node (node (lf 385041) (lf 1736837) (lf 385041) (lf 385041)) (lf 12684992677) (lf 1695823) (lf 1153051262549885104)) (node (node (lf 119307280507029) (lf 16912621692) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703145) (lf 123709890977997) (lf 140203773386943)) (node (node (lf 14966579351) (lf 16913219708) (lf 14966579351) (lf 14966579351)) (lf 7084401006900703232156) (lf 1876069) (lf 3162395)) (node (lf 3154452519) (lf 1613893) (lf 15638241449) (lf 3375457))) (node (node (node (lf 270353) (lf 1187975) (lf 270353) (lf 270353)) (lf 16040468655) (lf 16040714439) (lf 25233924200)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 34638710399019) (lf 9298167940976811278492) (lf 141304358772929)) (node (node (lf 123708011454621) (lf 139654889193596) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705567) (lf 1062975421309026468) (lf 3195179)) (node (lf 57727112241189) (lf 15503777987) (lf 68726792429645) (lf 3178857))))) (node (node (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (lf 10920940892388331913224) (lf 14564253893) (lf 15906676909)) (node (node (lf 1450129) (lf 12482723847) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 14027448525) (lf 141303956185305)) (node (node (lf 102814874558611) (lf 125355600674856) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 8523620447) (lf 17249050817)) (node (lf 8265006124671490523280) (lf 106115691405471) (lf 61029808136231) (lf 3260721))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (lf 3154468899) (lf 1044953874094915720) (lf 16040911023)) (node (node (lf 99516339626131) (lf 16912449543) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 120960574849172) (lf 2072701)) (node (node (lf 10537361557) (lf 14228602938) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 1144037465621381278) (lf 3482023)) (node (lf 29139809902627) (lf 1441187618913386528) (lf 9076870068535266394278) (lf 3440955))) (node (node (node (lf 368657) (lf 1187973) (lf 368657) (lf 368657)) (lf 4094009381) (lf 14027432139) (lf 17248919761)) (node (node (lf 83573018345606) (lf 1785873) (lf 83573018345606) (lf 83573018345606)) (lf 103915996881045) (lf 122610379350219) (lf 210015244632126)) (node (node (lf 6375596059) (lf 1786068) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 9445746397716005191888) (lf 3260687)) (node (lf 99517413531813) (lf 9445602264933595545760) (lf 16712016103) (lf 3293515))) (node (node (node (lf 1433745) (lf 15301910628) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 6375989319) (lf 2056371)) (node (node (lf 119307817394325) (lf 102264782405656) (lf 119307817394325) (lf 119307817394325)) (lf 136901614280857) (lf 121510733455517) (lf 9445881518900173848766)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244527) (lf 1603340847750348836) (lf 3391779)) (node (lf 88859811084653856798556166) (lf 117111747289283) (lf 7449976875) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 101716705222823) (lf 15638143175) (lf 139104127590573)) (node (node (lf 12013707411) (lf 1736711) (lf 12013707411) (lf 12013707411)) (lf 35737416605737) (lf 15101206735) (lf 1153058410315186392)) (node (node (lf 120407194820755) (lf 139649252048936) (lf 120407194820755) (lf 120407194820755)) (lf 7010609527555859234970) (lf 8523604047) (lf 141303956119745)) (node (lf 1306066984232058915) (lf 140200551866543) (lf 1612345848116068390) (lf 3424565))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (lf 96218878664867) (lf 181424653697099) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 10200743953) (lf 117108525703317) (lf 117108525703317)) (lf 12550824099) (lf 188022797156374) (lf 208915598770236)) (node (node (lf 12684894365) (lf 126456320278586) (lf 12684894365) (lf 12684894365)) (lf 35738221977629) (lf 193520556818512) (lf 3178761)) (node (lf 55528357437477) (lf 106115691389089) (lf 9076870067985174806694) (lf 3277119))) (node (node (node (lf 1417361) (lf 12080021509) (lf 1417361) (lf 1417361)) (lf 11879686315) (lf 14027432133) (lf 15638077617)) (node (node (lf 13745439023113) (lf 15301640209) (lf 13745439023113) (lf 13745439023113)) (lf 846776247694688404) (lf 1126021967399051466) (lf 141304358985951)) (node (node (lf 10805829787) (lf 16644735096) (lf 10805829787) (lf 10805829787)) (lf 106115557138605) (lf 9445746396616225063072) (lf 3195157)) (node (lf 6641602578041397330052) (lf 13356277955) (lf 136904835915945) (lf 3342673))) (node (node (node (lf 1695879) (lf 16644087928) (lf 1695879) (lf 1695879)) (lf 7449468971) (lf 14027448519) (lf 16712130791)) (node (node (lf 119309428072601) (lf 123155503644696) (lf 119309428072601) (lf 119309428072601)) (lf 136901614182553) (lf 139103322218709) (lf 141304359002337)) (node (node (lf 87045020344130017658339344) (lf 138553766936676) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362592287) (lf 130307497681061) (lf 3162407)) (node (lf 127005338427555) (lf 15369674949) (lf 199018987208746) (lf 3457381)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 14027366537) (lf 7449927759)) (node (node (lf 801725406134829203) (lf 15033171975) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879702701) (lf 1843409) (lf 1153058409375531192)) (node (node (lf 981871590655615122) (lf 14631206964) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224218816401005428890) (lf 123710025195679) (lf 3187075)) (node (lf 15235063971) (lf 1144019871287689374) (lf 131407277777063) (lf 3359031))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (lf 95669055742114) (lf 113263389532354) (lf 16040960177)) (node (node (lf 7822122132367603810436) (lf 12080021521) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 169328817643556) (lf 16711885013) (lf 1153060609606910172)) (node (node (lf 14832607389) (lf 14228652096) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 193520556703776) (lf 3195149)) (node (lf 88255274378863047984037892) (lf 106115557171377) (lf 66527500754985) (lf 3440961))) (node (node (node (lf 1679533) (lf 12885426181) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 15906480325) (lf 1071986469257216176)) (node (node (lf 1261025489527685128) (lf 16643981329) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 20804059158) (lf 1126020867820175514) (lf 141304358756543)) (node (node (lf 12819095707) (lf 15302606948) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 15504007363) (lf 3408153)) (node (lf 1368103) (lf 15235342531) (lf 15638241449) (lf 3473751))) (node (node (node (lf 927837191354318982) (lf 17046741118) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 14966972619) (lf 25233924200)) (node (node (lf 7969822186296669536392) (lf 138548666662936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116994424494424216) (lf 139103053717709) (lf 141304358969537)) (node (node (lf 123708011454623) (lf 139653412798566) (lf 123708011454623) (lf 123708011454623)) (lf 4228341807) (lf 1062977070778040516) (lf 3457321)) (node (lf 1384489) (lf 6912860231) (lf 7315693613) (lf 3424615)))) (node (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (lf 8560118009301034123400) (lf 14564335753) (lf 69826438291535)) (node (node (lf 1243022086335799300) (lf 15435874311) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 106114751766697) (lf 120960776315076) (lf 17114816731)) (node (node (lf 2214830101) (lf 136351522422836) (lf 2214830101) (lf 2214830101)) (lf 35738222026797) (lf 140202699612319) (lf 3260675)) (node (lf 12013887651) (lf 35738356260913) (lf 135805726941351) (lf 3506487))) (node (node (node (lf 9740061023700435124228) (lf 1089543) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315234859) (lf 5167996997) (lf 17248936113)) (node (node (lf 2080579607) (lf 12885426193) (lf 2080579607) (lf 2080579607)) (lf 103915996995733) (lf 15101272217) (lf 1153060608667254972)) (node (node (lf 2214846487) (lf 126456722931776) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 141302345490641) (lf 3326221)) (node (lf 125905424130211) (lf 141300197728433) (lf 15638257893) (lf 3227973))) (node (node (node (lf 647185) (lf 1785861) (lf 647185) (lf 647185)) (lf 15906218149) (lf 5436465223) (lf 2056439)) (node (node (lf 101715631349911) (lf 17046683665) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703129) (lf 139103322218715) (lf 9445881521099734106334)) (node (node (lf 14966841503) (lf 17047437438) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 59930430971941) (lf 3195163)) (node (lf 56628003282983) (lf 178125984538628) (lf 2040041) (lf 3408225))) (node (node (node (lf 401425) (lf 10201653272) (lf 401425) (lf 401425)) (lf 11745452199) (lf 16040845519) (lf 25233924200)) (node (node (lf 155033153011739) (lf 105564391079976) (lf 155033153011739) (lf 155033153011739)) (lf 1414164371881812010) (lf 9298154428528259072156) (lf 17249050873)) (node (lf 123708011454617) (lf 8523341871) (lf 1062977070777794724) (lf 3309867)) (node (lf 57727649128485) (lf 15503843527) (lf 68726792429613) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p2457642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4e044808716a317c432e4b4f8be61aaa2c6c58d16652d2e16989e50f3516362c688d5034a021c04185cb0436075c110855d0b962d1c470867b10221cb43cb82d7169623045a6c37105a52d2e17480c111611c664108718933f267c0314b49955623025a3c089010e0144027862313b62d0e3088656967f091c12083a6813f1d3404f4b3581820b5a596c0c305a9163641281a5166a2cb459f868b11b219dc408872d0fe6163445c8b4311c2185404380830b16075c5a2c5e3043511062f785eb088210ba5a1c6ed0df623744608b418be6263a2c6cb3f0d16236433b88110e5a20c43f987eb0aba0224043808300a2013c16e88c1163e238437688dd0c2217cc2b083dd0bc6109410d865707ea075c309858c967f021c0418b3d8bc60882596c089010e2cd45968b3b8be22ce62f1865c966f026c15c4b358b662cce46c8b31896e2312596c7eb034a15841ee8b2c965f0c741d14b2d8b020224043808300d2019c43e85e3043610940fa801308052cae32c8b298c262c9e0f0858a964b0c7415b4b2390222c863968831163f185455c49db8112021c37689da963b078445a47358e6a012a58dc089010e16c432e4b198b92196a58bc33116252c5618d8b138d5a2c46518867a930f261c40a4b0f87120f224cec71713392c361b1831b07912c2e4128b098be61aa2583c3310d592c161e8844907e528d63838b031416182451a4b038d761ae427c8a8096031ab44118aff8e5a20c44c84a83892a2a0a505c35714152bf6229844f0aed2bee3138af983de169a57acaf515ef13cc30686b695eb28f435b86b909ea282a579c45900b213d43084af1820a1342577c45507e52bb6313865a95cf013c02880890c221972571cae30c1a183c5734aeb8aa215ea574cae30c161824573c9a300b22b961ab86ba95c71adc35c835513452b8634d895a934713ac4d14adf88f211b432d4add8c522b6e246865a95b312fc2a64ad787fe169256ac6230b49273631389cc953317242d3479595321e52532c13108b22992569c2a507892b461f2857a959f0a6c32d4a8f86e22a3a566c65d04fa194a565c8130cf12b2641b8ac794b219da562c3ff0c4a1692561c04101f12b061f784a8957f0dec53e4abd8be6219255dc25d00b12ae61b886c6956f0b9c3494ab585ce1a42559c6a9156327ec4114aaf8bb21a52556c72d106229f2555c50715530dc436447d5902e1f52553c4c30d2d2a9641987d09547130c34a4aa184ba0b3254fc9d30fd12a1e54388648f5f1d1c40587ae953b072c2eb857895370d6c1ac8a9a9427007400d8a1288c711842314a2185ba288254dc60900b12a6633f872b10392a5e154833d05911d2e16e82a507851c8603187210e952a5608983189527181402c4a9186a61aea3bcc72b0ef12a3e5028678951b187c3624a8b93f61fa2544c5e50d292a1e00f801d0ac92a161f785769507181432e4a818c12299253fc9850f1d29f628386c894f7299c3ba4a798c5a1b7a53bc9fb0fb929d6142807694e71c943f04a718b8e1a3a537ca690f69118e23186c48f571eac19d4a6d8eb61ca4535c81b0cf529a6413878c94cf209c3f54a658c160162531c81b14c31f943ad49e593ca1b1a52fc5df0d1d164e30a859294bb0fac24f4a5b8f2e20cc3d94a598e4a20523aec81f0eb9295e40a88170f6d295630d86c694a7018c07f87430ebf20843af4a51948e1e2a527c507149129362838a4b8c2a1b12524c67b13fa1b22523c72d10621b22522c3490625290e25e854c94830fc402c477786461ab2393c7270eed28fe2ec868e87cf0f9c24f4a3d8c1e016251dc5cf14730bac3484a378c461b8251ac4f70d6d28ce33f86ad1463204c517c827104928b639188250d5928ae387868e9453265c3c54a278bca2822512c5e50d1d288e24b854c93e727cc3bb49ef93de1e5a510c2a50799287e30985a6943b1cb441886c6943717943484a198e561e5250bc2eb142b0a9410f4a13857628463c68a0f8e462836409867a94170d5402c4a0985ca1a52503c7ef0f2128164088a038e5a20c44ee4a0185ba072c10c49ff8cfe1b1c4fec81113f720cc41849f993a620424fbc56513eb26e433e49f3901a20624f8c83113df1cb44f6c8110cf51dce40787728f471cb43d149eb803a006c15d49e9903219f24f3c4b70d1d279640b883693c70b844f0c70d0d21277e3a287c3901e1f0a4eec6150d8d276e311865a93b31c2c34749d7864e0ada4eac1e10576163c3c589d390661fca4e8c45500b126f622589bc939f15ec2bc84570c0e01624e1c47d138527363128076939719bc33549c98be617a24e3c5f3131e17a44e2c823100720cc40149c3851201da4e0c66d0de61b7a4dfc559002926f622686b6937708c418a49b98fd6209c40949b7818626ca4dac80d0ff126ce0f181e51317262c00049b18226134a4d7c38706251fbe39387ee935b030416a49ab83c20b4a4d4c3130cc61b824d3c51f0a3a01da4d2c7230f1a0ae24d1c4e900b1268615782b10029267e3a1871b80961c6c39b499d8e2a00024cdc00100961c5440f873493330b4c408899790661e5a4cac741103e1f2a4c9c2a9067a0c4a4c8c37b0d8d263e19886aa931b10d41ed498b80c61c64410874293131d0c03149878d5226163928828930702c4252498187de127a4bfc023011a049c08a806500b1) (ReplayFast.packedGroup 6 0x233428088e11182141c5a488351062209c41988250fba2c1c3f988b896931c2c46686f311c21c345a44c1d8dfe1a3a3f6c8170fd9306e0288c19009a12f425b85009833232460bc4e511891d6640b8758982b0dc4609cc0d160d30462ef8694981f18545934c0d9052302e3cd82d4981302ac16547a18f7a1e82603c0950229301617483c2980700440488b6c98031bb4311867117bd21f6044808310fa01a4214842b07c6100a5ffc67717fb27f43624bfb95921b225fcc2b30cd52fde33c8bf5902a205c41b8a4a94e319bc5384bf3972e2fc630a88d48e2f021c042871697df2e343624bed8b9a1a525f5c67917d3204c585c82716152f9e1b882d497cb184c3634be38b82169a563c777158e20a25f0c5d917b92f7e34c86de97bb0fbc044808308552f6e2a881cb0b8a15ea5ecc36b0d8d2f5e3388bd58c461b7a4dbc67d102220cc3cb82d5136e0b4a3a2c74500c51b9e4c386768dcb1b9432f86e697a716fc2bb4bd18c062da25c0c089010e16c45c047e38fca1f8a5e7c67b11b12f361f184a4938b27142f54bcb85960b3c0e582f8978328c43584bbf846e0c525dbc3fd07b52e9e008811316d91ca6394875b01a703040694b9f846e0c423f9c085010614c40b688b1096e0b9c5db47238be215e2367c3270d5914e65e088dd177e01a40338065009e1fcc29c86d10dae1bcc37d86cf0a46236446084cb0cf6204c3918825174e1ddc45e82a906322e7c3354ba791ba2e9c4604bc98e4620945834ba7960e22e23f9c8c5177e2f043f988d911ba2f245e188130e4620945d386a89793237404480870cba2f162f88b728fe723743368bc50c26188c46a87f3116a2f1e2f089e68fe707844f385b10ba6162c468872d8fe617cc39688230d512f1604480870bbe196a5e1c5b10cf12e9e2f98ba697832314034806509ca13bc2914bbf918a01a4032852709b614a25dec6ad03622eee4178a19056d2ee61548312976f02c407d4bb595621ab25d9c6a917632ac43624baf8a621ab45d6ca2f0fbd2e7604c8b9c975702ac1674ba985f20b325d3c5d511a12e96408872d0fe62c9a4edc8d50b92276a5d1c3f508512e8617980b105f12e7e0d08236973b0f742524b9b970a19aa5ccc1b10ac52e5e04480870dfe2e562e3865a972717c42b049df93be018a5c8c2d3171f20dc3cdc8170f352e3641b8b8b902e1fda5c4c087010a019c032839b07912e1e18e8300970b003c008855a9707177c044808317060f5c1e9842497070224041806910fa0144423840307e610924dfc87d108e155c4df4b818cb61974311860311aa16cc4684b7f82da29ce33d853114e620525bec31b0d592dee0b6853096f30fd42114b758c26195a5a9c1970cd52cce27284ce8e4b1c9445884b911891c965a9872516ea2cca5bbc2e50d2105960b2853496eb23745b9c9870cf51fae39188250d511c963f586ed0e4a1fac34c8b750d751fae46480cd0e4a1fac5b9806900ca014402688470d361aec24d80b70022023421b852709b12dce4648b5d8d36137c35d47eb96ba1fac4644a0f90221cb44188aa88fd71c143f586ff11b11fae5b98a0f0fd52dce33a8b53019a027c044808300d2019402885630ace16c42d983dd11aa1094262852707fa126c21b84ce96a71c9406685f10be623745a986ff0e0a2d7435e849b09892db621b84d896bb1a6c4644b538e4a17c42f988dd16d20224043806900ce2d4c5ae865896d31a6437686b88e4b0c6c59888d916d217c42f988dd16da0b1c161834906a62d8c45e88c10cfa204440a872d0e4a20c43db8b7311c22dc45bac49b11892dce044808706d61b1c1d1861302da196438288cc96e31a6437686b696db2cc446c831b0132027c5b64b699662236418d8099013e2da45b6c8b916d7284415e4b69858e0b0c5b18b6593ea158a5b1c087010616c42dc822111691eee41d83a30e571cac3dd468d886e135a345c6310cb51a1e30a8588813f069404f87230eae1e645b188d90d0e23043458b65116a06c445c868d05520b3404c84c316d222c2346c68d098622c2346c8c1117a1a3404c8b6981822db2346c08501060d9416a80bd01e22d7c458468b8d0e23045b188d9013e1c8c3cc8b6911720b9c458868b16be22f2345cb6311b2027c39187990d0e23045b488b905ce22c4346868b0eae069415480c116da02645b582ce96df1a843704b6d81a605b425e88cc96d71574043834915cd26164c28b4e96d31a340d28087010606c445a82ef043622c4595c1d716691a1e5b188d90d0e0bac17088b5036222e2343cb6311b206945b288b5036222e454b86870b622caa343c1a516c623645b288b5036222e454b868716571c345954b678a0e1b12595c087010a019c0328691079619b41cd4687834a2d8c46c8b65116a06c445c855d010e0214028804f0d0e0f341a986110b9a2d8c46c8687116a027c39187f50112021c59588d496cb021c04185e1044126164c287ec96c7283c04f4b618b6619da38bc36306f60f241a188bc8b1b18542c541fb8b7219da0d4c2d303f20e8204fc8c5013e12e4458409f966223642c688b50b7219f440d87290eb620443968797036206a443c884301820b5c0008b6103f61c5406b8717023e027a5b0c2d703f603525afc0c106ca0b525aec5c90c612d6e2f886bc96b307842c74b5781ae2d563cb88330ea9)) (q (ReplayFast.packedGroup 6 0x31ea649c8c510ba17c45498125062a088c33d85eb1026201641388048d870f0c32b8c81039201640bc86c3082e15da640c221082e15fa3a0c2a507061d0430985b119020d04462885d067e114c02c4b6f8ce22dba640cc7f10ba22441c185b10c261d041e282e91902254c6328c83118a322663089a6990719a43318c8899030f242d888c50d4226a46308c6c98bb2c4462e4c7596a2186c031874310421cdc35485fb0ffb17e402547418e22252438389510e1a253c37d89530706185430e861b0b7707dc461888f0cf6204c40a8827102e209441b87d100c61d0440f87fd0d5217cc2dd4c7387da15fa5e0cbc10cf531c60ac831294cb1ae453286ba985330a40314c6b84aa08da634c1630a6d2d4619c86ac8ff309d413982d28fa30e043cbc50d0d911e3604d833905711cf602587db0e79114e32a84530cb51c560a983ca8d8731ec1e1821f055e31b40fa827f06290e0e1ce81f71186216c447878d05d60ba416e894f11d62454361838312a6030433e8811103620cc3f287970eb60b541bf838102e22ff43c682eb129e0ba447586c303ee0e741c18953018219f440888330f2e0b5c0eb85e3054a251c3518813104e209446286130c2a31844a68715195619a44d341718a0e143c03187470e82202c40f87650e5e00fc06a80d7013605c238ac8c510ba2d422c3c17d07910e0e17d88c310b6223c36086a10b0e030433e88191022206c40688330fca1fe43cb87d10eb60b5c16a82710e2a19c44a687af0b120fdc6348141070531a606b803f0e621c6638c8000934f32041e4471581822244461885b111e231437086e30a0612bc4a389a70c5e25343d783f7000226cc38a8141103e035c397803e8b0f184c5b786e50ce2140c4a680c10cfa204441987970fa20b5c2c384ae967b15dc1f6850094c718544a946c38f1a0bac4a78679102220cc3e8879705d223ac36180c105ae0b5453181d70cc21bec4a986730ba232a2361c78d05d6253c33c881110661f443cb82e911d6178c06082d705aa1b0c531c6fb12a61c4464146c383ae030430986fb12a61b0c25783f50b0e32523dfc80f0f7d1e36152878d18f2245459e88eb0182177463a88c510ba0f141e5831b06820cfc0b1805907da326c531894f18d21a5c33086630cbe12f42bd8c6d030606fc18c8071046d298e33e8a6319251e3663a8b3d11d60304635894f0cfa204c413878d102220cc3cb881b0fca1d6c15283c507960c6c19e816318e22452635cb3d195a197c3318c751122231442e866f0bca1a5c25e82a5078a0f2c19e8341067e31b40c1831900e2329c6398218967b0a9459e4c678082319c6354b3d98ea2a9c4a78041078a0c6c19e8b3d12292a9e2f28aa6995b0a9465688eb018231d41e283cb06360cf40b189151436253c33e88131022206c41388330fca1e343cb875b18e30adc16b8c93034a31c2656c2a51959319e25f817f01f6319c1e34cad808231d41e2831b067a2454656894f167b19dc40988270f1a0adc0d28b3c995b17945514ca98c261b0c6544cab929e19dc40888330fa2252464185070c2632a625783f50b51329e0c981d4994b01040784ca386223286128823698eb0a9463a4ba389062e8a64fc19b03320c4264ec041098603e264dc221043e06940eb82b714520b5a64ac5ad129931d62f18c9506360cf448a870d129e19dc4098811104e20cc3c68797056e31d40d281d704420b5c0208c99818223aa64bc1d7043132561e181630e1a253c33b8815102e1f8437d89530e2225242838530992700ec02088eb1923030406b4c8f97761aaa646c8170f1e0ada645cab10d5532264d083fd0b49321e00782b1012208dc1874c678116319a642c2510621320e4a789490a0e2ffa3d7c1e30b150e0e03187af07052d4618d834306820cfc4a8805909262d443554c8198da0c4a63fc6a3128d2656242899500c531f62818bfe98f70c4c63683c298eb0c6c1df8c7498f3072c54b4c77892e197263ac2b7034a0862639c19903e931c60eb821698df125c0be8c5a98db053c092818298d701040bf84bf01f131a62ed869098cf0cf41a080b898cb18544a64c638c26162a630c71118bf125c32d4c5d918a21741e583c30e0e0c6c1a0833f12a21aac02c85f10926195a62dca930cb93166083831298af0fb42bb4c55906e1b12549c6071525314e1bd830098a3139435d8c4f89a6133c1308129137a0162626c551072f0ffc2d54395872e01c41ca412190521f8435681210a61312e1c089e58a221b223fbc9e50fed312627c84f700b1311e27984f500b1311633686f30d1d310e2d9867913f327e42c74c41859a0b2409980b6987f1a7c3518934987b257c350892898770d941694b778bc22dda61cc1bf0af129d601b8a74986f18ac1c786e0986b0a6c315865a9867008c01384a49863174c2bf4c2f84b20d72503c1b1140e2e62616c8a500ed30ae008801317f130a640f8740940f281c15b4c2787a210da612c4b712b5308e011813315012a6e4338a9b123530860118027094d307e60c87dd11a2307646e8c1b91b2305e2f98b7297bf205c40a867a94871bac3368bde8fbb232460b8a43096e1f745218be18bbe21f25bcc5f10d512d26044808316f1290e29c8089010a013402885010e16290a3f9c4b717c11f762e68c1b0cde01340288c1d11ba1a3c38586f30e1a) (ReplayFast.packedGroup 6 0xada439c4b7155d218612881ce909b16d450348478e122bd2420c6a3174d20f634d8ae8802b217400a482190b2208240fc873103d203e431880e901b21bc406480b90ee202a400c85110011f9642587e48fb721ac3ed47d990ce1f623e3c84d0f8d1f1642a87c48f7b21843de48278d3a291203bc84700ed1ec642287b0806700840194029907e00a23d4c0170f51010e0128ada807f0084021402b80f600aa01ec07b007d00ae015803c807f00ac01f4077908201da006c00d00ed002e00580768013002403b401591220052410c88d0029207e4548014901f226400a480d914a0052405c8ad0029200644280148fcb21fc00a47db914200523ecc89d00291f1e44080148f8b222400a47bd912a00523d8c87b002901b6036801480d701ac00a40398072005201bc037002900ce0198014805300a400a47a9907a0052037c06f002900d601a801480971ec402540638fb6018a3d2c7db0f8d1cee405873a8e3f202c38f4001901600023c3c80b0f0d1c76407871c8f03203c4004751901e1d42399c80f0e651df641087c48ef720843be474f90421d3a3b7c81f0ef51da640f876e8e7f209c39f4767904e1e923a4c7bd0f511d1e3f287d8849b2034126418f901a063a126c7810499063e3b4818e8e7f1d9c0c740638e92018a39dc74700c5012e39f804a8e731ce4025471f8e76012a000c71f00011c7638e8000936700bc4d94bfd8cf62592532c08514c92e6e04a8b9a95d31c1c5744b8986a62e2254dc60315352f8625b8be095cf021c57349a98d4226a25ccc69d0d752a9e1778aa69703170c6264a398bb628e2582c2ef193929161548a4495f716d45cc4aef8dda2e021fcc55915f50a4e03f8292852301fc148416f80fa05ba04ec01b013906d600e81b4837300740dc41b7803a06da0f3c02f03cd0f7e01883f8803f007c1ef403d803200f2242c081090900fe00c803e95b709446534ad385c22a5a51dc2dd18f127360138aee880700e420140b5804602d205bc023016d02e601180b8854f021c1534181810a0602021c0330085061e0428186830702140c149c38072270a064c0350191031e01a80c683e700dc0f941f1806e07c2065c035019502ee01180ba830b02140c241f5806e07d21f9c02707e5075601281d483a300940e841d3804a074a0e7c025039d269e0428c6c934311246134833987e30f240bc02716091ff60b683a28eb704dc280874180ae0d820b8c75b0cbe05c4462885d0ffa0ec43a0895115d2251a3fec2a50eb6197c462885d0e82254438388328e830a940b8838912a622444628385070e01dc1b18741129a27342e588170caa196c2f8848f0ffa252240bc1710712254c40b894f06c61c4452789488e8305c41c48953102e0d8c3a048178eb6197c0b8838912a622444628385070e01dc1b1885d05d60a9438685e1100e1a5c2f8883312a21ff425e89488ffb2acc53e475b82e222444628385070e01dc3ad87fd054a27342e58ada8ffb05c41c4895306c6205c17587fc90670d0c53283cc902f05c41c4895306c6205c3fec94f0ffa20964f886c6902f1d6c50d481588fe11c432d48078caa11cc32e47fd82e225341c48a628eb705c43ad85cb118a22441c389cd07560ed41c2807715ae05c42e588c511220e1c4e6885d0cca19a42ac8557002a05c444888c5070a0e1c03b848d0cae31ac18b8113128d1d6e0b8838912a60d8c4a6870d0e83253c1ddc9f113b90e0e406880682e320941c1878f0776254c0b8833d122a1d0440a882507061e3c1dd89530e821ff40b883bb12a60cf448a885d104a1d043ad43bb8706188c1dd4171854a231444883bb070620941e488170f1e1d040b88832902f18bc40b4833904a2b4a3adcc670eb5205e350862d0ce201dc0a986e2841b0834212417182e2254a40ac2e90eb505c617482dd11d605c448a475b91d605c64a7839d03ee230c42d888f018219ec40a881b17fa205c3f28511106e1d6c0b8883186fe1b1a2ddc04101f50e0e1dd8741070616c4462885d129a20942dd831b06860d0419f895100b220c44a785b3054a124c62d894a906316c444888c505d61b0c152849307961974302844d08b2252c5a78823106620c44a384cf0a0611fc0a986c500ee18ac4a945bb904a25341dd83830b622244462885d1342253c2d982a512960f246378c7f078a0ba44d38669078a0ba41e48c6d134e0c54157828318d616ea4d0c2eb15a520963a0870d0e221bec3fe89528b7715dc2bc85bb07da072402c43bb98fe0eea361c65f14710eee15286c3067e231442e834100b20eec1c185b108a51ff64a48737129d1b0e15286c28f1f19bc51d46c387761d041c185b11122231442e83c505d60ba44a786c319063222361c3c90b6225342d986551926252a1ddc2a5077516ee2bb857907ca06fc4d08c5900290eee38683830b6216ec1dd83c10d851d0e40b878e8d8731744a745bb8df6254c386894f0d861c1c3888951129216043a083830cf6205440b88370d8e1b141bf850b0b751cde33d8815102e20dc5b346c38df6254c386894f0e82230c42d888f0e0e1c444a889490d860b7448a867b102620544138817104a20dc5a886c70d8a1f441bf850b00c61d0c41087370d521ab419b87fc8d8731fc1c1894d0b66252c1e187410b622244462885d1926195c2498c810d860724334805902f2))) (q (q (ReplayFast.packedGroup 6 0x46e529811b1246245448c88fb1a7a34e441b883510721e6c3f18a2f0d5a1aa43bb83290656141c65c8d3f86f626b265cc913116e213c4728cbd0cde0dec48e81e105b6030c298852f02de110c65c4d3d94a6247c4f88d3994a634e44914d3b8886267a69ccabf123134de2db81e1133219e269ac3230ff934ce45c8009001a002c4004d318be6246a697ca19105e1b3a0a2c14501fd294e529890f02360c9c694897b0d9e20a43a182b9111225c404c89531a5b12dc68d4d2b8292050406b4d278b6a1592529c11b1a4e0dec0a3c8cb112e0c9c367882910461d0c3d189fb05720c0436386c914aa047430e814714a534a658886ce9423284415c4d2782362ab61bd8aac9a4b002c3e34d2380162032690c4850a69347e151865c8037186c61440198036006406ac0c101a934761f7857e9a370fbc2524d198f26298406a4d17834e266a68ac1410a6134263648a9b106933ee3ae87348bcf0bfc2f386c6955b1b3c556882299d7204c54dca2f0d9d08962858d0882370bec112811b124623ec42888b912421a6c48a84e519f2313c35d86b7123e140c67d891319d616e454d4cfb8d36139435b86bb19f6313a689c7e30a61344634d86bb0d72183c4d14cff82da239208dc22505f6046c4b4896710c623344a484e519f2313c4b2850313e233fa147c94306d60a3c53e4a3f898628fa687c61512e5081e03d807f040d343613582730401342e52c87a68353204440e89970e5606a2684c4630a5d341e2618a709a0b29bc15c4cf388ea0f5421b4787863a059c1d147638182238a38bc0ff0ec61e1c148411b844a1c5c08d8cf312f934060a983c899fb0034004803699e7141c65a897898a30fbc25347518aa216fc2bc411b85f61a6c08d887711c2243c4a9897b09ca1aec35b8c4f06360984681897115c633cc1ae411b8ea233f434d84e50d761adc1308c2105f6046c67f850318a2134c267805100d225fc4d084a699ff33f434d84e50d760c6c35b82fb0d920dac67f8d011a06180c2728c2111a220f2681c1b10b721e563ca82b69a03139461088d9107933fe34d84e50d761adc1308c2111820d746798c4e8ad306c42b4411b8d36139435d831b184220dc08d874317be250415b88d915c606c44b64cfd921627c467e4cfb86ae282c4de845709ae33ec2534cfd89ca308445a8c4f0a061b241b5883d11fd1c5e112871712fa141c4868c2712a220dc3cd811b12860dec66882d512ea19bc65e80c111ed046e41d872b106a1d9c41b874306d60c7408d471785f61c5c4708cf912a51c5e38b87519202141c3a84c4f8d361aec62786b68ea32174462869b19fa252c571893706d60c743a886c899fb21744628a51107a24da38bc2fb0e2e33e2679c1290266135c2538c5d88ee268238bc69b09ca1aec35b826106360bec0268c5d06ba134c38b80fd14fa33cc1804cf98d36139435d86b704c230846288cf9026601644de84d719f702346364cf989ca33de25b84a299eb170c5754cf38e9220ea678c19103e133be30e86c699db28a443d428f90761cac41b879b0e860a3a675c36b17f533a61be86c899cf234c44f899e973b06c45338a690aca2e7415d4ce38af2338c49d4aff8b6e185433c8aff10213396241852e99c706945924ce182c60f2266fc57b0aee097c0e74cdd8c06194a112c225128d336e65a891e99b319ec241881b0fc614ba66bc37b05a5332e09b84fa8ec3180c2bc4225844a1d846654cd594fa1ff4669c72b10753346613837b03c22e423b0c95f122e1d844aa4ccf8ba615e2464c2ed0d2d1d8665988c912720dac18e8a7d0ea320dc41a883b0e861d9c395811b85720c043fe83a3023604f407f809d0ea21d82464cc27106e1e6c5c588c912b219bc65e8a07184b0dec16a48c99206176446481e10b252326464867507ea30941f78697084e0bb401f4ccb92be32cc6654ccd8c0615da665ccb512b533262a88576998f16fc18fc551150908961128956851f0dac18e81a9056d093633d897a844b32cc4af885f1126240c48b81b1184e20dc3a1879b06f60b4c16a82b7057607640608325000302740008752835f06bc18f828f044a0932662c5b10ac532f625d8cbc93bf11a44ef83de9987020403e853499832324006800900161ef265fc67b12b532f61768692849b17dc1264cbb82de32e638f8764996f17343484a5186d6294443d4cb593e2309a43dc31d10f532ce4af850712a932c6238847b085132be1b28323074132b620984190cad32ae40687d9194f19ec518ca31169d327605983510595326e06084ae992b054c0c14c93952601641f8857c99130a0c14381a2990707bc2d74c818baa15da63fc5c90b4931ee0ae80c8887711dc21d4c7988f6100a626cc271899319e6338c6f8be625c2636c1590229319e2b0897098bb01a403285268e4b1c944684c5b8be6158262cc971128a0c8c5a74c4d9552249261ec5610fb1309e1bd86c896b3243c5ac89768a4b01c429345218a4a01cc2904ba780de01ac2934af587d6108a574c15d01952b6e2ab85a4948b0b2c16882ab03a1281e06088ec915b129409a849e91530ab433548a5816203d2442c00f055a2212450ca7f0d55227602a8114913300e401b85ae912b0784448c58f111b12b416b486183262182444c1b113ad22160558881859a0b2c12e81d090ff12dc5f6487b8362) (ReplayFast.packedGroup 6 0x1adc2bc8137157500ae01589a50d02197c4a988e110ee257c67c84e50d761adc1a5834d08ae0162015c02b12e226941f7895281a320a4355402b92fa26941ee866f12ee1a0c34288df115600ac17582ef128a23e419880c101a21ccc15c87910f161fbc4cb8aa505ae1cc42b085850f0a266c01d872f1af611740b4879312d22bee24b84288e6325f433789a507ba00ac175894505de23e406083310d0a25dc068873305721e2c4cb8d6d14d21ed40d981f711be21d42fe8731133719bc4d283dd005607dc01e87848f270f3c20147858cde26941ee802b05d6251417788f901820cc468c82b88e6706cc0d5833111be22ac43a80990136254c399882d0d5e17f44cd47338182237c43a87470be61abc41487ed0f36158416b82d50b0a0dbc4d9816912d235544af41698a0a326a068c0c112fa251419881f712ee0f7446f88ab10ea0adc3c8878b0f2629a43f7899714c21ed42b382d71ada17fc2fe81e30e6200f44cd809b02d20342398c3310e621ccc38d878502d20a441d3402b92ee237c455890f03c206c42da8d270fd21fc44e989970ef22d642c582d704060fdc3fc80c3018200aa4d2c2b50cde25dc34186810cbe198c33089a512fa362c17782ed121e25140f08d8306620adc3c8878b0e4e26d44cb82d306c60d9449a8afb12e221342da85f10402162c14686130ca92bee2bd8cdf03862184188831902520d824d2c66f12ee1a0c34086850cbe19844d2890f03c2364449a8d890be2180c4b8884d15f60c743f48945132e0bb416b80c111f136264878d8312ee078435c8577063625c415b85b50f221c9c4da8d889b231a0432f88e110ee364435c86b7069631244a94d91934a243c337897711c221dc2f88d9106360d344268a3d12e136464d286610d0a1a0c33786810cbe198c6c886ba934b1a04342865f0cc60bac17789a5128936462f882b512ee238443b890f03c2360c6c889710b6a2bec3f487f113a61de46c4cb591b12080a6c8c57b147a21846c3c12b062d360e0d281b11b21269615a88e110ee23e40608d83134a24d46c9879905aa0d8c6c389529b27360c15a88e110ee29a415c831b0d721aec4a984a51892351412a8316934b0d9418e82d5134a1e626c8c57b12e1362e34288f91b06030415a866f12ee25f46c5878b132e254c16b82d5094a22b40f083631a8a243c1758d8d1b1f25141b289349b1b197c33183130632094c1b04d8b8d06198415d82b9034a0cc42bd894512e20bac0d8890e9b130fd401d84269b0f129424f8d451892361618982530631360e04c84a512a509b6136818d045936065dc8317050231aa6bfc1cb0af135f60d88d78981b0dc4606898e9af70b546b6836f185135e63f685629aef054c0c04d75919a002c004880e9ae70cdc2ff86aa9ae30b7c54b4d6f88ce05344c44d6d85aa09c416b4a418946129409b8a409ad701042134d698016003401a4d6787ba127a6b2c5c90ca5358e1f88bd29ac3125c2a74d5f892a153a6aec4970ca5356e15183c89ab30a8c32c4d5782fe0f1a3d3c7050d751c8e0d287228bcf1e9c41b85e68e931d244174a1d943a1eca6aac4db0945354e27a86ba947b183451e4d51840e06c446745399aa2021404485390a9d354604280890a9900ae614872f0055336e02587ce955f05dc1e441a98962136c4c0411b823606a44918919155e336c283870d12260dac6a886c897db19bc5f64d518e1a244c41a8a2f0eed0cae19586ac8f7f1efc39c4d4f975a1aa266dc1a9124624642838cda9a9b0ca43554aaf8352046c49086ff03522abc4904d4b8c2a2472557c1a91246046c48f891913e22aba62cc36b0ff92abe53e836b0e0e244a0d4c11b028e06a44878d2912f62abc4b8888914321c344178c58955f34bc4a98327057202646948d2d12f50c7e5d685368353051c08d897d0dfe051c4a98147121e25ec4be811b0e0e251418e8d0312e2180c18f881314d22c941b281a8863f19e42d885b7063e25da2b4c16b0a610de627284a2851f0de44c44147823615a414786ff12ce1c3449d836b028d2ab62618aae851f2ab41474a7f94fe0ae2684c37b1a11238e3678bad0a5d0a3e14789010a0e0a3c08d8569121a1c0c47f836b0d92240c41d872b1a82238c25d831d06d620d43b3830101fa1a6c27284d709a6317424f428f8ad2046c37f870d051d33ae1768ce38cde130c5f64cd186d61b2243fc66f10fd2ff662e84d694a331b426b473b8e76133a2b4c56914a22ab44b24a518ad229446758bfc96b718544844a5193e22afa2b4c11b0ad220dc3a18a5914a2259c48289650cf216c42dc85b712c2258c2a886030e0e338a528c5070ad22d6c485897919a2242c41b874302361c1c4a0831d14a20adc4b681a50ec316fc2a8876099a333444b94d4186d632e618e87fc96b727c42b44b378cf625e22b4ccb9157e259c4828b370ad232cc47782fb0a0635044b345698a0632cc06689650d3613942698d45094e0f7433d881314ce15a41f789608ad3340c2dc856906362d6a59bcb370235352630a89748ecb056404b473b82b2135a0b7c16f0e761d926a3c9a109ad3516093808d0169294e529867a9a8312e46a04d438ece1ed26a0c69b09ca127c25184d3099e34f6093808d022a34e61e8844900e610da65ccabf12912cde364836b0e0e24ea529c81b0fc6330a192c325166d)) (q (ReplayFast.packedGroup 6 0xc0354035800600d2037c00300dd00de00180368073000c01c489980062262532c00314c931260018c489527000c5494c478006311a620c00318812c0e0018b0295e7000c5794a8180062a0251ac00314692b8e0018ae2908f000c4234a0b8006282a41ec0031079268e00189a2939f000c4e74059800601626d7c13702560c526d0c4b901691e360b6878c9b3f2f7c3db4d97825204526c8c4ef0e0a1ada6c5c667059534be09683c89a1b04c40c14305860a06340f34c698a0e14ba619c4970b9210925d4c1df1a1a162a5acc1ab05752d1625e8a70960312f43d149a58bc21a5a42ecd2f13ad216637686e090a3120c63447bf803e026c3df42678a1e2a320c4c48f0ca5050e381869080ef05040a186c8804b11e421b40238dd218e437140218d56005e51787b4800b09c4002400783120ada002c2670741000e0038005000630cc4068d91002e214403b88590042009433d8811103a265c3958b5907420a3401185e3168a08840eb82e31b15008e42e8c331602005c4288077134a008c01284b917512d16010802516892d6600b8851134a008c0128b589b23005c42889a5004600945ac8007000a000c619880d00ee216400b885106ca1f146c889a5004600941a482ce9b171f9469dc0c105b1345e37f8a7099eb1c2c5384b5986360b3a425c79b106e2aaa196c67b102227ec5554241865a0adc12083a0865f0cbc0b5878c802f005c4258007000a000c00a84b916012cfe2338588965f2f243da486385120e62422c33106e220dc41d87430f361cac15b82d303f220fe19883a0835b06b468b478d8cf6295c1d146b18d3a1af22f3c365165d11863c18290804f173c34a401790ba005c4318007000a000c01380230f7a136c25884a086db030460940178006001400385e7000e00140018c33101a01dc42c867b103a1cac40d87e3102629a4517816d06621e3415b87fd167e0db41b7816d108a20fc00b8b7f0d6214dc2308d3a9603000c0028007004e008c2528014936f1784178486f90522c1a03bc0050006001c03b886f16b2005243bc6610d1d21ae17684c30f471c343d148678e1e09be25e869680ef09bc4d28023004a01dc428833d059d01de137807710ee001c0028003136e1f1c5808867004e00946c58cf510d5362e6c58d958cf220644da8c0e9b17009c01285b10b6e36f2580c007000a000c580881f0d3a0d0c6ce8003000a001c40f85f11b131c1c35c414b87020b540a586c8984317f43544b018b722faa05fc381017e0b524dbc021000e00140018025054a178c6c5821b05d2075c3f288559b7e19ea3d6c4850a6d0cee19d871f0f5909be1378007000a000c2f3cd95103d09be42a807704de26dc42885e71b6621ba2f3c077136e214443b867b10262964517837b134a008c01282cf0636179c35549b7800e001400189b71a5220324dbc9b7096621724dbc70f10ee0dec3d18007000a000c17582ed0fca177c003800500061f1c38782b5004e1a3c33080c119be0b54433879914d222223d1c5df0d2d09be03b887710aa0dec422883f000e00140018863136e200419386cf160220a441187430f3627ec3d187d114aa0c0417f826f13121d7c15c82d5023a05124dbc9a50046001c0028003004a36cc1678b15101901de4db8c2107160e346cf807698431bec0018005000e365c40f8c21136e36bc40689a5004e008c6c486e11b6e19f44098a2f1b82200436787c51b421ab400a831b094e132c1894d89800e00140018c211b2e36bc40686a110aa000c00280071b12207a6d7c66d0dee1b8434f8da09b3f001c00280031b3d26de61086fb0dca0014001800707160e3403b845d06c6211441f80171b5e19b4338880d0fb636dc4db4daf8df6001400180071b5d370e3368a1a9b5f36bc36f4d158a1234526e0c9a50046001c0028003004a19c416687db05ba0b7c3e387e50cf607846dfc0c11022265c16b4dbd95d621aa6dbc007000a000c33086711b6e1f6a6ddc51f099d36e625c80f29b6f009c01285b10b6615ec4334db3934a008c0128db29b13269401180250cf634a44098851145e2df41674c21800e00140018daf18420e346c48613027636dc37d86e29b6f21140138023000e001400b8003004a19843368671101a1f6c00a87bd094e139440f867b1026206451789b50d5217c42be88670b6616242c583f7136536d61a982ce9b670b841664db1867a0c426d7c69f0f791e1e1b4878686fb0df43cb4dad83da0a641454dab8a2a1b8a6d4c3271781369e0d9832d056d36964c48da386fe1fe43634da18006001400387bc9b2720444fd8ab8934b269442e8007000a000c6d08d93103d36860038005000630cc4068669004e009433d8813145e1aa42f8857d0be6219a6cacd950029367e28e87bc9b1700840128d8a9b3b16e40d88b649b37057c0ac83149b330d8c16a4d9790ba36560138023000e001400184a71b2713943de4d919626207a6c5c2a5044130863158c209b13001c00280030a3e1ef26c1c5a51af716ac31381f09a33177c67c48a191420ae267cc4bd0d1d30ce5ac885c984318a403b4b59896e30ca55dc3890dee1b8a4e8c47709ad2696610885c9337054c0c247918366158a3c5c2e70f0b02c4165473380aa014c30847318bbe10aa342c3f713151a0e1ac835b00b11a0635c86b706b20d6c4e845858d72) (q (ReplayFast.packedGroup 6 0x14441288b50c26336c41b8a5903f62fcc46c405191ba17cc02888dd104a22d41b880670d8201941ce839900d237f466088b91c061b1c41a8a2f100a1aac2f5831b0646088c45e86a31bd9380e36085390112021c30986150cae196446a85c70e2501462ae804f00a218426fec1b117770cc45dd898e904b15740448087009e014441286131bfa23642f0865b0cae1bfc3084e01810e020c1108191043d37fe110821f032207526fec539065a2332412cdfd104a23626fec3710d8e17841b888370f36021c04182d3135a075c45882ef043d336e29c8aab11992d262e781f5042d14e629c8cdb118a12c45a44539918a12c429c4335866a1ab2124c24911b137760428083009a03ec07c808b01712e5604480870c462e5266dc70b11b1307e0898c1b8d46134a5f8c1c5059d2fa61b986210d8d2dd619186aa968702dc1674a9186e226b2412c371104927a63838a9087af0f5c201453d8a7a23124dfc9b513d114f65ba8bf107ba26fc46c8be911a214f446e8c19049223845778b710be22d0a5bacbe917e20f744df88d911a214f446e84190962233404f89f70cf6204c4088a6713f6159c2f88b7515de23825bac089010e141c5ba86c497e314f446e8be918321c925f4c5510aa601a420185d50112020c21283ef118914f629e8bf117d223125f8c551183d2fa603488d517d223442a984030112020c1f785d508492fa64df8b4791b22c6e5f48b6093eb044c18b453d8a7a26fc46c86a7118a260446889f50b66235460d8cda93eb26fc46c89f50a7a231424f898111a20f7462d456d8be6158a29ec53d0cca019c032806900a215b42a98437099e330236aca2f16a115b6353856d11a226fc46c809f0b3b17cc5b2456d91a226fc46c8089010e020c02780510b6216cc2dc88d5116a15645a38c1b15ce195c2ce859b043e086c21281d51bf20b7425887128a7b26fc46c86a700ca01a436a8ddd0ada23445f88c1b013e17cc5b28b1b0a7a149a5f8c9bf11b21b54470856d11a2140c46a8bf516c115b64df88d911c2140c044808700ce01a42a88bf10c621b1441b8a590cee16c42b6865697e315445f84ddd937e236436a824911c1336e4df88d90112021c04185b10b66195c214859b11a91b56353804f00a21b5460d86110adb022404185530baa15b463c84249837013c02885510c212d1e2a88b46972f0cc415c46d58daa17545cb88d08e4b127c39284a6972f26fc60d4b8399b612125a1c9f50ac11b5604480870cae1b5432e49bf8112020c03489bf11a215442a985d9080610942b68089010e019c03486570cba1bcc31849bf937e12dc5a1855d17052d0e2ae89bf0112020c02885c7168612dc2cd8ddc96870224043804f00a22e5c5a14ddd9bf2109215ec31b057902ee26184b7017526fe3ee88c5093e3774044808700ce01a437989bf11a215442b5856d1bfd26fe6ee870b119a1bcc47086ff11ba1c343ee88c5094638044df85f31bf93806028855d0bbe377437986ff0112021c033804f00d218446ffc6310cad37f646e88c100ce019403480a5015622c4699816d0662263c1b88dfb802e0e8a6fcc3d307e537de08984d69be707d410d4ddd8cc2297a6b3c3cb07120d7a68acc9f03e12f76049866a9693092447086f90a7116b61988bc084e719842d64249849209cc2e488d484e709cc60f8b4911a202240418051085210ac1fa83cf07e619ec409881114d227ec55284af017a1b245ee8c9b11612f76042808300ce019403480f301f202640588d33057606c41b888b505d223025a4c089010a140c2838549119925fe07c80fb0116032a139c24911aa170c5ee88c48493092413988c484932344124897f1832233468a88dc84e716042ea887c849323444bf88cd0a0e23444bf88cd16c2204440c89b5102629a4533806900ca16cc2c08067049222c446284a3013202c46998b5904e62d241ee887d0aca06c42f188b484e72a944fd887900f2210c257858f1bba09cc30f8a7d0e3a05243a2497f9be614e2124c8d10d82019403488cd0a4e23142518d67019a2d8440d87e3102227ec4098a6714b216cc43c807900ce019442180690ac215942f88249198225fc46e8b67024217f4133862100961c6c3e789891a4301dc690497f8d36013c02886bd09a625fc1a48d449a2b141c43c807910862d8440988111036296451789fb0fc604843548b6704ce29f42ff85fd0c4234544cf4df58162128a6f9cb610e0a2fa446e4df188521e4c2154def854a19526f6c2a9062137ae60789349a87350c17f4de3859a0b240998de29bd30aa41648de7868a0d1c02c4de58556155416682c90af215ec09984571bc7098402c4de18b9e28226efc65f0cc60c4c18c813704a601626eec9d30b11376e17282e7007d376601f84249baf15542be4dd588b204dc02c4dd39b9e1a7427a8c47150237461a586b89b9f1a7435d86b7069a2a026e6c7ed0ac9372e24b84b10a8d37262e581ed0b4d371e0f88dc587fa16aa6e0c38d0dc536fe37886990c5e0e2c3704dbd854a19726dbc4970e22153a4e8c9d109a51f96458800b001a00243f24db3826602d2340c2d305aa078406088f28007000c340468380061a0a6b4c0031ad128f60018a3c8b0b000c2c24a4180062902627c003189d34460018d1099fb000c67e4c938006324a036c00300d92e9e0018ba680d7) (ReplayFast.packedGroup 6 0x2ac466847f78c2a1fda5a3c04d0bbe125c25e87a30a8e0bb4175803f0e6210a41e789cc9657177c25e8420963b24b40d888fc95df1364267812b02292b9e029850095af024408a4ab7922623944888a9986ca34d2544c04d001235a253ac44b086d27a640b84d9099e04ac22a850093b704cc1b048e1809a002c0068009103d237620188d9884e10a422783f291ab010411048d18082087a466c2870fe701343f947918b6a22520a3c2b5028d17de2fb87908b530134093805884e709cc2d4468580621a120a3c6c1028d05be03e816e90d321a467348c58c0a358a460c6271b9122f60188d6e9173156464148b58d4230da015c66d005522c6026800b001200343ed487d809a002c004800d104121e656b8843809a0024006800b11311fe60268a748fe7002c67e47dd86862e6229ec5b7181d013602688c480cf1854365404d809a23441f7853d00ce32023afc331056d1c961b889aa8d670abc3354539801e02d2033c04d11a217c4301806711b90df619388a080cf019c462408981620b8c1664087864e1aaa042c6710d4219aa033c06716e62362041c81113f6293203cc5c30b4d01a60cd81f080cf01343f988d080a31c34464404d80a2238404486f3009901961778a88809f1fbc4158b08809b02243af808900a22384026866d0a7a1a64335404d809a014447080890cda01e4458804f0de62ada027c0791162130c044404d80a22384044866d00f222c404286eb009a230465e82ed09863772026c667010a02243ee805111c21bac35d831b0d6e17c4034806700ca34cc2ae804f009a0e741ae82af03aa020c45a884d06fa2352042c08900a2238437988dd011201e4458805111c217cc04388c105da0212043c06900ce0194699855d009e0cc429c88bd055e075404188b50362323a041c08900f222c4043808300ce0bbc5a482208a730cc404480791162021c041806716ea20a43a1887b056e22d40d282ef0442085c2e7819b03e912860c981d0888b0d2435e408980a2238404486ed1839108e25c84a2860b12e4250408991b2014447080890b622bbc392408991b202245f588dc84d30cc46be80d0810b021c042804f009a359c1e640898112236204fc2e3097202c42dd408980a223844ed805111c21a6460c8089010619dc409881914ce26d435b85f10ac2158c1ee809f084610ac1fa85e3163a163a03cc6b300a2238434c8c190ff211143f788190fe21cac18288d50a7223345b088d90d760c6c43e88c102da0e8c03c834906ca22f203cc7f900a2238429c88cd060a235422287ef10322d8446c866d0d321fc4395887d118205b460c86bb06360e8c1b186e30a060e9c1348a1900ce01940348d33056e11143f48aa5060a235443c8079108606ac1b78685193521f602888e10ff21a6460c86b70d760c6c2f8830511aa019c032806906a634cc42688b505d6370a3fcc4450fde206418288d500a223845b086f311b1111618288d500a223843fc88dd088a21f437988d90b66167243ec8dd0be6331439247bf87460e9c1348290888b1fe446e809f088a17cc18288d50fba21f2222c7f911ba17cc46283050aba02240418069088a22e439285b10f7e158245cc7f911ba17cc18288d500a22384379887d91b221562d986e68ff32314182805111c21bb434c8c190d6e17c446a87f9013e12dc46c85b30ac51fe643e855d1832014447084450dda1a6435b85f10112020c03485b10ac6158404f87bf87ba100c21147738bbe3112359c05111c2237435986f30ebf177c392c55d15cd1ace1828b4711a917f62018424888b0f8c3924305888a23641828854888b0144470837d8de62e52182c53d00a223840eb82498ce2188c54c4051810e0214033806500d2014446086b31a662d8c4098811145e29a44cb8249117222c418282b70636030416a836307921c1c5c44305849222e44588be111b216e445a85b116c620444cb808701060694595821a84932d8c4098a6900d2019c03286b31a662f8446c8079108609244588305116a06c46ce89f7056e0aec12584450f7d0c162fe8b63060a20444fd83258c2a2642182c539119a2d8c40889fb0bfa27a412488b1102629a4034806700ca1acc699832506fa07dc4cb876710f201e41bd899105aa0b4c3fc89890e8a1d7c3b98145060927a629c88cd0a16309a2fec249116214e44668b6310222a944fd88bd0bfa142c3628469193517f6034806700ca1acc699824911622d8c4098a2f13d223746b98b511022265c4fd807910861aa42fe871b179d369631086c704e2162a5e7c87900f202fc6d249e9849222c45b18811132e01444608087010a0d0c34e8bcf13d2306402888c107621aea5e7c343010e02141e183631359092646284b904912d8e5f08bce91731acc5f088d900a223042ae804f0b6216e445a82e911722d8a359cbe111b2283451786b317132c2446e49e98e0e0f22359c05111820d4c6fe80511182306436086b313d109265f082488d671a743598b889bfb306402888c10e0e1afa6f6c01101692f864628be1118a12dc02888c10e1a29c26c9c5cd02852fb625d8bec99b71cc43c98428848b091412583a697e7110c29b4b3184860a4245cce0103a920962f98b4f0ac60c6c0d282c880a3209445a88b90fee235402888d91b2607ea3fbc3710b6a07843fb858a80a301445988d169173))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c755430d80ea1a8c15789d1061a16642aa85730bae16fc74c45998bbe1a8c5a989d1060e1af475984770b620f745d085131d6e140c1b186c9106e29642cc81a50cf22a2a75ec96d18b625e22ccc6a307ba16c475e85590b310eb61d883ad0cb13b0616f8784951725b44bc89650ada2a2c53e4eb396a61a8c4e883071742042c18685b1099e10c42e480590d7a0d8c1ee8eb71d7e0a8c13181a51d663aea75fc07500e60e6275ec6bd06c63adc75d867f1026204453389fb1d7a27744ba4ebd8d8e316c7574ebb92da25cc4bc89dd1d732a2c62d4eb792f625f433b8eb59372319a759c6791026204453389fb0aca3ac675786c69d5b3ab475789f71a1d3abe30a896a97431a8c4e8810b00e61474755843108da106420e85e317421be42a34ba180b20e240c284a3174225fc6a281c11bd12d4e2ef85d500260f742d883f3102e01542e485e316a53a8e75189229d5b1b1c41b87ed14b2159433b896c9d4b3a944be4eab8a3a133a5a9c6a309ae133c18385030a3a2d4a754c9f712e13a8e4bd890f12e206c44fb4b53855e0bec00783630d7a3aa43398b531d453aa67508ea50d9220dc753c7ed14b219dc62d896c9d4b25ec487897118de36744914ea380ea01cc16780b71ae20e6271bc2e51c6d3a864b788a711b625d4486814912413a7e4be850712cd3a7628389629d3715644e54e9983e6068a74bc97d17de25d22ccc2af0d4619ac26b8599061a068a74ac6a31d193a4e28389649d231b2454585609d1f141c4b04e8d8ce619aa745c6a309aa0c1c35e4a798ce229e2744c1e116693a1e4d982d29adf31c46b7415582aa02440654ad58cbe19942e38ad49ad31c446b44e858b6626fc2c543778baa2a12147c377051d354e0e582dd05a1211e3848d53108d3a0e0ef8e818c32162a728c00b1ca1357e3888d5e9cff113c22a854e9cfb0a942e5821e9cf70d6430586b89cf31e644464e7793a2351a508c4a701322842223c3e1084a111c1ed4e4380b238fc7214bb1837a2ec256cc49715b139d624b854a9ce712c472f4e718cd60aac15680389cdf19a41664e6d8aa216942d785c503e139ae0e382d09cd315442e285a69ccf20a45844e65850a07c2730c6991cc1398e2e482729cc31bb471d4e2d8aa238b272fc5510b86380272ec327010e1d263a4830090b31a6431588589cb70f8c24f4e59894a22b405a4e158ba2385272bc5d10431085e14c82169c2b18b470a4e5586620e8a729c27b0cb11e9e35b8e330f4d3946004800d1015393e31286271511393632d865304b60a9a5f0c6230df61b92397cbe1062100f6397803c9c9715642ab80349c9312d470384a29c8f0a6c32b4e458336065410d401b8c3a006a721c0ad05953906326864304c538fe1a8834f00b11da6198800507420adc12081f903ce1da40db4a6f94de0ada6bbc54f1aee151a71dcb031c6638ea71ec4b70ee538ee35c86b709ee1a0a71ccbc9106908e612982389b2719bc6c941bf837e15ea5f7c61517de163271bc1bd059138d635d86b71c6718243414e318c5e1b82717c341067e0162716c5c310f138ae1a6834b00b138a635d86b7069a28f2713c6ed1c4a2c0c1a58c489c4b1bb46e74e2385922e841674dd38e0a374a4e2cb4f0be62712710c1d91699314e41a876718a5387e05284229c3b386c48385b712d5386e2d985b9121137564b785b9121901360268dd49bb701346ed4ddf809a377a6f1c04d1bc537a60268de89bb301346ec4dd3809a374a6e7c04d1b9d37960268de4800701340014683809a1a0a51ec04d147916160268584948301345204c4f809a313a688c04d1a21324e0268c92801701340054009809a0022006c04d001931260268c48952701345494c47809a311a611c04d18452c0e0268b0295e701345794a81809a2a0251ac04d14692b8e0268ae2908f01344234a0b809a282a41ec04d1079268e02689a2939f01344e7403f809a00fa4e1c04d1385016602680589c3316cc0d9856304960ada70bc5c90c4a38561ff82729c2701343f98009001a002c01c82729c23188c33882490b4a0ffc3fc4e0f8b661582706c04d09ce138c02c4de78d321a6c4af4d3584be0b3a691c04d001a348a616c04d0a3a147c6164d25809a072c6bf857b08ae378a641c6611c0131c60268de69753098412f82d0802f005c5ba4a45815a0b7c5224ad3809a003469247ab82562b5a234cc831a690e7e0af8c7084870dc41bd894315a624ca0a4c1e10b6a06c42b287e90fe2274c4cb87791432162c2c782d305ae2ea410082b7057611a40a48243073e048c61487aa9c17198c33485ab15b60a1c0f84e098022003c1f9805703a9381e02684ed09e20162702c0c702c1380e026800b001200343e24e01809a0fbc4c085770af622b422c825f00b1009e33780269bfb0bac38689a48ecb19a40ae87649bbb004c11b4dc98cde173c2d34dc385620abc4004d7d8c5e1ba256bc15515ad35be085831691a3178c46847698ed21daa0dac1e103c606d26b4c17f0a99359e31486de9ac70a5c32c4cfd85460f32673c04d0caa194c1518495188e282c35f4cdb99b633160268215007d323e17785ba9907005c3bb4c81906a264261bc37b05b53076062806a98331aa45588aa897c3088c2f54bcf97b22ac45ba4bb183d608725ccc613172b2ec45844b8984ba0c425b1cb751693) (ReplayFast.packedGroup 6 0x25e469b890c8b3b24b43bb893c87370c1c6fc84db0da60e6c0af8ee4875b38fc16543ab8512394a1cdc5df1bf21054369830708aa16c427284db075612742e485e3072a167471f839b00e63ac43188667075a0b2a2cec11b125a24cc4988b1d0b390eae1838df9082a1b4c70684e507ba177c1408289072a16c475b83630b92178c6ac8ecf171a0eac5d08e408da70c1c6fc84e507ba16c436984150bbe147436e86d702be394c771c8e1185a3b36006800b00123b32369cdf90d3e3ac41838e0d082a1b4c77183931ddb1bec3148d589dc73ac44d080091dce1362758c07302ae268426c46d3860e37e420a869f09ce01d4038828904f6268426c81150da617245cd46d38da619626fcc30708aa205c4e68df900223b9c758869b09b23bb40af8ee30735274615189d09dc7137c0af8ee29ddb1a6c00980110dae1b6c35c8eeb8d062fe2774c7ef103219dc4a74eb187ba0c1c40b8415139a3ba44a885b10b92178c1b18eb118de17cc5c64eb18d5220a441187ed13f6319c2b08eb09dd30044773869f09b2057c36b86dd0a3a394c0064ee78256055c08a4edb98e20b3a76cc15709a52d4e5a984d29dab0fb402c4ead8d4626c45fd84ce9d23002423b8df78d4637da3b4c0070ed137ae32f8e7697570ab45d54c3d92ea303c4864849925e37ac47e43078baa0c1a2d7ce3f059d1356053809680330064424430d80ea0e4a183c30d06c616c426a8ead0b5e1a8c73b8113060e1af45fd84cf1daa0e141c4850307ba3a4461e4ed589aa16bc351830d1cee044c5fd83070d7a0c2c75683dd1daa3b641cc4ed58d46133c2d8838f1d561b6c00688e10fb217cc2b087ef103219ac2ad867f0b8e30b2748c5131ca200347484c3d87c62e9a5fdc9a107a201ba2d7c4d51d5a16bc34d8e77151610641bc45af89aa3ab41b18c3d1db60e6c76a8ee717f612cc38784a3151639dc32f8693082a16ba5fdc50317f53b9e7568ee587363b8e03a8526963b2c744884ee189a22a2c2514e9191c21f642f98e909d8f140c7634edb987a0e5276cc3e300d93ab60398eac9dab135403a807113422d4c2684ebd903220ac33b8b7512813a2e17182ca987b135434f8e7702ae2d4e5458b5289ab135440b8c3d1d163b5436b8ebd1d8a1c1c1cc4ed58d461ada61ec30d09aa3af42ef8c3d06c60f742d88ed50a06227276ac6a3102e133a766c7d90cee3b264dc8c5a987b1a8c40b8ec507ba16c4755800d001223843ec85f3187a1fbc40c86770bbe348a75ec4d50d46205c1868363071e0a0413d84d7099e044c183810b00da0f741f0805904c606942ef85c90bc63b3244ecec918ce1b2441b8a590cf23af226ac4d51daa205c762839b102e3aac44e84d69dab135476a869f02ae0e6a44ec00d001222741f94ed58d3e135440b84d102be0e6a4e8c7070cb1135640b84d513a2133a2d7c3b10b5d2a2e0468a8a93a301c413d828900ea105432c86d713a23b4429349d18dae0e522d7c3af0a9d13562ef866508120a14144865f0b5e09ec20a836309aa3b54768869f0b62178c4e84ed58b620f7434f869b0bc63b52633cc6712f93b567678ea50cf2204c4088a6714d227ec3638eaf18b63ae64998921128621ec48644d58d3e0e543328409050a0a2432f85af0d36199c2f185b107ba0d8c76784d5051210541d68eb705922e345d0c1a513ed135613d82891c7e0eac2278658861b0c34756800b174213542aa85731da913565d0830d09aa3ab4005838f0d4639dc18386bd1342133c281810b055e0bec1c2827b05020d8c1ee8ed91d363b6c2d885e11d713b7649e833112353ae67508edd0d923ae45c64edf8fda316a76ec9711246243c4bb894518de0cc44264edb87d601640e082629db32e843518e77060e1af418689a1099e140c756800b071e3b1e1b18bfb87ba16c42e48ecf1d8e2fec4be4ec78cf23b244088a4718cd2e8618684d51d5a002c1f78ba09d5b057c0ab8ed69743177c26a8071050a0a0420c8ec7001e0c344d08edb1db22e841ee85b1034a140c1b18ead06c625c476485649d8f003c7638ec38cca3b0a76dc4d11516128a76cc28900e213540078419081222e432f8ec789462a2c73b4ba18d3e01c426a800f174239da26ac30d09aa3b1c2aa85731daa002c088815f1daf26842684ed5855e0a14769c23503453b2e1c7839100153b1e26a830d07ba205c76385c90bbe057c005838f1d961a8c35e830709ad3b2e2f185b106c63b3c2818bfb1d6b25f44b88eb514a13b1e35184ce971b241c4b589dd171a303a528c1fb121d1356009800f09aa19942b583f3102e015452884ce89ab175418684150812004c1ee83f3102e3b1402a84d5001e045476384d700160a241b1865f0d36177c00588b9034a16c476789f71d953b4638886589d9f3aec4bd4ecd8a0616c476585650fd21fbc4fd88190d92243c0fd897a9d973ab44b84ec98fd21fbc4fd88190d9219e44bd4ec7801e0454268800b04f60a2436b865889ab1354762c15f02ae134226ac00b0ff213541408ec38cce068a26ac00f022a135a186c30d09aa3ace039807507352a2e093811493a3274408d893093a319dc545811b1022280c49744d589aa0c34039800f0d3e27445d0c115024e2d4e20c84a289ab175426a4a8b823630fa26ac30d00ea01cc009800f07e6205c02a811507361a7c28e84d48b33)) (q (ReplayFast.packedGroup 6 0x16c420a864d16e23c8408582af0d460f744f4862b046a0c445c48361052e0a2c32c819d1d752e2631586fb1dc5193679d82af0d4603ec7878ef50cc208cc5c4864c9b7725e44c2896c97ef172479d85b11d5a140c62e8df7101a1f6c6dd8bf7101536ee79d85d51d5a31746fb806d07ba16c45b889e88c9b3cec35182af0cd636ec7a2851d0da210543264f45855e1a8c2678ef5134208cc03a8e989deb1a8c26784d308923b2608580589d7b01641a586bc93ef27dc2b085f31d69373611981a298ab06c430a8dcd18a93ad675e890c990b0dc449f4599900a17aa2b9cf3b0d4603ec15485730b32115424e8e0d18e2321476d45998bbe16625c6c93d06e22e322ccc4190b3135c6154833d1d8130f62f9893c939b0fc476d45999e761a8c222857301f616c425180b3015616642df82a90d460f741f58c7100b20c445dc823304620444406881f00de3b322ccc573094602ac0598f3b0d46111407d83dd0b620fbc1f582a918e201641888233101a1f6440f87db1d922d822b9cf3b05521a8c07d859908aa2734638857306222ee416781131dea16a22ccc5df0b92175479d80fb1e8a16c42f18599187932264b68eaf17fd30f6351844507ba37dc1f9805700aa3ad45a186a3088a0f7461e464d801635c464482790cb116662ea80fb1e763d142d883dd0d4637dc00a84150b3236ec2678f49034a3d1c330864c9e93252c77485649e8f002c31582a91ae209e432c8ebb8da219aa75ac2a90d4607440c98311067a30f64a58eb51d7619dc409881914ce26d462d8c3c9da7253448087f7126d3aee4a083711d753ad675a897a9ae33b4c0054b4385520cf46b88b429e8b0aa43518449102e31c42b9831117723b6c08985a904662fea292c0750a493d0e1bd8b91132134f64248d3d1ced3d060398a8a9e7f06c442e4f3d92d6242449f887b12393cee2ef80949e730b3c16482e7016d36ae336869f0dea36aa79bcf3312012d265a487769e6b1ddc5588bd89e67078461d4f318d5a1b744888b0712493cbe36e8f1f122102562ea80949e5b12d46fa4c65902227ec63286c49e571b2430a892f06d624fa749ce9312f53ca62a083c8970b2e145ec8b6712553c9e0578e489e4b141c4954f2384b20d7a790c69f09a6135c28e89a09b7701cc34f89a11b753c7e19889249e3b27ac4274d2f826634ba78dccc3119522e61e283c905d2269a44cc9a11e1214743724843908622e444c408b811600d278cc365126d3c5e613892e9e2b0ae448d4f138376068a788cdb901ee0ba40c24f0f8dd23c242674f0d838e0b22785c08712313c2623c89a09e030dc44924e8d82ee36da633c2ab03823a625c2c94516ce24ea54fc9b91a4d21262678b5309ad18ee54582ce86f3141c5f74095909234e454f841906f20fcc34d881709ae015463685c9170a025431d8e8c86f31a6c73b837916a705645454a9f8d362d4a4e9c5c90bc6274c633896d121625e44b98a9f18b5319e78089d398ce25dc48787e903c2274c783c99711213b7e0bf8db6930b261462d4e679dbe399a780c677102622745338f011e0b0dec4994f0186f63c02767c97112fa013c63348498c760f742d885c90bc63adc7678677103220444da89fb132e2124781cc2709563092780cc5b12593bfe2e485e31d6e3b3c33b88131032299c4da8c3d18b6252a5a9c4cf16a6205a77bc92d06d624f2767c93106f63b3a75ec1b1124118ee31d8b711a7313944e6463b8832105475e85e301f60f742d88d390df618ec4f4862b1dc70a7432c49e98a3a147c771463b8df6178c20e869f13d2008c37283eb0cc618ac314863b16a62684273849d09b2055477b8efb029e0f2c6dc82f69df7002408a4ef79c7e3b044d383c89d7b145437c85471d53136c4e64d398b923a9c1ee85b11a713a9e499894306ca1b4a69cc59d1d4e20a25a9c4cf1a722d4a326c55b0342002c0ce862b0dc2193414547ef8be6316c3f788191d7a19dc4984ab786ca24f22cecb090b390e6e55b891881f7177c07d430785523bea07dc0fb07ca0c1a185c28104f6098a183c30b07360c1c4d185e30b92105407d83cf07a21a8c1ee8eb1107a0d2c77b85b107320d8c140827b04c60694754896d12f6242c4b98ec78fee2502754cea913ee2e32185c5c9073603ec1e883cf082a3bdc1e986a31d8e0c2c26c4a9f953e303a74ac48100190c2e1858e949d8f0e6c07d83d1079e10547638ef7871e0e44006851d0c52120207dc5e31dee0fbc1838ef709ca03ec706849d07361a8c22a836307ba16c42e48eff067e3c041548edb034a09440e0831702261f644fb880c9e030bec7508ecf1d4a19e47648b8c9dff0c1c20a80fb1dee139426d839b0d461c4c1d58efd87323ac60af8eb09df70abc0e940fb9dee0fbc07d4ef9935a23da07dc3071dee136c1cd838909ce0e440c28e0d09ca127420c845506c60f7420e8ef904ba094435185e301f60aa4165831705f205546dc4ef99db60e241b180fb85f616c42e485e31d420bcc07d8ef91282247c1b6c36d11e93be633b881314ce316c4b58d37120d3b6e1548eda9def0c1c2ea89cc9deb08cc00a4ae38e062b8a779c11b12693bc627080589ddf254c4ee894c9dcb04d409b82ce9ca703044734d539c7e354a6fcc2890dbd0e6e2ea839a9743046c49343af875e0ec42a646dd864e0c8c48946d392ea) (q (ReplayFast.packedGroup 6 0x2c9c7678b0b12ea2a3c6a8c6c9106e29640fd4b2792d616c433c8813161625d4593894c8f4f1a6c26f87050f4d2c9e34d8e3b0e0a3a72547c83d19091196232842e8ef716c43bd8b271aa220f454788fe9aa32fac4864b278c2a3d4a3bdc5d50c2a16c433c8819136a2c9a15ec71102fe2b62138c5d50ef616c41388909123a25ac6ce81b10be219e407d881314d2253434d84e5094e1af404c82bc937f1c1435f4687897e17be0a78125030109c62ea877b0d3616c42f78a3504e226fc7a342719aa2240430a867917fe3a1440988191022299c4028727136a27ec343827113b935466ca89068bdf17542d88679103226d42c6881113f6277430a8bff0d0e1c9c409880514ce2e347a3827106e223fa138c5f704e2119c6a8837b0bde36723bdc5d50ef625d44b7890d1a923d4e0f08e848ef717542d8877a9ea3136c6e5477b8cf2204c533877b121224744b588bd836215b23bdc679103226d4409861516162c9a2f7c8bd0bea1dec3be826d085e17ba5a0c91d127e2d044b54f4f8156129a7a6c51709a53d2e25c89829d7b02cc75e4f49864e0bfa7a3cc0f11f53d1619f82550621399e733897a9e7738342694f2b83c20b62790c4371bed3aae0858360902f205c7554eff8f360b4a6b3c51d1acd3bc631486589ddb0d2c4d14ee9855e0c641458111001527d615889f49dc711140e689a29d9f16c45654ec795661b1a75ece0d094d1f6e15481130fb626c2751c4d3099e042c21980589d2b044c4d88d85062613647068dbb026e112c2804e439c1a36862538da1093d0c264308309039d390616f8e429a4700246914dbb89ba3bc21e8c38507a1358e26d849e9a733614706429398521e0c1494ae784ba383240bc43500dd203621a800c9007015c57347db89b2112c638863997720c5c14082368acb09741b044158fb6203469b87c688132c1c4a2430984ba0c52183c2e1110108ee006811109b105264228aaa81f71724011c5df0046175469c869b01f60f742d886ed0bc6000c31c40fb8046175440b830908aa0fcc0a48d390d36136400884eb01f6045403884df1346178c1f9801307ba16c411d8ee91742000c3418e41034a15944a540fb8046175440b830908aa0fcc0a48d390d36136408889a30696105420480fb0bc60c1c35c46399dd2252c4018564860f18e46b183069a73177c01185d507ba16c469c4d5b92820cc448f4801960e246a2b9c37b1b1d15166ad8058883b15141e443d383c2240204ac7430ebd008e2ef83e3012a03ec34f81490046198c3308309093211541f784e509b6383424e84e707ba16c479d85730bc60bec6ef841d082a3a84089811102aa3a540c280f3100208cc188831b04ba36ec0d181d707a53a565c48eed1d9a348a6b1c2311d2902566b186a307c602526b1c3e3061213941f784db1c1a052407d83dd0b623cec2b985e31d9e32240898801055e08cc188831b1b763c8433c8e8f1026299c7714c8989b23adc6c282b117f527a671783148293177c0a449bb92e625b4763890a8ad70d2c4dd414999120c2475e89a313d215ac26584c901f60522644c3091d7a268c2b5851d0a3e1bb420a800d0c56358a0a4c50307ba16c41f285c90bc605244a78677102220f44fd89f712a5052635382fb06962ee4751883d19122e3445188d712e6242c0a4891e9d7b27a42b583dd0b620f9469cc95112963ba462d49e987c615ae18484cb0992115407d8f3b1bbe27a469c89a309ca15ac75b82b1002927a622a89e90baa0fca4f4c4cb09920f742d88e0d09b63adc6c282b107de27a275bc2af04660c624f4c06d13d22e9a5b1c4bb1be9274e289851700191936154866a87a30a741e443098bbe19341e88309099e1a6c34f80131d5a0f742d885d507c63bfa3f7c5f316c518ee6cb863a861319341e8801106121fbc34d84d70e76365c35e47ef8c9a0c243f7869f13a538c63388e308fdf3adc28e84150c9a0f4439d800d06120f742d88b8907ca0f8c4a587ef12a12ade55b892c9d6f193418489d387ca0f7428185b113a527de79586c4861319341f08308900724540d889008613193435183d109ae042c75e864d0d460f4426b810b10061cec28e800d082a0c221e9c67710262044533899713ee2cd44784307860e3902184c3e507a60f742d883e31e9206941f0862b00b208c414b865904c61b44184866a860f0c1c18848038c9a17244014e6786e2250244ecaa91279200e40183e50b620f7418d889d07c238ba44ec5031139200e07d83dd0b620f947338eb70d460aa4188822307ca0f742d88f4512f225cc4b68c5b0be618543f488030bd53d1628185b107c6319663286769ccf178c1f283dd0b620f8c7334ea588e211fc32c489d9d4a36ec44e8bff0c2a321275dc66d0dc52fde14c8bf6964f2c9c483456b8ad619aa54fc66d0de622d2326c5df0c99200640688010fb21f6c3e3867903622a7a326c5e30c9931560b587be97ef07a4145464d97ee172432685d50ae616c428183dd1d46322448f890b12da31544b94c898cf2204c5338bff1912352c2b281b116b53a964b8898512f9399e7a4894b1cce3ad25fbc5c90c9a3cec5fb82af0baa1a8c17d857301f60f742d88ef50bc608cc188831b06960cfc75d8ea49e4319e44098a6719123b8e62d8eb50ac93aee5c689851d4119362f18f3b17ee17542e4857301f6) (ReplayFast.packedGroup 6 0x14027e8c4591fa10c1e5d08fbd0d22197c3318fcf0a021164225845109b2194c32e827d0c6201cc5458115001e0c1a7e9c13702620f327e8c4510cb93f3e1a881351c853f365cd80258022009426c4fcb8252134a7e4c69b1a223eac34149bd96ba137c34d8a0b137a133a7cfc69b0e02137c5ae86b70d0611347cf4fc78d361bfc73d89a31c6938ce71986ba9f8b0a140fa4fc380d601bc0368b6c9f83136c259849e9f7f095c12c82ce9f2300247c84fbd8bbe008a7ddcb8f05b13ee60c880369f6f18545c24fb592a224dc493894b12a6298c2f98bce9f670dec4934fb188ea1eaa7d7cd4b12453eb675789709f57183427486b68f57133c3d584d89f530e2c1c68d228e930c8c5ba83650e913e9e30781c30af93706009855317f133ee49589251efe239a186c0730619051667d814498071bf46e040918122300c26c844b09a53e961448fa3871a2c0e006800b160503e60a8815b01f10eb616e83ac9f430a7c1e14f9f88b2133a011c5d500453e7679989729f3718ac1c586e49f331a7c1c88e9500d53e5e3038a9302163cea7cac14f024a3bea7c7c43100b13e2e22584d89ef734cc1938e029ec7134c2538157151505ae4d1860b1ba1008e011816b1ef61bb434f8f63129d3dee011897312f216c47bd87990fea178c48581e10b1e25cc7c4c1e111193dee0118b0b12d93db6193884c91031be444040239ef6008c41e8f8f1eda3dee4b585b10cee178c48388959022265c40c89b511293db62d88acb02d61a7c01186fb1ec6178c2d88b0b12ea243433b8819102226d44cb87908047008c4a5816b0d3e3dec7c58f891eda008c7c74f9392962c244a84f6d9cf6268c7b641678496059a7c7c5b10cee3e3c40940239f1605ac01188818a2a3d42011c16b0d3e3e2c7b18f7b1f120aa42d885e30cee008c40c881112d6241c4da89971129209612f8eda804716c433b88131036299c5178a6100463d2c17c8881104a02647c24f91801600343ec4f899ef616c42f18f8902d63e3671289a30c160d2c5b44d39899634e27c5c16b1ef63e2c7c68bc31f22252a0b3c5f902cd3e460b588130dda3e3e58589509f1b0aa42f1864301f61be437685b117863d2c409881b05f2299c5178a61110202647c288251f0d22062538881059a07047064f8b8bc605ac37685b11f1319e44088997103226d44098a2f1f1225bc400c80112793e265178b0912ea1e444864f87927a25847bf88f09f0b250c4b38f7f11ed3df628a84df189d3dee0b58f7d1ef6178c2d886771022265c4098a690d3e3d8c7c48f851f0d3e2633b8811132e204c534869f1ec6268c73d8f87924e3cf47c48f8712953e2647d8f3312253e1e480887b126d3e165b88e3306d12db677d800d16d93e0e2d8867910263e06517859c9eff05b40694f7d82d61bb47bdcbc3102628bc2ce85e31d4d3de64a189331242284618e8a109eef05f42a54f7585d20f2a7b9c6dd0d553dc634f8f6f89a62a2c2534f6b93ae0e6a75ec52f13753a0e0298ebc9c87198c1654ba9871a147c3724b7b87223b2c0068b03801200523bbc93b0eee24aa528c849094d26c63cd8a908f771eec4ee499584fe06640fa47cd822601ba3d6c4b9093d1e9e21884330805117e5d48e0c842f07a410b443d91ce23a43bb88f684e31374248854682d7178c528883d04e217544bd816b14a210f44b4850312e216c44a286791026206c53387e30046117c272849f097219165bd88f888bf09c44a9443d921e1a6c4b885b10cfa204c21e8945146a254a21ec7a712461c14534887b0c8a24d20b5ca51107a05aa0d7c4b91be905ae13885d512e22c0c18d897b02d6248c68185e3121d05ae5818a510d0609c42ea897708be10f43d38935128a25ec4b485b10cee20644b885e3121e06bc0b5445f84e2254c5288b03069a1a6c1a589a3136238ac30480fb0692390a1b4cf6f0d7505ae2d88677103a1cac40d87e3103226d4455887511be178c4878e8308be059c0b583210a6e0da41d141678e6a1c6c61487cd02ce1eb21b4c36913292c0e52882710d363dac4a98b031edf190c35e4f6d888a190c6e74f6b84e23736272895288bf185c2c4846708bd0c0e1578dcc81ff0bfc181836901fd29462ea827112fa25c4528897a9ed30abc18b4a5198de1aa44148a590bc62942322c4df1b9d15a63228569150134060af8d009c7738ec189428185020c4a7b3c23106213d9634d8f6389ca2c0c35b8a81184604a473b84a69ec3182c1aa86be9aeb00346ba4f5f9c5e0e141e442718bc609c27aec26d08813d6e07e8b869eb30c741d04f57810201f429b4f5585c623d27a3c345038e0aa41644d4d8bfe3532774c06f086d35be3888a20937724ac36789188e5b0ba40bf83cc8ad304bc2a54533855235bc02c445f8ad214bc38d845f0f9a14ca138c72d107a175413889ba8e5b09c42ea896d12f2242c2d889730e5a303a767cd230222361479d4e9585623a520b2c04b0e361f3c0b244858c3e0fdc2c44165931212140b24e3b870a0e1c6914533931212140b385329ac701f403f83a495a70024569445b8926116a3e5c6830d7918863e58484866b142c2868989066a1c6a0efc1df0c42162a5c9c813145e0cd2593ca2f18412a3e018802f0b1d24262588d62804716c41ee8b930045128612884a08ef71a8c774427184e217543bd890912d6)))) (q (q (ReplayFast.packedGroup 6 0x1c5448083d30b6a0b6c256858e93170b842ef898a974302dc4888ba10236178438a4ba18d3e147428f8eeb1a6528fe4a689271e2224545d08fc7016e254449b89530a06334441b879b1faa3ccc51f890097432e847e3895097432e847ea4f11902a253a4d2c2eb134928e625e870b0bbe1a5c24b8acd0cba15e400582570426073a40acf111472145428985170a0620547018fcf126a0ad47e9869b09be1c0435b86bb04c20d7409787011ac13f4e4928933159a17c44c7882313f627da40aca39102a20f47e94fa39f461a3a7ebc2f10d2d3f4e380869b09be1aec15a86b704c20d740978d61897a358240acf111472144c28a8503102a3f3e43585df1f9b12f424b8dfd1f6f00fc6f84fa380561a5a566c70b0bbe125c5664815926e254c5a489508e2b1c3417582a5102a149c0af8714947325347888a39124e21ac7d1869f0a3a147c5818eeb8cda0e2c6f2c6f3160b18ac3704a3f898601042f28cb10a4e05740a98b0480030adc15c81ab000128e64938a3912a23edc7758a3e90ef1bfc2e98de510ee2cf2775c6ff056a3baa7dbca3f1743177c2618c44947f0ad478c8ba09473249c51c8fb7056a3cc251cc66d0de628e451f8fd49473167441487430f361bcc49b894b10f624045538a389e2302dc4a74c758c3a31d2522c0411e2115a6321856886a30d445224ea38d463a8a7e5c6a31d292bde3828e7b188e38d2423c709108e2bdc5054e8785aa030c74341659986059244ac5b711293c4625c8f1098cf19846334b858d822e127d5c5b904d132263518c888ad301342b4429380fe0a4a31cc2a90c7129160298a449f4f16cc6d24d818552360269cc4c91a71077e2da81de84771a8c11d4d3d893a34f276cc15f1db1382e0098e0a99cf1c446734e118b923842601c51b180514ce35185329acf1a7c6b348178d3e205a2b5c69d0ad5274630589d09d233a4460f4e37855638da03cc55100f135f63388d7c9657125c595457385f615ca7b0c7071ec13e6e37d8f9a9f3f15547d34f4989ca127a232c69b1f5510fe21f846493eb1a8c4fa4ae38d362b8a6eec0751bb9111634e8444885f10fc2174dbf8ce236fa462c5511189370e1548dc2809b098402648d585d2235270cc07d00fe0e9a62ac61903ca162a5aec67b102629a4592881d0e56299c18e8d031c3206ac4ce874d0f06315404e4a39926e2d7c47549bd8d36137c7cf8b5d0d6e09844de8fcb06b902de05b86ff0d3628e426f8b5d0d6e3f2c5404de58dfe1a6c68886030d6e37944d14dc18826197251cc0b71f8e1bfc51c8dc1124e3bae553811a9b8302dc51c8dc1124d379612c825d0cba104c6184dc19f8e20f46a04ba1929224dc48a88eb148732e452d89ac947302dc41e8fc70cda1bac521869b1d760a241c9815714712cf634d8fab0c06161251cc69b1ace313c26c8dc109d213ac7e684371502004c1ec8eeb16d1275e5c78c2490cf039c0e58221043a0a640fa418b9e66241205bcfbd1742062c1708867016d039e0e28de4816f3ef40738ba103160b844c589e3016e19847e78a931679262e33686f70d21062e5d08a3912a2249c7de88c913c2254c4a6885b1186223c48a8fb314c623ac4d687990f3629a43b3883713ae3d24366818b0452143c288898a991f130c6474fa392a625247d988eb157e2b7e5c789ac9473249c7de80e717423e8c51c80518986014251cc11b0d871c3451c82a505d61b0c3308fd3099e134c56f89a713420f342bb812915253e8e386866d0d3e3aec7cd8d671f4513062608fd69e6f1304173869697433cdc0738fbd17423e927ebc2ef0d2d3e9638584bd092e1a3c34b854d0a8e1984511817b1b76273c54982570cb93cde4a88f371f4a3f5a7edc8e30956304a79bc0e71f7a3e947ed8927129224dc4a9836b14fa20dc3cd8fdd09860b9c34a86610cc6349479b4fdd9faa249a7edcfa51e623ede41189fb1f6e254a6a0c949126e254c48a88eb19a70dac6a08cd314f92ab61738aac9fab3c647544fa59f7a311426189270d3e1bcc75d83631d51370626984d9089610dc0128dc09d53252449b846911d5336e52d8b5e968f1c3c5a34ad98e1612f434b8ad914452e867de89e18cda1bd467c48c98e1e130446449c986461aac137c8290f362d7a073c0e70e162d1c073826f13923ef44f08ad98e16125c56c854701da1cc421483cf1d5127867de89e114471c2c24b854d0a8e04c40c0807300e2336c34549e18e161a7c6d589c10c560e4c0a88a22939312f4073426f81ce1c2c7de826e860f1e743cd89b5106e12142c78c4b1365039e073869f0cda1bcc4e08ebb1ace3e944a880e70d3e1bcc75d89c10c56184c2ce869f07260c1c0ab842d09b10c1e41583831392252a073c30712d2259c4b180e71f6e2ac42ce43079fb6039e18380b71faa3ef418380b701ce197c26984cf0e1a1a5c5d084c3054a269c56f83cd079604a40ab835f0ff2097410c40e79f7a278205bc70d1f7a278c170865f0d2e134c2678fdd016e039a7eec08d1c8602de71f844d092610c4329865d04fa18c2046c08d024e02da073ce4301ce2a2c0ab83c6860f2524183870d1fb73f744934307860e3f6a7eec95112a624dc2838b489fb73ed47eb4fd992c225a448287f712753f5e497897512ee3a745a4893e860f0c1c1708fd585d62e82183cfbd060e0a947e9cfd11fa6) (ReplayFast.packedGroup 6 0x33e21dcc70f168908ee35186f50b8e2e8411d85590772044c60f840109b2200c03a84311589100635181131082307a11dc6f50b8e19bc20083f9047601cc2254a398b42195a09ac6a31f52134c0e28501026a3b6a3e6c75b09a51d0602a874088031bd42e386a30cde08ec31284790b4a136420087cc84772e8411d86f50cde171c4e183870d461e3c51c4b478b8e19bc5758577041618cc3484ac58a0208dc09b89f490833e2c42049c38ef61fe44e185a684772e847e586f50b8e19bc1dc8ac50475112e31288788773155c2ac85511016203c01b8039103e1f642838b9904e508ee5d08fcb0dea171c351866f04761c3422582af07f2002c08883130d220bb41dc8e0488972e847e586f50b8e19bc6678b471006112c1fe877a84772e847e586f50b8e1a8c337823b055e0fe400581111b0a0c4c18c8193188204dc2694c4186c231041738d19818e061c0b04c419546310211dcba11f961bd42e386a30cde333c5a38ad907aa08ec26c86270216169c280827908b2114432b4ccf806e00e42d54b478d46133c26981110ef60f5401c4ad99742200c37a85c70d4619bc2d585a50c4e233411b81110f1e1d6c18a4a95855e3a6a4c6c40113191e3e15489ca8e071c0c3c74a399c66245240ac3fd1c151dee2d588cd0b4911e623c84750b491bd605b8051098319b437a8d18875f1c2c2f084c084e311d42104215855e1a8c3bd83110632096475540b780a219d410a8815016d085602884bd042a1e8c43585df092e0b847e68513168e0ebc1384a238e1e12f44d288c91f6d218e3518a9484e312f438785d90d1e198c33089a50d4609c47178fdf0622042c43080591e8a333a10ac051097a1c2c2ef84970d2e218c10a8b551e6e144c511486390c6145c0a8854c842b014425e85df0e161a3c33186610d2e374c24b86a314722b6428985171be23fbc2ef82151606196c32e82830e660c2c1884a398bbe1c2c3518fa50a26145c51c8607152636ec0858d61025e0c4a431c8631fa60e627f7cfd701da358426e84cb1bbd3fb612a89f49fd707845a54fe98aa615540364fe78aa615540374a9585622a52645cc8b0d913f961b88c3c9fc70a9c127825906213f8612f81d49fbf1a8c6ef84d29fbb09541858316805700ac4914fd384f6196a751cc1f046a08c4751806c852b0a547af4fcf9dda15dc22680589f9301dc1d14eed8af6097c2bb4ed3839a0b3a701c11b1c053a5e4ba890d03c23a5a432c8651136233c4cf4a1b85d61c3450d4ec583ea087a225c6a300e601c4088806b047608dc22589e89d232e3c626418b9256062c49d4d118aaa1aca140c281062d1c964ba89430e4a2432642c65d0ca609f41534ba18dfe3bb46e784eb89d62a02400cb0910012e565258c850d912b8e13f8285062129de05e8a7585aa309478046c389b229d426943798a6a29dc525430b84c20d820b5ca7f0d59014633a82db174225340b580510cea0b6c0b88949129624044a983d30b6a0de2028c67505b62e84028894d1292254c1e98a4d106e1e6c5c5888d0b2501460b585d315c61c5402886c282d719d416d830b02d6252c5d08ed312a5298e3518d1082d70c2c0b58fc71d2225344a4894b12a6298c4a8850717293a4633686f316ed37662f98c188c1b17cc76345338146031404b44a18942074412e89f4861719d416d8ba10615119604b8aad01910c2e33a82db02d6119415486a30ba618346ec85330aaa3ed40898ec51b0a181c0e68803068a3b641858e909f6b15542a980149d8b0aa435187db022631ec31c82c3012d14ce15486a31f663ed400981c5139e01547728347021614cc5dc8235073201cc21b8ec49f6b3ecc7d48ee29f67014c0e689ce9dc731c43518059021618e26ecc60d02d6174c33a82db0d46039c7d980571f52154c77183ed0926072c6ec8c790fb600e27d9c2a918e237a416581cd011a18e27d4c60518ad183633a82db02d6183430285d318ae19845564f3989261092771cde90c0a0fb4618460d85ce1832344c5db05ca3492306c2a918e237a416581cd015a0162232c2a90d463f241a484650c1a1ad427484eb13463b8c79c8de9022627d4344882704623bf42bf460d86921a8c2228a3d0c1a183c0858533104e360411a839902be134a788c57d01f615e2775cd85046d344628f887787221b8a0b5c67505b605ac43b894c863f0c7c4c744658dd634442328e2a90ef245449b8ba114c6252443b895117423bac4a94eed8d461adc77686b89dd72c1c5588b669c73130c0324b7b871e2dea0b5c67505b61a8c71c86ff02d6373a73dc2b1073e36144ed809680031d0c0004e39922a254473d8953129a38e44a54aa38bbe2a8a73dc67505b62e86351866d153e1bcc6b38ba10a3e2c0a71cc949126e298c1988b6715622d3a719c949126e25444a98e3915552e863798a9f16f63aea582c4bd0bb21a5a05bc0b7160a144c7e74b05922a2c1405b85130ba62d5638584bd092e1a5c6ed8df0960b253448a8fc7016e14547da4a3f8df61a7c51f8d67185a3ea45824a3f8d3e1bec3718d671f51262e0e580e7043b088410e827903e9034e0b68b5f16aa034a256c69f0dda39ec4d18e3316e10b6e4a78f11147e25345d0898b016e140c4a98fb30d9220dc5c5879b1dd6252c2e9871507a6164c25682da9dd7140c4a98fb30d9220dc5c5879b0bbe)) (q (ReplayFast.packedGroup 6 0x16cc6ec49a98d3e135c21684a70132127c25c862b1c7a3fec1c78d671352088c37d8f1d20033fbc7ed4f1d8cf6204c40d8a69100a298478a8f850be617b25d5c26104be2eaa69ad00112652cd60268d348b1316244ba40878972021a547cb3511ed284617a8218837f17740df428f851e034e4b289311282034c47a428fa05619dc40d87e31e3629844088aa5132e20644da881314d23c747c38cfb151e40645088b5911d2326c1fb89ad0e320a3a81dc6710d3e133c7878f0913423ac41c986df102e38fc1d882ad059537666ec893ca073072410c50378b861544776503588ea0f5436150338d3e4052561c2e9158540c602a843300d6045280ac7ad2029375e0e28dd69ecf0e3c7b34f5f8972003c7af502f8d3e0e440888d8496ff2dfc4a1502d92ea225448640858aa2021217ec2fd13594026804892ea057247449f8a11125d1ca633d816d0e52206a06ac67b103629844098a690bba086410f81a500760aec06a88e49acf218c6b3502998e23b2a813c2a91a7140962658e0d0d3e3adc7e54d67893e129c25c8d451acd2be6338901d15f1408e80e8bb6a04314bc4b34ab7956e2e627d5ca2f1f552fe63388bf8a03f01541f58da0a03b155c2ac806ca03702941825019923223947bf8912a02f0fdc0b4501589a63514253501386de26ca808c1cd0c0e15fa767ce3d147e198c37d8f9b0d3e0e2437286291d9d3d567ce8b5f1eaa242a7fcc2a1038e0882791c4e31c1a139c2ce86ad1f6607342aa855306362eac7e140258226100401284d908da195c127825913e9041637d8ffb0d3e134c37286291f2a3dbc253849f020a35140758f229a17250c490893306ca3fe4685867aa01f29a45178ea7201e3eaa707c555038615e2655c00b195621f24dccb611372383a807c5f31e294036150822104be195a765c2af001608d47658310a0170b8c6925009923a0c9c4ba4f23878e3c8c1e5500792de24846ce890ca00b043c36147498e9225027d2c67100e63e92131c29f0786082c13150038aae1564035500196be250a7ffc6fb177d3ae65348a2f0b3a3ae44b74ffd81f639dc39981149f573dcc492892d11fa3eac4884ffb8dda3d92785cf0b12553fe64998b8712853fde5848edc9feb1ab44b78ff392423ad43ca498d8aae26340064fcb871e3f2c0364ff18aa20fa46888ff10cd53fb6037811309b211b423a827303e20a8432b82611fd9205e33888169fe30ac4667481788f2156440b4c0582e630127f7c96d0be625e278ac96f1dba3c527edc979123e356c4504cab91c234cc1988caa9ed720bc3a18e0b0e563dac4924fd387fa108256bc7ab086e1b0c02a8ad69f9b07b41394a7f94fe24627e5c2b11a713ede1548edb068a094418b4fa58d3e1ba40ab86c309b20f5456d4cb78cda1bcc65b4f99924a250c4748e791ee53e2e31189c09ebf004415881131f32032460f849b012d34661c881111a313d264c1897e9e7b3d2424f8e591a723f2a79bc51d0a3e0032790c33102d529fe1988a7f131d3bae060816913660b5a755c009001a00ca4c1c185025a04c4251452d8356267208ec32316ea20bc39583a3073614b47ed4087814a1292000c323010e22843a48829023a000222fc4bb1bea02c4173845f09760b9c4c180fb0d2939ee42484a29cf320a451787d51cf2326a4e4c92b139223ba719c0c114b538c625b8a2699b7336c54c4e0b905220bc3a1872b0ebe0e6a521c9331286259c47b8a43124138161728f4694b70b5452d8e549bb3258447880d3125936ae79e892e9acf36cc18a4bbf871638c24f3c5d913cd02d669780b495770ab44e549bd8e0226f23e6c47907aa1dea375c6f50cde1a8c11d8d670a3e0e440888a63157636ac3758e9510060abc18987cd068e2e8468c480382220e4428f80710d4633e415484d30f9a200c5df4d6784761bd433785c70de62a7c6b38bb58c46384a5d0c2e719c52086317806d103f0ff456d46b3871e35f211dc6a30dea08ec35985570ab2207c088815f1b8d207e37a86b30ab208ec3378bb5103e286c293852503e2385a40fcbb517421bd435985590cd208ec28186a3103e044c29287148eb71d043ad8f20903f15442ac855710161f644108dd9103d2ed637a84318b8e19bc21849d393461d6a38ac39919f11ace37a86a30d1a274c038823b0a2e04440af85c70e2a2ed433786b31b8f01c403582b119f12ed62e3866f0026371a5a3c3f90015274e34686f50b8e1c34337823b1c16149c7058b470016274a5a3c627053a2bb422985411ebd20065da86c48d1b08ec35186f50cde171c5d08e0b1002004c15783f90016145c088839f0d461bd43c7875b0e821a3256cc3711285200637a86a30cde171c3c78ba1047638cc038851702223814667880107aa1cec401875b046e366a400c6a30dea08ec71980710222057c5d0866f0b8e1e3c28b8e0b0a0616942d58ad90c26075c0f884d718ba2d1c4a986c5106e20d43cd8a2f10022d344a14e338cde171c70589c31c66333c004844b10c538ce33785c71c160034293862718821c2c29d865a9c1711ec23f85a49c0b05740af8e7a99f33bac18c49d38a2e274c0048cce988309f413c85a68a7714ec29f868e889709fc14185a684771bd4337844b04752e664d688f0958b26b447c49a591921c3c25e8429134a00fa420c5cd0de9112e2e384318e16) (q (ReplayFast.packedGroup 6 0x247c498897912820d94609441995961064485891f126225b479f897895970a5c0f688e304e6097c528c4050cad238e0f687c78082086a20cc2970cf6204c3e38eb9090607b4020865704be086a161c2fd18ba0fac28e851f000200243158e3d0b5e1a7c73b82c30212016414b84190df6196c2098e7a8b5f172401144198a3a147c000800905fa0fac34f8e770212016414b80fd058638f47fd83ef18ba18ac2818e1f1cf6104c20c8cad0cb617c412a86d70da20a2c5cd81d703da3e642d7891f126225e41b28e5c8b5f19ec8038fab10250bf600082fd0baa16bc1568f4f0156383459a8b0e8b5f38f400082fd0baa147428f80090c56004400785031ff616bc2738e0d1f962a4c14b86570caa120c47186fb109319ec409881b145e1f8c79890208b5f17543158011001e1a7c16184a70152212454984370afe015c2498e47039d0bf600082fd055a3d3c0558f4b099631ec04b42fd8a3a147c00080090c5638f434f82fd09ce383414b85af1ffe1bec1c580230caa01341e480871929238e4b2891f1262238c4bc4a438f320b5a3a0ceb915961e6449889411f3a242a2d7c51d0a3e000400482fd001e00447e585031ff638f4043874885fb147428f8001001218ac0088e3d0d3e0b0c17e8fff0df60a740118453086e294217ec51d0002147c00482c31c7a000480d8ffb0d3e129c04c82fc858700447fd869f022637dc158838f062610dc249844d17121d02000c51f0a3a3fec71e82c307ba0fbc1f18001185a1fcc470800b1d9a3e4401c85b3148622c2000c2c307d60f8c1f780010a3e14742818ffb1c7a1a7c315806d055640a469e8af909ce383414b81c1166a16bc07d865713362ba420b8db90e912be634f851d0a3e0fac1f1806d205234f41558c5d07de3fec71e8e77035e31b46cb8e7b0c761ccc1658413037a2e2417c42c38002147c28e8e3d1d060b0c79b87f3001600e47558a4300461094249805920222be2587c1cd0afd2be628e851f11623fec4708e3d185a2c6c7c84a438c46398a161c0011d060b0c7f48a9306ed0b0e0008e830a3e3d2c0c18e3d0a063fec1618e0d052e1b743a486fb07160d3c1e4497f8f8e19ec4b289790a5e2eb42ce47c79026206c51787e30b3a40823a4c74904df24c44bc894111ea09bc2ce47498cf6204c517843d0b3a2dfc4b346dd871e409a161c0011d06147c7a58183094e1b7437d829d07160f2c16183c88dbb000436dc4a71e9638f47fd80b485fb21240f7c42d01a73764069867b1026204440d8a2f100a265c5308f8519f617cc5a78b750bda0bf447440b5813202d406ac96512da25e44a088f51efe2c2c3ab40b58cf6204c40d8a611f0e2c2c7c240018a3e14747fd8e3d00020f741f780b5185a23847668f910b6216cc5da88b0816b00041f183ef1c7a3fec34f862b00da02d42738e0d0996127414b822f03de03547ff86fb07162fdc01186550be20a3c48f893112da25e44858f6d12e50a3e70e8679130e401a06ac99b01aa0bd40f48eb90f32204c33d89311b4225020f4c2970bc607a40dd821883df0e3c75b40b58c56000462e83eb07de3fec71e869f016a3ffc37d829d0716008c32d86e10caa104c33186111e8a39ea05ac0010d3e39dc07e83e300da18ac1f783dd1c7a3fec28f80b503de3ff457c8235846a09fe49889791fde1d2211acd0b0cf6204c4088a67145e265c5a08ab7042b16cc62d41ef8d3e39dc6a2862b0a3e14747fd8ecb02160c2c1b0829701cb32b425140b580021a7c73b83e300da38f405a8d3d18da049406ac4b915d203d46dc804105e502d625c862b0a3e14747fd8e3d0d3e0e3c765810b046a0c2c1b0899b042a03ec14b81e90cae0bcc20b897e8003147c28e85031ff638f40008c2d1e6e35d4470800b00723aac05a8f910baa336421240b580163aac01c8d330be636743e385e3084a120c33d881b17821f8c18d8f7b066214d443e81630df60a9458740018a3a1a7c00085d51fd23804542857b1f523bb425c85f11c1a129c6a28db309ae10dc00981cf0536035437d838b0169035670684a7013238f47fd80d51fb63de433d8bc110361b745308cfa81ab0a6c6a280991c7a3fec34f838f062a0bd413f80d51fb500063158e3d051e139c70684c7052e07bc01180010df60e2c32a804d078a0f2464a80ef01ca1292000c28f098e07bc71e80231c1a3fec28e869f201e1b6c43688a3123e24c44b689791fde250458488290f362d7c00046db83de0a5c3158acb0db60bd433d8d671026075c5178d2f0b3a0d8c5214acb9c3a19e475c8812948b291417980f48db712e425280991dba2b2c020842707ea31e41eb90090026075c159821b0cd6010c36d828a9dbb25bc76e8f1ca01326a4621900883df40740f7500f851e383414b84c7099618ac7fd8e3d0d3e0e3c1188d39204a0c54145866920460f6c18d804d03ae008c1fa8657081a129404c8f1d13523fce48f89791fde228278ec91b02d625ba4d4cc4312ea17cc4d44da196be23d26b3c67b102620444cb8a2f0b3a2a3a697c21900860a2a565d00f1c3a2b2a5fcce1d0cf2204c5348f1516163fca4d4cbc112e907be5db824903de01b2147c51d0a063fec71e869f093e368480f84a7097202646d9812709ae10dc00983d913522fe414786fb053a0e2c697428f851e247c49889791fde0df2147d02b051e) (ReplayFast.packedGroup 6 0x3fec34f8e2f1d9e0e245f086e5113218a426784d91c1a04441518f9111c23b3445c8e1a804b021c1f780011ff638f434f80251a7a02443118f090c5618a426c87ab1f2a1d0406f80411b710246012808707de037c043809109ce1a7c0128d3d07c6000471e80e50dd23ac41868ad708790396043849909ce1a7c0128d3d07c60fbc0008e3d0b5e3fec338874100820394039848d087a3ec421440e58d862b5c21e814f1b7102460488e3d0002021c34f84cf1342134c07e802507de0f747fd830d1e1e19c411a4091810e1a7c0128d3d0845009604383e307de00047fd8e3d0d3e0094784862b0c52136420081111955009604383eb07c60fbc1ee8e3d1ff600042d7809109ce383424e82fd004a10f40728363071e041407782f3123d041634f867110f2384c2ac8fec81cb38f417a83eb05fa38341f183ef0b5e3fec34f8e9519121ba426686630ce2039413f848d00de1204119840b201a0b0a072c2f500da07a411782c2804b3fec34f815501960ac47ee80248123000417d808707de0f7471e8ffb0b5e1a7c26784d3183e268423a88170222042c246815501223514072836301de25941b6891e81df19ec409881114ce28bc4cb8b991df208545a040e59dea3ab411982af0d3e0c44130825901c9024625c843d085202640208ea12002387433c881314ce29a462d8f14810f000471e85af1ff61a7c04880ef010e1bec04986130c4618a408284e71c1a138c1518b6d071a1b8c3308eed027616bc138828f10da235c4b2891f126225b44bc88f512e62c2c19380c10f321f4c4e28d6d1dd608ac342428f851e19ec409881b145e1f8c35486ad137617c418d865d10a20f22147c87111b625bc4ba867b0b663a140f281e3103226d4342858884e312e40b984a507960f2404c82e906363c747f9828f0cf617cc81641058d3e134c08281571edd024e37d869f17523dc42738e0d09c60a8c56e8b6c810f03bc04880011c7a16bc34f809309ce383427180871526383c776857f0aa6095c7e1811d0c52123432b411da00a2db2043c08701de037e7fd8e3d0239021e04984e31c1a139c07780011c7a16bc34f80df1526383c77680870aa63f0a06fc4b901de38f42d78ffb01be188c314827081bf12e404984e309ce03bc04880011c7a16bc7fd80df00e63e94138c74104e20c7a20ad03509b109c671e8ffb01de000434f840307aa129426c809901fa400468581c39622167206fc4b90d3e2db406f808715dd03be04880011c7a16bc34f81c304e21bec1c4855b0dca1b8c3148663202a139c70682a3067e40bc1e48ecb078a00347558183007203bc21341c39c7a16bc34f8f97202a331c2bf8a851c1a138c12881c904ba070c3348553004a0c441b1841484e302440008e3d0b5e3fec138809309ce156c2b286291a3209fa2b2ce3d0b5e0004049855b04e2138c0488ffb0d3e0bf42b2455b9ff61a7c7af855a8acb0bd470684e70b5e09fc24686d10aca3962368c03f084a0ffc1fd8039055e08cc161c2c3123e25b44bc8fef1ab625cc426890a858719ec4098a2f05860c6c7fb831106c61b4a2b2c48d0542403432b84110616097c12a8481043213344068f69006d0db64bc894111ea05b471942f392f20db44a042718122000471e85af0d3e12e413884e30ab60bcc088839105fa13646ef86e3206a18f4210455b8802044c06f84d885e7000434f8e3d0b5e024425c827109ce3fec17942fd8d3e04441c88ddf0dd10bce25c818504fe1234215842100820fd41ff82fd05e6026406580f485fb400433d8813145e29a478a8e1d161224844ba8eb513aa243213fc00d195509c626784d3183e044440680df001610dc01c8eab09262bd206fc48d04e1024671e8ffb000216bc34f807500e23e6c04984e71c1a037c17e801101221b0c07e8a8b087a09fc54990370afe06940e48ea71e623dac414427f883e09fa21ec1850972291217ec0df0126138c273807100ea000471e85af0d3e2bbc21b83d91f9e38f42d7862b00ea024c271807100021a7c06f8aef086e139c08a903505fa3e6c7fd8741063e047620f874912ca24c44bc8fef12820d9408e441f8cf6204c4088a2f132e10f42ce8d34863f12e46b542fd8ce22b6a06fc0931c1a0a5c27380011f3618ac71e85af1ff61a7c359838f04621ba414586610cc6075c7768f67063601342b286570906037c17a8f3d083e08841618965123e25e47f7894111ea05b418f42c38cf638744098a2f1fe9037e25c84a50132400433d8bf91026010453484271e2a0fd44d44093a066000671e85af0d3e147428f8001001218ac17e8c5d01260ab405582c31c1a037c14b8b350df6195206fce3d0002147428f800905fa1a7c3158c5d01260b0c36e83ef0a063fec06f874885870fac73b8df71cf6042402c8297175632b206fc001012602ac1568e3d1ff60bf41f7851d0a3e002431585030b5e06bc70686dd052e2cd432b848312fd024e17e851d0a3e0004004862b1c7a16bc34f82c309ce3834265849d052e024c37d838b0caa1b84026866307920f1404b80df1929024e71e80010a3a147c00482fd0586003c0088fcb07de140c7fd80930e91106612a865681270b0c273899b1ff60004007851d0a3e00240088fcb1c1a0a5c17e849d09320fbc31585031c7a16bc34f84190ab6291405e80930cd61b4432d84831092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25444938937064619ec409881117262f043b389970bf217ec180814505a903fe000894f000203fc042810512a2249c7cd893702d30c8c58941058d3e03fc042838f1d2a04140008949129a25440a78fe90c56008c7cd86e9126e198c04985b712023ea47ef810b02ab273c0e48058812719ec4088aa5132e20644da8813145e055448a88c310b622441e9809320160fdc0b488ea82ab0cc44c787230f29041600080ff010a1a7c3388d7d0d6618bc1c5828500f2041207fc0d3010a3ef431586ed01fe09ec32a84eb189d03fe31586ed0dc9034e60080858a3e1474042809180022c0a042c0010d3e021404886f50dee2efa048c08507161474000869f0122034c16d862b0df60a740118a3f08a619543318e2f1e8a3b2471d40d381220004042838b0a0620f431586fb053a008c32a865b0be2120c06940e5878a0f2c7178e3f04c204bc1af40d39292254433d8813103628bc3f186ab0a6a0c6c6704091810a1a7c7ff408580021a7c31580850dea19b46f286f30b8e0a1413d8a7104e6103457640858122000404282db0a06034c42d88c3111e252449b892712a219ec191881314b228bc3b3812116ea17ec2fc873501ab1d744ce822b01fd034e00085030c560244011808505b61bb4256885b111e252449b894d124e245433d881b0fc6034c4a58ce519b9034e18e867b102629a415c8b25103a1cac53385b310f617dc2968b5d0f06034a042c001129e0004042809100460354072814f929a254458d894a81cb039428f851d0d3e3fa47d48fb320523b8a06ac0010a06021442d88c3111e252449b891512a20cc433d8bc11026207452c85fb0bf229a439581210e3e1cf439a87530f12267415b82b9034e0274069c16d0f7d02161c780851c490246000862b0a3e147434f867101a616fc2a883f90b4e075c048882101aa249c4a78f19133219ea08ac9271faa2542069c6710002034c25685af07f220840728105926e249c4a8832301bd0396315869f071e044c4318bb904ee31c42498657009a11346fb40df929e252c653895081a719c428e80010b5e0fe441080d501a619c41fc829b03da037c47182f51cad037e315804303aa0a2c12f86d70ca9035600880010d3e0e3c08982b110b21d6c14040d3929e24dc493894b122a240418e8d02816b27244b34093a0263a1a048c5510b861dec1fe8e70810f17447e640859346132c2b5400191020002012c011023900067fd8e3d0d3e16bc0008025010a3e6c37d808707de0f8c1f580911c7e037c26784d909ce38341518add023a3e5477383c8810f000404286fb0d3e3e6c0128e3d0b5e3fec7418f4b010e383427182a3069e2b7405a809316da188c1c686e307920f143308163029e0b7477684d9007e40d4212848301a625944b689790a6e2c2c3ef40d38cf6206c3f1853712c6225448240b5869e0aa41c4902f1a1a0f22043c001010a1bec34f80251e963a0c7cd8e3d0b5e133c26989a7010e024c7b18623016a38fc2a240b5892611343d3865d084a0a9401f40879e961bec7cd8389067a04443a58be10dca0f24406803f0c5219042fe4085804a02142738e0d09c6021c1f1849d01a638f47fd83ef016a0004012808509ce3834271808707c612740698e3d1ff60fbc24c85af0d3e03543118f090c5618a426c87ab1f2a229404f8ea71e4620a43cd8a5901ca03be70e867881cb24c47aa894081ab0004012808509ce3834271808707c612740698e3d0b5e1a7c06a848d061a1ba43318b351f7e195a06ac001004a02142738e0d09c6021c1f1849d01a638f42d7869f0d8603540388eb11f4a043c0a7806b0dd2027c15581c118ce08e416740d587c62b5c361849d09c638342738185180e2db46dc8b35052e105c32b40d39c7a1a7c1548c711db63edc81782cb038e0704089818505f200cc01a8db8810f021470684e7004a38f42d7808715262c3a043ce3d1ff6021c0128f4b016b107c1374087804a3d2c04284e31c1a000471e85af1ff61a7c1548c71205e3d9c06980870c5202d2069cf97161d02d61548c711ece021c24680b51db62cd412b8656816b026424d842b007e0a8432b85f1016a19ec06a40b59026206c5178a610d523e12043cd2311c2305c7c84085804a000471e85af0d3e133c26981af010a26840398075010e34f4251841b016a034c1c98f0e81a71a7c69e89a100e60fac1f78e3d0cc6034c17c8e43110a365a069c9a100ea01cc069810917f606f431d40d380b204540e382a1001e37ca05ac69f1a7a133c4d0807507d640ea043ce3d004a06bc00080851ff60fbc1f582a91d5a3bd463881c1016a0b3a042c025035e1a7c00084d3099e38f42d78ffb1e9e3a0c2538099010a18ac314808703de3f3c2aa855320623ba2043ce3d02221f9443e8d230e5235d2042c025094e0264741869f0002133c21681af1c7a16bc7fd80851ec61ba43308fcf01a502160128e831e9e1a7c00084d3099e38f42d782a90222021c7e78fe7010a15542a98fe907ae3aac79c8ee8810f1b6c012c0011c7a16bc7fd869f010e0fbc1f183eb004a3e6c37d809101be133c26c84e71c1a0a8c56e8efb1f2a047409d8eb1175201ac1e58be10dc60f2430986610cc608e412e8e9903460ba40eb828f12da25e447a8b0b0182290a06fc6fb1e1226842468add0ca60a8c30840918df63e6c1f583ef07ba) (ReplayFast.packedGroup 6 0x1641528e7d11aa08743f9817301e2028c01b83fd1f71087624984870c4a126a062c6f1071a0f1a042c0850972130c1748041018a0fd424082a511a2075c4a7894b1886253210bc9f916c103160bc821d018a01d410b4179806a0ba405681791949087603882178bc60a94104c2e9008208d410f40c585d2010406280a30012108c14c85e3043e233424984ac818b178c02082e9041200de17480411ff201641748041054a124c468842507c200da042c2e90082031410b821d053e087410b8035158605cc02082e901ee02c42e880850752003446c429f8bc637c4213844f1ff2016210ec5e3006a2b0c02082e901ee028c062821702e6082401c83fd1be208740e3849300b1085e01a804105d203dc05185e305d20104152848d043e2354214819107f600da104c1bd042e002a070c5230002149a06ec1c7053e178c46a40cb88b213ea062c2e9015a05e42dd40358bc6031401a82e90082032c039817310ce027c06e801311b9037601a82e9019605cc2dd80c50082056c10e82c70e95032e06282e90082037407080cb001e07d450a40e1806a10f406282e900820a6446a821f037a0eb2062c03505d201042e883a9018a2a241ff843d01bb028c06540c58ba20ba40208bb1006a03140ad817300d616ec1fe80ad0852109c2278e3f1f42016201ac2e900820f042e88bb101ba01cc0708e3f006a082206ec04105d20f042e883a901ba12e454484470ba20ea454483ff0996032c00883f3091a1092223c3c10ba2010401a8486875307b414c821e8413031403583fd1e71038606e83c10ba20ea41748041176203841688447151203140ad806b1c960f0c1fe82090b55121e1ff8487084900d606e83c10ba20ba40208bb107c2115c01a841f054a393c65644cb9aa60fb45ed44ad884a126e22b86568903177443343c181c20ba402082a50bc6234446a8191090238fc17480410bc6124c1e081bd084a115c1528657043e0a1c0fa44819d8a111e03a80710532087c3fc83c2887b0ba402085bb0852109c0bc844f084738fc735805887830ba402082a5043e23540c883ad83ea01d4038848087530ba40208a1505d2198c16681bd1c860eb4330804104120ea42dd83c103da167c2d184470846107c3f98487084a115c65643c185d2198c16681bd087a01c40fa43a985d2198c16681bd1c8605fc0b983a907822a9c24d81f500ea0a1c33980010a461b9224dc2e90cc60eb416682091c860f042cf84528903100c239c011019510f61748c8f0b7612fc33981f5000201d42918f9a88470ba402080351f7232941de821e883f03140b98ca4883715445e943d388e611fc2a64381816634b21b6cc410cad0d7e2ec84b719050cbe25b83ef115909de153827704f60c4213ec31f0aee09f42098652863f37042bb4301896e127a17ec95f106608ec055878f152a155c40541e783ce1c643b842f5958a23e43cd87b70ff90bce6268ab11e610b0e000892884ff2a44137c79b10dd08163828dca83d31394494414186e227fa09fc1d704e504160a0813f05a902461c08b2c810b15442e282e31a4a198c3bd4001800202144f0809080030244000884081ab17146bf4091820a0244102827f01aa07a4137428f8392273a0f4c001126e3ef400081e881ab09bc04880010d4e0e7406a4205840a0a3a092c33d19462d0a048c27f040a0a3c1618091010a145434f8023091e18a4329865b04b636ec2a584cf09a604947c742db8bf217ec39c426f840a09bc00089508587021428a869f072204445318fdf09ba134a147c0850a2a1a7c5eb427f810a1454102869f04e23ef431586e504f6317a138c6710c5e1b7a137cf7d0109081637c808483df05cc7ba4093812a20a2042c0930cda000437a80850d3e2f54379809283cb00243618aef001240c421b41a782221b0a0c5c6070cad053e2a885bf0b4903fe0c5896281a7078410240938002021434f809301a603fc09a82da81ff034c04980ff010a1a7c1c48a3f0df61b9431481e51a45034e0a781a701a607bc049423591aa08be0c881f483df3ef407f800112a207a64a689271636252c0f481ef1202085644a867a83df0a9416e8a0101ce07d20f4c0011a5224520d3c001010a024c0a781a683cb04447ef86c3086613620d3c389129a05c448086fb0b6e1b9433d81678c262e920a7c0930d3e021409ac6710c461bec36f40938002024c4a741058002253a049c00101a6024c06ac9271e320412049c0d301aa008c0008085129a254449b867b102628bc0a780930b6e240409a848d0c52000434f8b170d5224542f88d7f0cae3f9c2aa82a10fb504d607f808500021a7c5bd8b031d2a200c0888fb5055e3614189813513a6134a049c001129a024c22e893712a219ec40c89b518aa206c3f18813145e252444788c310b62e4c35681670d51024e000893712a2252407f80850d3e2dec5818e9510063ed41578092829f00040a740d58002034c042869f0ce2035431186e906c6041206ac0d30ce21a7c04286230dd20e4407f867b102628bc06a86230ce238b206ac0011f25034e41e80d3000203547c682da81ab034c000885b111e25244a68937095a245433d8813102220745348767132e1cac7c6892706ca0b4c799831d065e09047ac81e5052203543c141459efe23aa07fc00101fe1bd431780850d3e2702082c85b1186)) (q (ReplayFast.packedGroup 6 0x26241bf8d6d09561b320c6c77d100a11040c687188a3b2d9c30985070fa21b04004800b001a1ec401480390fe619d4339858104e616c433b8811002a2a9476087e513be326a18ac31512cd1456172844e862b0c5429585150bca08be25d8041154e0bbc7a4807300e237c432888d1045e088228ac94312fa212c39243158a56108a187c3150cce0c3a00bc017195d13f61a986031b1113ae22a82cf1dca127427d44d585a61e6c41b8a7c899b37c40398cb10263151c2a681310301132e33784bd0bb2125c3858b55160a01d41708ddb1c9a128623e8428890f0fa4253804d0af9107e16e8f46861b231c00088de85fb115427e40d19af2034208ac4b31aa902d621880b5022a107c4b44115816a1a9c22782e705ca10c408a85c70cde278c2438503061a32cc21e82fb055220cc17e878f1d36155c40584a10fb6015c76d430d889e0b942e3866f13c61bcc62286231f161b943328ad50d420c344e18071081a3932243c0b5089e0b9c24388f9000223b2256cb0911e1121e05a85c70cde278c243849b928a000449c4487816a04540b685310fbe28bc35386a909030744234c001033102d622782e7022a171c33789e3016a141c234893d07f623c2234c44f016a0eb425b8ddb05ce171c33789e3161220a4411882d0faa27ec3f18aa911d231a45d18c9a816b0eb425b80b4845308a417f4465928a23e45af8934889f2e8443f85c70cde32dc21889e3129224dc4a983fb11d5108e21188f6888f24ec4778b5f1255108e2118942887b07f44b4894512fa23e4234893487f70fec555442392fa3a7c1fd8aa8883f00044aa43fb936220da1fccbfb174e01ac7568ee087c3155c1f040b58b8e045405a43e1879e360a1d6c3ad07ab1bac4a343ad886204542e3866f13c6251c7e3894912a2249c1d489371296141c3f743a992a60cbe000894685830d8c18881fd9b1e15cc78041d198de25f20ccc9570be625720a2c371127104562e3866f022a07143a88145029e18cc34784bd0cde05140a786230b8e04540738551038a1d4430186130c0a273c2f882e70556278c0fe838112a6066404c81d10487141c5d941d184863a7c7c28a470ea906661678edb04060c6c41a883b145e1cac0e8414583321c2c0a241998aa2171c08a81c50af619bc203868e828b04540e287510c0a180c2f885c701ce0b9c2a889cf055619bc1fc89e30de618cc03c81d703320e040a241d18d560cba0a2c5510cde38b44a9814503a2259a0a2c2c10d1a3b6c0818cb301320df41b186c9106e1d640a289368583249c2b982d30f321e6c51788370d523a7c6264115822a19bc2e3829f87ca0ff45ed83ac822b15442e3866f199e0ab434481150d1e0eb425b84bd080e333433785c70aa2333c1568689022a0eb4348868f156a3ecc4f18fa900b2101c1ff840d15d60b041e0800903e23934124861315760a7c05e815b190e1a941d48b85106e1e6c61289268783310457643ad8aa235ec0a7432f91ee250c62c8932822b171c2a8866f199e22a438586ff0aa2171c3378ccf055a3ecc4f183ad00e20f04080829f0a66056c11b832f06fa04521e0c5510b8e3ecc1e043ad8aa2171c7d983ad07832a4c62b8058875b171c2a8866f199e029c37986ff055a0eb417380c9012e041c08486a4875b029c156866f059604a423243a992fa251461f896911f2363c234437d868e0c3a14fc2ad020213520fec66f029e188c4b485c70aa207f44f1893b0b56075c313861306e207c407382e711de03047dd86c683fb2ddc3198d7e816b07f4337881f016907f6337868f0e161a5417388ef188a25a4170893b06e2184c56f86c6816b19bc347870b1a2e259c34a8c4512d20b8449d837112c202d4309860c816b19bc347870b1a2e259c34a82e1127628246228ddb05ce07441be8559101e02ac25280b5053d074647780c112d224ec1b88c0b105220dc5548cb30dd61dda05ac90512ce25a41b888ef018225841ee81fd080a0fac1be855903a200e42f886110156209405a437d91de03044b483710cde169c0eb82d90f3620dc5548cb306fa2aec4e582ab101d0df64b089670d4617cc05a41fd8c261b1c41b85f30fda1e6c2b0856703fa0b620e8c96112ce19a42ac859b0072195c2f980ab1f7e02d40e88eda853f25844b388d90852109c1f5863d0be6169413980b50cca19a42ac81f118e22b8a10ec31d04390a661be8f1f1141098e6c289db06250936289848b0a8d08d65548371181620da10ecd050bcd080e4c88f010d8d07be5f3893a83ab3c3402c4179839a016208ec60306ed033e3f487f1132e1de450c82d70406033c15d40f98e1a297a078c69d0d721adc1a58c4681bb0f5405cc479086d028640988350d960932042c3fd07ca109201bc059147a315a01ac04105d20ea401a82a51cfa23540f587f302e600dc042805304be094412e81c904c60f3407c815b070e0e343838711097203c405c8e0901421684206900c81430044280815f06c61094241863d01ba31fc3328953023a028206ec3630cbe3b644a980a199661b2441a8839145e1f8c75e8950810b010401a82a505d239f446a81eb006e05cc02c81d5010a3ee41fe83e5084a02840f783cd02b604cc07840a18c8e106a042c2e90142107a01bc05500ae124c0ea83ed152628e4212403585d2010401a8179010a17441d48bb101ba) (q (ReplayFast.packedGroup 6 0x1c1c16f835314420f341a882a31502311c394474182fe12fc2a7473989de26fa394c3530e4b1c2435f40cb8d76032c35c46e9922e141c0008922854f1adc66586b884fb09f412b82a6855b0aac156806a89d713ac35e40a7814e01aa28cc5190dd11c8e68382f08e3f0b846c9470f88fe038237bc2e10f451ba628d800885630ac403545738752172c50d89450ae6145449186d7063a1ba4376c2ef17d91ba64b482f512891b7676b849e8db711ec0ae80088daf12cc3858fa28b4712dc54c893512be381470685a28b5f178c2d746d385520c5a368c82910461e6c4fd86cd15891b2e36f86e1116a057c00446b3815e04dc251469f8bca1a7c4918953096e1bfc7d1469f8bca0b9437f8697096e0ea21ccc3170622055c1cc438f87220e3c004468d89ce1bd2345c3131e8a04ac02c40a9815201aa344c4db183519463888f76837f0fbc0df442583761094789464787fa0f8c210463b92f225ec4a08f35126118be2bc8577039a0fc402c4219816613c425141d58cc60b22037c387001101b603780e508ae11647a782dd00da07ac0de85cb054a0862036c06f01ca115c226806b0aae2eda035c06b00d9039616e8c9d1c7e0752037c6690cc60aac15685d1199e0f8c2e88663055a0aac3348ccf00de18bc2e882a50cc60ab41558669199e0b7471f83fd176e16943e6863301c918be3338a3480df11345db406d80de01b400440e5879a0544072460d902628bc354895c8087010c10d45fd9c5e0e1c1e445f78c4e189400445e7892e30d22ddc6fd177d16be3e38a108b47127c25183eb016601622cac93f0b6e23fa2c8c93900021a8c4a2892513da27ec4cb8f0287f312fc02083f88a1f12d4287456b9c1a06ba2b2c2e3008217740e5900b01ce262c5758663055a0f94667451d805a00bc16b42758d8a09d4364422585c21c3c34b411788aa1612067c457093d00a615483490d3a0c5c31c805300ae095427d8444802b127c25184570b51003614081931941002e15483490d3a1ae435d8a3d0c1e04ac77281c50c7100262b580cf1a4619ec40889fb00121fcc005800d0b4622c42d780cf1a4619ec00a8028807316e445e4015822e033c691801511c219ec4098a670b4622c41128ad30016003400480390fe6184c13985b10b7e22f43ec41e58bf60cdc35541258bf21aa208bc0cf1a460054470867b102227ec08b85a311621b1c309800b001a002401c87f304e6204c51785bf0249045e43e81e51a660cf40068dc3019e348c00a88e10cf6204c2d188b1001600241b181170aca198432f8595062208dc7d9851c8acb00544708009001600342d188b1044a00e42b285c91b0515960678d230cf6204c2d188b1001a002c00485510a3b2c2c3ec41178012002c00680cf1a460054470867b102628bc2d188b10072045c736812596121f6208bc5a31162002c006800900721fcc1398d3306c60dfc43e81e5067a370c0678d230cf620444fd865f0a3a264c1888d75022e31ac08580fb121204920f2c00d001600243e2837b001a002400580cf1a4619ec40889fb0b4622c401c86c70d92184c28187bd0aca210c32f81e48acb0034005866503c90cee15d82b70246092c19d40158b22033c6918009001a002c2b2887d0cf620444fd86c706f61f1434e8009001a002c51a80148b230024006800b0b4622c401c87f30b21159600487f3001600342d188b10aca20444fd85af80722ae42c8c6131cc5119e546861f08ce16422d1c0cf1a46089456985b70cee20644da852d1ca2089456980cf0a7a348a2cfc5b71465162e0f08819136a16dc2c5459d8b8a15442d54225844a15ae2968e50822f003400580091a66370c67c811700a60d1c5cf42258aca20444fd803310fa0dc4112803310fa0dc42b2881113f6002c006800900721fcc2e58be504e51596067867b1a451096127821a806710940198d750a5a394406787371a4510962968e510016003400480390fe6184c30a88b10b9609ca112c9dd116105be112816f0a610fe624b85e3085100ce2f182a507f239443f986fd0016003400480390066087c10d82dd092e109432e85751fc1156e15285e318c10fe636080cf1a46002c0068009007200cc3f9867b102227ec1fc855b0ba209cc3de86130d8a140c1528711092e30cc7a8865d08ae0fca2adc2a50e22125c2f1868a87f3002c00680090f7a06a400a40cf8016003400480390066147c6ba85df019e21f458184b71c7a109c72887bd13060fe4006800b001200cc544849d1b720fec3f245458bbe38e4337822e819f033c296c0011981033e2ef87f3001a002c00480330a5a033c69982e10e1a1a5c25b80148a5b178450b40cf8a5a033c11d8cc0819f2b4c005800d001200e401985330cde22c40f085df10d612dc213835f0fca0f743ec81b10b6a033c6934533896e03e2296cad3056a3944386800b001a00243e2837b160614b465e87e5135a1e6453487bd107a23847bd82b901320454701452d801a002400587c506f60ad432f866f146a22c447081e11ef60b4c3cc8a6911120ae47c88527813234b228fc4bd0a3d148e1af88728a3f177c57d450f89de128a220c61304e50636464870f1a8a0b8434b40918c062dc2014c81113f600a428786c4805320444cb89fb00520b5c25586c4805320444cb809113f6204c004800b001a1ec43d48029031a) (ReplayFast.packedGroup 6 0x3aa44934109821201aa053c0e7014e0b2a1cac49d1da63832158c6a300020a0477e42af855e0ac21b7c3e51fa50c5603680d4852702bc27384a2840316d45ce414b8b6a07843ba87990fea20d4100814b03be119c149426f84de0b4a148c3311779025604a886e84c7383424f84a31cee0fac2d44187896e3042021c0030002160437a8263062a010c30a85810dea061c0008fad11f22514584882f0e56168a021c5810dea098c2a285810dea098c0008faf1f5a000c18a81f70422186430b85f3061a22ac021808f11f225141b7882f02da0cc4031872b17761e241d381b305210c2e17989628533178411d84b30e161a5c11d84b30bc20bbc172829885e718544b44299822a3f0426d870b1a8a37ac34742118bc2056411d80031a9218541088963096604543858dfd01321a5c49f82e51e42352a108c1590c2a08ec1318211127d098e25b8dfc8423056430a823b073a14ac2f0822f07f623ca0c3c2e508be12ec0588df50cc63a2c57382cc82b308ec25b8026821f19a4604853a812f244c1b8892280872514491897d12d20cc417a40278476010c01386270c4a098a047c945124607444c7408b8d3e13645fd8e58804f010c2e7866f0d1e009c31e808b04221684214408b8b9e08ec021866f0d1e000c000802705d6023c31e86470c7e17dc31286ed0846184c2c285ab02b2069c14c866705e601ac045810f0816061c10d849d034a3cc404b88291c1602f43cd8a7512890bce0078e591e120fac20584251c1a2bc402c42998cd61a7c0358e59081639120d3c6a3034d05662e7823b008619bc34780030002009c175863d0c8e18fc2fb86ed0846184c2c2850302be05640c384c905322a546e3429983fa1b4479841878002127c2518e7708160264351821b034a061c5c28945124607445dd4187906e20ec3a1872b05760e6a047c5cf0cde2762021c23b004e0bac2c285cf0cde1bb402182990012098c2d385a503ae07ac10783fd00d6043c04784db0a2e1b72047c06b0002000c211808b080a195c2f88733061631ac4fa81fd011e3c2c7b984d51269023e0fe8eff1051022e035810f0002127c25288ad0116023c0c3866b0d4613241ca816085330ffc13982110517123421442638cca1614376800905320bca021c23b0b9e009c17585850dda000c000807503da021c6e486650cd214ec14c84230a4a0a6c200839504c60a2c2058042853304547e084db1a8a351a131c4a5013235141318f31105220bc3cd872b156e0e6c2f9829885e714ec2ac86690cca000c000866f004e0bac37684230b0a043c34f850302be33e41798573126908ee37a823b05de338a11dc6f50cde286c34986f5000208ec2188d41124d1b3600089528d3f004403990048d27145437a460f879a0f140a88d0c8b0b19bc6f045438e022d1229dc5570ab201aa27dc13304ba0b1c1ae42719d7629e41388391001111de18b8281046d0a1623b8c490c1e37420f9c28503e513a634789b70d2511de34e8e28882719c451b40038bbe000a06bc75901ad0ede02b805309f63d821abc75701ad000e00186ff0cbe1a3c25b80030d36251a0cdc07300e218c2001c3b70dfe066c71a84130d22000c54086bb06ae1a3c26182f0887f29f4482441380061bfc0cd86bb1846104a05bc66f0cda02da1dbc0030dfe066c35d8c23076e104e336866f19ee02de05b8946876f1bfc5e383b700062a0437f819b0d76373c71a81290c12104c4a34417812e01aa209c05109ae134c23b84370aae30aa1dbc6ff0d1e066c6e784b3128e26f428b86f50a2614ec18fc5f7159e0022159ce3d065d0a9e1fa813e850f0e341e4419f825636bc189819f046d066e001860b030b31244d1894681770dec033402585ca0b2a001c6ff0d6e1ae409b80250cda19bc05d800308aa01645058e2b04ba09640fe865d0caa201c30982871eca1264277849d1966066c34b802b082e18c4366821b00e220dc17881850f3629dc6dc428788aa02dc24b84fa81771bfc35b80bb042713dc27489468177009437f86b70d7204dc18d80590d06282c71582590cba125c05d419b84f218c205dc6ff0caa184c33681fd0cde084c05d84fb196612dc34b84a50056026436688370e861e6c0cd85450572239413eca911225066e6d589ab057223ea05dc66f0dfe3d94028402581761bfc35b86b9026e1a3c13e80590d06282c71582590cba195440385430c2612dc20682a700a2189c2d580250cd6066c159402583ae0004007802503e207f4281869f17221b3205dc6ff0d6e1ae409b86610d1e09f402c86831c56096432e8655100e150c25b80bb054e01442fb862720061d94012427d8dfe1a4409b80571fa213dc22883b7190a0f545bb835c84271bfc2e98603050e09f433086650d221adc35c813704b20edc02c845508a230c41098c8484fb180c2e986ff0aee045c32f827d0d1d045e08b86b684fb0a1c2e986030af215dc37f8b3d0cbe1a44109827d076e1afc24c8946850f180c2e986ff0cba0a1c57e85850cbe0c7c34742878c06174c37f865d0cc2199434786b70d723f4409b8059082609746184279850e09e432a427d863e09f42bc422d845a1dfc3d2843e8ebb1b8c1c680088eb705fc38883cc8eab17547d443bf8cae0efc32947538be6241a345c459009a1a2a1aac355188d1d2625f8ede86ab0d5467e435182fe)))) (q (q (ReplayFast.packedGroup 6 0x27ec3bc85030cea074436286130ca6008c0cc46198e220a9430c47798e2211c409d85f107721d4c70e8679103226d424b8779165235623bcc7110eca19067038dca8c33125c59c43b9892e0ee2238c13b0f510ee6152871116750c9e24787b0829317cc1dc413b829230f43b286a7027618647f741498d4e052431181d10c260dc43638835145e0c9c5838d30864f1a9c09d80b51fdd0526353813b1fde11c438587770e1a30f419381d102920fec3ac453b818e105a0a4c6a702763fbc29d84710e161ddc19381d10e1a30f42e3866f0dda168c3a982e7029234c229dc6a702763fbc238870b04760662295c4bb14e111c6353813b1fde14ec3b243278d4e04ec7f785c70cde17c437986530a561ddc13881df064e34c455a86410eb109c6379866f0d4209c423886ca8c831a9c09d8fef0b8e19bc1938d3113c6336c61e452b8d4e04ec2188fee827704ec29587770d4e19040e886230ce21ef43bc8f810f691de661e87770f7a3e0c3bc47bd8df21a8445a878f8a321b7a3bcc6f90be21954329828d091e32bc3e986a10d95190609d8c3d0c822e4c33d464193e204ec7f286c70c3a04ec61e8fe514aa17e426487748a5704ec61e86a70cf620444fd84691556074209dc6410eee1a9c295862303a2184c3bc867b027617e43538813102228bc4fd819913221b1436387d30a160d8c1bf87db0eea2d4469846418d4e17243bc852b0c46074433d81770e22184c2f8881113f6264436287d30a0617f42a5865d0546381c3b245fd82ee1c4432084950bf914ae2e485f10a561ddc3888d5c8a37146c3c7452b8ef217242f886a70a56074437d878f0ca6140c66c452b8d4e0664360852b0ef219ec40889fb0f7a0e1c3ed87de8ef31a9c3bc81988f7b1f4c1bd87770cf6204c4088a2f132e368c3ec47798be217240c480010ef21f4c35381d10ee232d23bcc5f10b9217dc3bc8385001212343de86d08ef300042f885c903121de43efcd310d4e07443bb87710e6e284c33d88131022206c51789970ae61f8c28e8cc318e91de635185f10b9206242fb82a9067a264c188810b0fbe01d470b848d0ef234523efc00901c20a741188ea30cae114402c47db8d4604444c947d994aa1b242fc850d0eea0cac3e9c5f3125911d623d8475099d1f1e2fb87f904e51f1635186c28f7b0ed432b47b18df63bc23d5c655100e18c2193c6a703320c9c15a852b0002046a3d4c5f312d50c9e3538469064e0742234c6a708d10c9e29587710bc20c9c2f888011692184c61e870d1bdd1e9e622811a8f4b2e3c55f43b987721d941d684b31bfa00fc38685f10bbe125c28f8a2308fa194a1f0c5b11b7a38721d6c67507c20bbc1d643e18ea61a9c7f7896b07c2078417682e71a621e940e8800112ad1e9649e8fe504dd0f863538fef075b1d9435384bb17da2a8c33681d1075a1c2c1d7886b0d2e16c45c643ad95462fb43368fad0d4e074425d877716ce20dc3cd83ad1bfa0f821d6c96b0ea607843d18b4d127908ee00086f5075a1bac11d877d8236077a0c4c7110bee06243be478f871a2f823bec5f700120a7432a477b8bee195a3bcc2a50cad1dde2f989608eeb17ec2f988648ee317cc74747658be6252a3acc5f311e11d5e3888e3f078e0f140be86ff8546016236ec5190dc91b462e4848d0ca51a7e37d862307122dba349c6710c4616fc3a886fb00f209e4678428782ee0a1a31fcb890a31187e1508b388b53181c1bb4527951a187c59f42c38b8a008a0efc92703be249429388e7058616a4488463d896628aa0efc1df0c3319bc299452783be1bb447e82c3122233ac492800312660a44790852712590b0e0ef8ba103be10c430c82e1124a239c49583fb0585186643f81de8b4f12cc67a453b896e29c20efc1df0b4d13562e989d883bf38f429d88fd03be1c34385892b03fa24d449781e109a9077e0ef861786be279a2f3c5271e4114ee29d82e512220bbc17588e7124a16a6001893304fe38f449a453b8a46077a183c55300d5077e0ef8e3d0b4d077e0018933126a169c0ef892b09661c2c18385e11bfa0ebc34b892511ce0b9413f8910860f077c495892f126a24b447e81e1060e14ec0fe8b908a77077c495870b0b4e24d4496892f060e14ec62643078bbe125c0f085b510a622ec43589a51ca60fd418382d683bf24b449a85a70bce23f40ef85a7126a179c47e84b70a0e000c499892f125a221c4148837155631343d182e112222c741008d730295077e49781e10b6a24d4283885311761e6c5c581df0c2e21ac49285a91c42030c342858e8c2f078472982d68bcf177c25b852b1bfa08bc49283fb11cd16a649781e1126a07f47dd8c4c8b4f1bd449445a585c22c022d1c4bb0d2916162f18c348ae727ec3e842c3858624d2235c46b04d630a22a2c2ad059d00ce15284970bc6156c32e86030c162a04579865102fa11fc68083c9051200ca29dc9290a063d42278cb271f4e267a264c37513c9119e60085cb0bce1462117c86b045d0a7e009829e87c30ebc2a2437d87f6257a102c01307c104360868dc6822713bc10240ab85520df2035c0ab00d5041e083806a82030404035410d821a01aa052c0a500d5028e051806a818f044c03540118022031a007c00f018d117e05784f11581109656c897c8817259c4a1816d11ed100679786ae874f2f74063439b92a2) (ReplayFast.packedGroup 6 0x136c1c082ef05ca0e546fe8945000625f4491833112d223e40b6802b0542178407689710182336c17a893510660d8c157866b1b0a031c0cb819d04362c2c01d8356872b0f8c6f684a487030004001808f096e37f44a28969054225f42f086950cc208bc47c80c119b605b449a8e051246296c1b18d8d1a8a12941f180c703760c0c11081d7007609465ab82d68057023c172802a81db0004266825101da115c4be42518002008c23a808e81db133400080ed011e1a3437a8a931c1a07241f78c3081db00044bd867b1026000428f8a2f0d4e000412886ad06362de4266897712f615542a986690cca015c02984830a020e5449180ed160e031c6c28317050225141b18fc5049e1eac69b83b107010e560e683950afd120e00084db12a5094600082510b9a248a128c4cb056a00042418953051e3bcc35182508997000415a86a7099a132c37a897b124625f458b89448b9b3ecc28fce0d12a5133600089530aa2132e2d48e0c890736ec38882a30c0e31da128ce0d09ce3bb4303833f139e0fa47078251018e0abc18b428f9c1a139c14744758bb6008a22bc0011b9910f63518bfd1d590f3e3518111135d0e0681c890e84d31cec07084ce84631a8c26d81111e9905e605284a481db0f3c49a409384ba04cc02c408f811e1764049892312a612dc1f785230702376c549842b1862124c0bc409381da251404981d1896e254a076c08f0752000c2f3897c811f243c4b880ed1246023c4bb85b504622514001897d12e20744134423192a612dc07689230127177c3868fa2811f03b44918231128a000c4be890f12e206c4049808e846319bc299895281db08c433785cd13c608c45d080ed07e602d435a43e1902a0ab2118c0ed07c208c433182a90852000c21e4429898610661738c10846308c44af82d985ce1bd42b580b115421e12118c3e1128a243c4bb81e101da25a401f88f902da03041f986f5096e000c21e84190906124c2468c7104620d8c16c879f0fc614da118c6a306220c4c13182310222002220cc5df0d461bd425b87311be210a41f580751d7e11d423e8c711fc60e6420c8e0c87e723e44a2837d12d10f86170819912a50b3605882cc879f1b3c49140ed8bbe12f407482251246177c36b895281d3177c3858497099603a402b8457190903a626580e907c212f42ef870b0d2e125c2668d610a8e03b40ba817b1962147c00483cf159a2a4c1f944cd81d212f42ef870b07c2125c00184c119ea1bd427f817b099918c602b84591909132e595870b092e12f42ef869707c21cc4076854d08f603a42608cf50dea14a403886311c9903a61f084bd0bbe1c2c34b849709961294074873089971c2c2ef85a707c212f434b84970982132c28f80e901da0454266c54d099a01d40388528899b39341e9863089971e4c03a847d1c990f8624b870b0bbe12f401f851f08560f3c1f084cb07e6169c26644cb8e16177c25e84d509963f5a35ac001000625f22acc4b71cbd126e17685a2890f155c2ac806a88ef1a8432643018b823322168c6a108ed0b3615881cd1482129416583e905590ac6166848705a108ce283849a83ab1a8c4e5402583aa009441b41d580022e544a240258002251437a893f0f361f540128fc11276141c1808f4b1c1a23a40608c9b046638c417285e5038e38140ea892504b2325c61b42339f1223fa012c7ed127e00044a286f507ba08cc24e84db09ca24ec4a1850707de0f8c49e82ad172a20d451786ad0636009416788ff034a349a119c93f0dea2d8c3cd8001128a23a425b83e3094601ac1198d3f124908ce35182a900020fac638823302160ac41894233855231c402c878b1c6e08cc47488ff05820304795463f99be15ec2bb81910c662f8a243c669090e0ab2275cc4906b213aa183c555060d13ae27c8c49147a073427582cf0cd20ab41f4857c89d731240e684f9147a127431f44458d3a0a1415484451892139435a81cd09d60b3c31fc57d1f3e0c1a222c60308890c6635183188b1f146443b800884fb163c48f891713de2394000827d1245163e178858f10fe24522c7c58f0dea245a2c7c8fb123a078401f82f111ca244c291891b0b6a12dc608866d1246025c06083fb05b224643ce89b50c7e163a3bbc57b0afe19942aa85531526181c1a0810708ed1dc612a830e8ecb20a441b87d118e91d6653388bc8c7f0fd428f45f38e1612cc34b43ad8d4e04ec2388fef0c7e1d642f983ac8ea71a8c73b463f8d4e11c47f787651c7a1204385877700ee30f41fd81d089031a9c2388fef1c7a07440668077187a04ec2f8848107f61dda240c5df092e12f432e8697198a1332238c6a708e21202242c3750f2d11c633d881113f601dc61e8b1f08e111a61ba8fc888ab37ec35643e180aa125422a8d7681f703ec7e0407787c234c435380771fde1d940a48471027621ac71e84b70eb207446fe87530182078416b87990f36080441b8fad0d890f863b286a700ee3fbc1708199896e1e8a0a4c6a700ee3fbc0cc81490eed052e0d882010295066635384690a0e074203bc4690d4e07440cc877708e204ec55e85f90ee20f8433b88191022206c52c89b513f61f8c090848504ea2d9c66187751d5e01dc2ff8b830a690f860cc86a708d207443bb8471027616cc7d68736833317c43bc84970c7e17c409d8711092e0f8435386791022)) (q (ReplayFast.packedGroup 6 0x45c584862304f2236a08bc6a101e2386418d8c9f132a07d418886630552216408b43e591be1a84023804900b6017402f80450042219407881d70df61a7c1c488691d0a184c1f286e08b9b03c40eb88bb19ae0c3208bc8b7022e236a13cc0f103ae19c413c85c186c60b4a13cc6e10dde081a010c037116601fc46185cd117e09e42f886030c0a2a4c46d8021002e0cc445d88b7039602cc76d42798b9a22fc10380371166175c07881d700fe01f42e088df04f20d8c2f383a48b83173433f88be84f31be413c86dd0a32188c1c085c103e9173601b88b3040e1c442e68207118600dc45985d70bfa181c5498e0702fa0f2a345c813102228bc4fd86ab161a1b1a2fec711006e22cc15280f103ae37bc403865d0c2623342fe8f43117519fe07881d70a8a0dc42f3ceff0f6d173614388de8b8306442bc458f891e00222c4c4ed1abd151603f807d06e20e921dcc4eb094e0fc41f486830a8903c60788207840e232a128c5c111bd03c601b88b30b12234c078858f11be0ee430985c104a222fa2e0c371143a358a1dcc037116603c42c488d30b1e237c70b855b117e0dc41dc458f892e174437c82490c4630d4332878e850f178c24b8c350a32156c30c82a50c5200240bb8287009a152a2c4c251117e0c341b88d6316421eca28fc6a10df21ef445a86290b1d094633d881b14c200dc4598251054a1622280c61513e2264223ac5dd03960b243348ad1055903c618680f10cea1b0433940338c3200cc3048a0a81e303c445d867111be0dec23a851f117d11d607888bb006e22cc33888df17be20dc4c88abf08e903c607883630a3e22fc1c488df0a3e22fc33d89fd0a01162617488d081e303c41f2451f9b3e358a280c0371166081c36384759196184c2ad43e58cea19cc360830c81e303c470b83b9806e22cc2e8807f00fa19ec40d881d14c21cac28f83a5115e00d445f43558cf2295c6b140f194da29ac18687e300fa020407888cb03a614d2078c371117e00dc45980f111b619ec4098a2f06aa0c6c1dc86aa86ab0dc445f871106e222fc01b88b304a20ba46ab425180f601f464888ae81e3197c3318709068603c434586ba840f294c0e9c5070619052638882a51026204451789fb0d8e1b141b18757078a0c6c3558149028f175c54140d3988e05f45408728811302c404481c71c9100e61aa8db6806f00e446b805b00ba011c02f8045009200dc43485b70cf22064393805b00ba011c02f8045009200dc434803911ae16dc06940398072170208bc3311c3100e601c88bf00b60174023805f008a012401b886900f601f443588af0182078412840d98dea251a01cc039116e036470c8d6306360c8c1b188bb05520dc446f866d09821bcc35086e30dc20e7c38740d9873a07dc3dc87e301d23d5c46540d380fe01ec069403986622cbc70c403788ea22dc0a388bf006e235c00188db0662140470c80d90f6e0694646403788ea22dc0a388bf007200dc2e6875111b617c4280403788ea22dc0a388bf034a00dc46d833114de386201bc47503ee00dc0ca81cf04ba00e42df866919be15d4333811716d21c1410388de807311d445b8037008e017c024805d008a016c0fb8038828f11d445b8037008e017c024805d008a016c0fb858911ae051c01cc8650072236c2e6819503a5051e23a88b70b12235c01b86630cd207dc2df85e7032a337c0e7857507ca095c15788bb0d26360c46f8405028e1c4432e45e788ea22dc01b85cd15d6236c1f282af1a5222ea2c4c0370cc614cc461451f80f601f46484475806e07dc2e483e0806f162428f88d7006e0694023804900b6017402f804508ea219228fc04900b6017402f80450b1210c400188cb11b61dd428f45898b12235c2ac88c28b13230c1868e5f0962081e465850714a500de01b88b70b12235c2f388db007219fc4674039836216e401c8a7b040d19fe2c488d70bce236c5e287508bcf00dc45b858911ae1736023805f00920174022805b0ec221940d884758b7211d22c4c5890b83000c46d458981b210c4465851f9a9e3d5a280c3310043008470c40d980be017402d8049008a17c43ba85510b8215e201bc03711ae036401b84cd8006235a06cc0b511b500de023804900b6017402f804501b2219401b81fb1036298404c807b00fa133206cc037013201ec03e85510b7e19ec40d8a61139e036405688ae899b036445780b1118500de26688db1b6a0b3c45f831b06b20d6c70c87b714b207ec33f88cf0b62154401b44cd859e0c6c5e085f10ea20eb2265ca310ced120e46588df0a0e3c6a23ac67913e6081a22bc97d1a9216221f9c2ad01c90bf616f875a84d30b7454b421d9c1a09a2047c0591c0e2972015c02b12a500ee3808690805700ec259808f0e161784347802b0d2d00ee4a9808f0bc200ec376822e83a3129435982fc8077023c0e88dfd128a000c4be896911f200ec1728a2707e6197c66d82631e8e24d201dc969011e07446fe894511f205b449183f30076127c25180991a8a087461f8e7687e7023c0e88dfd07e50c0633785511fe20c042bd85f1034a2eea1e5c4b11b6d0ec676a857e87571b8436f838b0a310e0633086650dc50d5e4eb8c2685eb172c6f7419d8002224a0cbc29d0e2205fc3ad83cb009a0eaa076c05700a613fa01dc6cd0002023c076815909ce12dc000808f1c1a) (q (ReplayFast.packedGroup 6 0x7463c580b103a22d8a100c2010f31066600a89470332000c00a895d029619b4015866f12b20e7465984b706be255c4358dfd11da240c01681e11cf235ca0ccc015122e0b840cc80b6849b060c0a1423985da2c020a5c0150296251a112c12101e9052e1af814b046612cc07485df044908ce2f082e50be5052e076866d002a00ac0a58003122e281c60a895c829712cc00a866f12ae256449c891710d637f4503890303c2052a117c5031b95052e1008a42802f005c65d402d805a052a10bc02d002e1d92103c017005a11aa0f9c017005a13c20d6c017005a06b20f3c02d03cd074e00b833a8353005c16d4165805a05920cec017005a0cd200dc02d002e006a0cbc0170d0906360168718830700b438e4179805a26720b7c02d002e26220a1c02d002e1d12090c017005a30a208bc02d002e1c82031c02d002e018a08ac0170e79012e00b804a81f7005c38d40f5802e1cd2053c017005a31d2021c0171365005633786f50cbe198c3308043014e04547e084b31cee34f407a801504c2097c12a83111f820a640f9830307c6031a07ac66f0dea197c0218fc1014e39dc259811501f6063414c80e8804b03dc01240f187f62392021c66f0dea12dc07a86f70cc619bc07a86f506be03c41d684b70cbe098c336802b022e0b947028f0d06361abc41189fb172a080c0218e9c81eb19bc37a835f01e2177c336802b01ea08bc4358117875a1aa441189fb172a3a742838fd881eb177c33786f5096e197c131805300ae19b433180f505461c346fe803f0236077c71783cf03060a54004848d0942196a07ac66f0dea0d7c07883ad0bbe12dc336802b0d5220a441187ed13f62e542818e9d1d1e03d425283dd0ac216d407b83710d8e10fc021c04305e503de119893a81eb197c1318053072a351426984d90d86105424e846d084103c62ef80030cde1bd425b835f0cda00ac33189751d3e25bc6a486c5106a03c44908201121a08bc6fe842281e30b6437b842281db0ebc43580e881af11fc29440a789b61bd204fce1d0dcd02062c8894080ff0d246c380ca80f73c5c4bb405f8bc61082023c4710dcd00e601c805f065d00e603e8039097215ac1a78046807300e4066895300fe19ec40d87e3102229641ce89fb129225442b9850700f501fe41e807d80be251a03dc02d04ea04840b7405f897202c40238e3f07d6129202ec4b9008d00e638882df00f600e403e84910102017402f874108b212fc0bf8e7f0a9a01fc1df842107a61b6c29480f5057e0b1c11c819b07fa166c2d081a3014501fe01c807d09221d04276817f097e153428185b10b9201fa040c2df00be00e403e849102fe12fc2a685030e821164276833d078e0e1c004847f0da2194c2d8807f98ca254a03ec4bf1c7e011c03d817f05be125c6db805d01da0aa4720407b857a0b7c28985170012017e25f817f092e065c6db4047808e3b0201cc4bf0071017625f817f0e2236dc6b48197078e1464759815f0a51011e15680b1179900e60bf82df0e1200e2018cd010a9900be15680a6805b147401689ef114500b6017802d008e225c16b879f0e8e00b401884af0a0e0172023c0470862227a02ec19d1155016e16e84750bae072c71f860518e5011e0238892809334740e48c48808f01244478047114600bc01881a91886226a023c0470b02012437a81150132136c00188a700b63cb44648883111614745148b9680b71c2c37a84db022a12cc24b8d61049a04b45118d7680930004455802f006201243eb89b50b25012600088ab112e141c0168031095d011e02385df1145011e2d8802f0062175410b889a808b02c404f808900820b8c0ba82ad08e603da01dc5550aa605e201bc5c90ce20f04576866504f6104a019c6e912310086001895a802f00dc459801711ae008446386f5007612cc2f2803280770084186805b00ba011c02f8045009221a403e80811196074c1bc4033802e235c26088df006e22cc6fe85f3117e0b9445b8033002e1332010c0371166005c46b80210a2a22da010c30d0d8200dc459801711ae173c337807b00fa008445f88c30dda18f445784830182035c3f04021861a0084019c8db00fa0dc45978e54804300dc459801711ae00842e7866f028622fc01d88cb061a01f404081d30a6a1f9c395854480430c3401b88b3002e235c03f807d05de0bac45788bf06e20e944d887b6802f081c023804900b6017402f80450042219408b85b311a600dc459803311b6005c45f82a50e220a1c2ad861911be184c2fb85f102ee1a2c33d40178066236c023804900b6017402f80450042219408b84970b66234c2d8807f04a219fc46f86f901e2194c45d85f1002d03c6338851e8067374c023804900b6017402f80450042219408b8705006e22cc01988bf0b66234c07881d71176119c61d88df0f361edc2a24251808e012402d805d00be01140108865022e16cc46986130c46094208bc0470092016c02e805f008a008443286791026204451789970b9a045c34e8b0911b5045e07881d70cf220444cb85c1006e22cc33c8117103a1cac2a288bf054a20444cb85cd04f2236c383834314ca0f2213cc0470092016c02e805f008a00845f5886483eb1c441e4865b02ee163a08bc0470092016c02e805f008a00844328679102620444cb85cd103a1cac51788df0d420f9445f835506c6) (ReplayFast.packedGroup 6 0x1b0411d8cb2834f0ea40d0c25101c7038c0d086f31965038e07b80b7000200ac07181df05b2069c05a803315361e6441a8b4d1322075c3098e690421069e00082d90bc2038c0ef802b0dea0b3414c803315361e640d3429985b20a6437a42d981c6077c00080f700560dac179811b016a3a740f086151695038e07b800100561bac35182d91d3a171c05a803301c60c040ac40e3806606842e3802b01ee02dc17983031fe2038a181c2911d1d0b66000802b01ee0dc405b86eb002a1a8c4ee883516163a3c2e98d1105b208c4154864d0192154c183853a85b303dc05b8033061a21142d182ef05e506862ef80f7016e140c16c82f3061232cc0d0869106320c0c05a87228633077c1918f33145a1e620d0c0b703410c262ef80b7061200cc34780b5096e1bd2184c0f7000200ac1b882d905e6177c05b82b5108a0c244ee8e9d0d2214ac178430980021bac3be42d986120b6411d430d906e1e6c0d3c2ed034d0c2605b850319660c240d081de861302dc5bb85df05f61a4417782ed1232111c54d879886070bb44b142f3920a0bb628382b30055068635086e30dbe0e4431481a085d716dc2c5867c80770fbc01d837685170ffc14542e58eb2204a122c333048a2f02010c0211c7a251a161cc0f12b1094605b85328043251c05b85330cea00844ae82e5122e24e4128895705860a4448142e5927200ac33a802112ba02d44ac82c3120609443fb895685b7177c4f142d9816e2f1a161c0b7128e2f1c1618917128e000c2f0870d0de61c2c4ae8939005625541988b07105e1cac16688ed028a1ff2166c0b705de168a161c947053302dc7184279816e38e2128c27904a21c3449c425184f20944379802a84a309e41ce800312ba09443858955028a29f441a8a2f016e2c1c5568916847b176425b823c84a309e438588ed073a1b0412842798c2e251a134c2a91b6101c603a807101c103ce0ba8c1d01e5098e505872484af140c2688cb2847b0fbc213842b08de0f5c700423189760b9c16640498bba13e451e804883df01ac251406980ea19ac034839681e303c448941a791de03040f741a1816e03840048df91d75066e27b860907d6116a0c5c50315c22ccc4ad415d81620b8c0e582b0804f0fc4013410d816e12cc26a40eb816e1a3c3858c450845014e029818b04ae273a071c551016e18fa06dc04d094d028e624825d00ef175468e402d8aa6155405140278c0a15fa011c1bd04d10056351800100e204441188023021a004c0168015055233e40af8c1b1e76136427284e307b23edc33580b1016e108c1d6809f12f625040cc8c18802b043400981110d460054272873b183610f421982bf1c56182c35e4015805a043400980230462044403886a3000201dc00a80270a06057c67c866901b620d4517813b07c6019206dc001005600545ca86c5042207c42e38a1e804f1a8c088807700020054016823100460434009807309b210544d083d900ca12dc000813b104627ec1d6802b094a026401380f7155629fa013c001005600545ca80270b8e360a032c02b1d3e2484211842512de1b2425d8837094a1d0c04c82bb00ca3ad203bc001005a08c40118077013e022e74f808a813f2c4409d408b884a29244be407792f606644bc8fef1cce356c645402d821a004c011823102221a8c00083870fb600b460d84e500ee058c0b9808b096e027c09d8829105a29643f1867b12ca0664298409f92f23a7c539896680ef0e1c3518111005a306c27189e91e76093c03984d913420cfc086801300e233e4331866902c20f0c1d380e301b61292016c3870fb6043400981110d46054c016873b087a10cc253849f057e38bc4f48053049e37b407583c2805b0004351810d00260e1c088807119f2198c33487db0046139470684e709c6131c11e833f13d209541278077005a01a4602839480ef12641ed8bb7081e10340cd8656805b054c1e1815d0a0600b42e48dc4805b00b41768394805b00041ce83951586068403b809f12f625b44b9891f005a242a0d0c9791baa3a5a09dc3ad0d510436157811100e61a8c0d3815f063204340d0813b002a19aa09dc6a3055e01cc0d3815f1a721cec21b805502220c6408681a11cee0e7c28184a7093e19ac13180010636008c11881110fb6209c0588673084604ec3558829104629644fd867b12f6399c3644263897214e2011c11100e61a8c131802304f20abc14c8d8506321984706873b086e043422681931e2109e61f485530026098c011811100e21a8c67c82a904f20afc79d42798d463bb41618278857f004c03886a31c1a08dc39d84a71b3610cc71581331c5e0d82131c11100e21a8c00a8d1104c6383479d873b02be1d4c25382990866016411b81331b350a66688810c84c70444351826307d20abc7588d8484c71a8c00a8d110222098c6c2866905523bb42ed8279861215f4130877084c7057c2ec826280471a8c088815f1e7609e4131802302be1a8c0888f3b206e09e63518eb084c701cc7768553034d07462fd85f901e90666749814b8002256a05bc003016e00544ae40b7829600544aa8199002a24e4336802b155620d451780b703a20054583891683a3098c25d80030296005433181d084c700544a3814b0cda066400a8251029619b40cc8003084600ac47488ef155620d4517835f095909464aa837d1271))))) (q (q (q (ReplayFast.packedGroup 6 0x256c09586130d8a1b1c4c8850306c624a419e8157120603242db810712b218dc55785f682af0a9416e83c4820f16c419e82a90e22002c353802112b6240c2db85b912b2255c01c84970bee1544542803f02ee1d542bc8fb3010a152c27f81c5020e0132064c12b0042256c00586790192055c48140c985ba03220abc02112b619e440c89b50256184c36285030e22125c0ab81770a9a12c44a341578bee0b0a095c157092e00844ad800b02560524768415b863638fc35584950be23b420abc02112b604ac33c8811092e0a944818997103226d438881570ca617242ea89590f22255a0abc02112b6002c0a4c5f10dcd04ae010895b02560a9448185b70b7225644ab813d801e251a095c5b118c1040e33886fd0b76300c1d5862d0011034e16e821080172574069800b12ae0d4c57b83510cce23b416482dd12062bdc6f38dd312520084081895a824f049c40840d392ba002c4ab802112b62bdc1a88dd31bce23b449480d31206040e0818127932e34fa081c81103f5034e1a98d6f038e034a005c709108e199c6f3800b039a311c30187288017002c1a9802112b60b2416f810313d9047e02d89028207265c18640dd87ce07ba06dc17f096a162471f805c8193184c0a440bd83960c242b240ab863a20dc41a883b0e8629643b3872b164a0ae433c82ff170e0e8c12083a103fe047c132813d0e2d02a60108cbe814300844ad831d056a0d941ce867b1026204440e8a69132e1cac5928c3b074206940eb81f9051a16bc4814081804219e44ad40798d82003c1d4404d861e0c4c32f80da801f003c1f78bdb0b86154470084b9096e39cc57581a5150a17c43018a93009a01e405586630ce203240548cb3017a0c4c050808101b902f6095812718a102a606485c30aa22a1430180ab0ce239cc70084b70cc601e40078a93009a0fbc5ed81bf09722bac81b85f1051e405462885030a4a02a4096823707fa263415f80a101ba02f41608187054a0f24105863304e5037647b897d01820d5a064c5c30aa22a1430180ab0ce2198c03c8a93118a003c0df83ef17b6380425c84b71ce640dc57585f106c6032462880a907fa2edc06e87c70872057c80a40dd9d6637740ab40c989ce32cc3068b37017b1aa441488230f3627ec3648ac4815701e42e18551150a380425b83ef0c06231473990370be203241ff80dd043a256c306867a80f3170c2a88a85001e2a4c0268e01096e0fbc5ed8603118a06fc25c90370be2199c32f80db118202ac03c80c907fa02a40808c51082e139c05e8c7b02b61a94311833317c2075c16b87990f4228bc40e8401166d032600785c307de2bac2a88a85029e167431a820c80f3197c33386a300f22edc0548107082e056c18740ab8bee38b203cc47908710136099804d18a1003e2e185511c0212e425b8e7307de2bac54285f10c06231454980ab038a064c0c88195001e0bdc1248e170192055c32f86a300f22d1c2908103061e04bc0b0415782ae129c0268d8682af35140498316826f140c65986a31c1a4052064c11b1de63c9405040ab8b8615445428a930c06380425c84b71ce617c41f78cdf07c202cc74184a7009a04ac16582f9063202ac32f8d8112b62f7c41486a911ee03044b3897d01da24ca055c5c30aa239cc70084b709720fbc66f83e1150a2a4c05984a7009a0b2c17c831902563a0c301903701b60a7c33584170d4a03241c380aa81b7112c11b40a1926224d4488893311ce24ac42982e681032dcc48f885d126101e65c085510b86270c0a8815700f20d8c30985ab07fa148c1f78aeb034a2a142f8866b1ce6380436c84b90822180c4628a930c6618dc06e821f01b604dc2538257012602841e68a2f0102108c4c7827c826f04dc307808108462eec13e40db81ce01ac06d8d8a837f15540df421b8082086c47181eb001202940794335854a0f145108def02a217da199c67100f108f601f823c865f2a4c01d42cd8bc20b3218cc6710c4601e473281f100e22f8201dc4b9007501fe6768f9c80530d2415480cb00fe3b94095819300510c364768d3f12510c260168e6e86070eb44c7430180c61e220cdc49709621c14277854f02263d84251817d1bda016421d819a85e7125c2588b890a3219042a682a302ee0c9c00442f18baa0fbc258849705da10ac0e4803e85db12c4703898085cf19ec409881b17821cdc51786d50fc60cdc30e861b024a059216cc9d1188d0a4e152872c830f0f0c32483c6817f0a4c49b8e3d127e00ac49d82ed016e061c15a80bf11fe0bc45258937096e24fc41b88350f362e2c5178791127a2de401d40bf90ae02dc71c88e901820b6441b879b0faa02fc16b901700850b661768a4a855702dc3858a24852703a406c84b3056a0ebc149429986e209ba149c0b70e1613a211dc835046b28bc09d421188ea2f6c1f68e3e8403334449d40eb800601964a88065016e12dc29985df01d503e623181210c4103b63d28c2480cb02dc71c85df016e168c173892101da12ec11d849b084a24344b7806512ea08044d54065816e168c17384bb047625f4076868f09361c2c08d8933128625743518e9f152a019411a8205017a0abc052853a81db25442ac80f9098603b44ae805105262a4c01d40f98532084405b80f8853308ec05b8423097a135211dc773042312dc4a841a785562fc20d0c1a1034e) (ReplayFast.packedGroup 6 0xc1c03e86ad06362f2a040c3070ae2273203ec4b91a3501860148147122d010e4a3804312ba008460b895a8087257c0148e61122d00a6014895d000e24e4050883312be001c49c80a11252389c4a340298042256c33d800712722f244094017834a01da003c02112b600a448b801712b2001c4ae807d0cf6204c54d804312be20cc09a40438042256c33d8811132e27ec6d1800b12aa0084003895d12b619ec4098a2f0052245c5a8885f024a079402587cf01f6206c3f1881113f6010c030850d1a41010e021850b02dd01f603e895f002e25640148917000e2574010895b0cf6204c54d869f125101f600586c10a41010e4098811145e27ec05386c4800f010c00b89590016148434c86f1000e0d8c20940078042256c00580430a4219ec408899710be0b5416980c3000e07740ec807d071a038422e824c80fb002c00b89590086148437886990825001e00b89590016010c2908029122e00844ad867b1022265c16a8a0705a6204c3b38a690ce21bc434c885f12060ba403e86e10e1e05cc062831b0686001c494822903cd01f600b895900161484010895b0cf620444cb82d303ae0e3470a80e08087005c4ac807d12be0204010895b001619ec40889fb196a24a434e86c906c628d402140818016005c4ac8503196601f634c86f11b7e19c453c875c80870edc38383430d3a032c3ee8a6507a2067a00bc947002e2574021869d1469010e4a389290042256c02189570b66005c4ae8081102227ec51a83251bcd010e4a3801712ba28d4332811c802f0084005895b0052245c1ce895510be19ec4098811103628bc4cb8a610fc62d44021807d019a1aa435685310a5e0cdc0828443002d010e28285090956010c16b407d954a265c005895510be23b40c989ad202e078401ec1e3008605e401e8d2a8053045408f802112b6002c4aa813d0e0e00a4494807d140e19ec076881112be379c4cb8d99082504f608a811f027a00844ad809f12b9057e11a8812822b00844ad81150cee204c517815f027625720afc02112b6002c33b881113f625540148929157e051e4af8e61128d0456010895b0016255408a895d028e24a40af8ac9157d057e6f384fc828f04544ae800b005104562ae802112b60ad442f808110262064517815f02ce07dc16e8a3b039624a41958147022a1db40dc81870456251c0c782b103c60c1c18a8958830f0cac0a3817901e9059e010895b010220444cb89030072281c4a382d7001e07844ac416382f21daa0afc5f90dcd051e2fd8329178100a6383869d0fba28d4014411f8042256c4ac85b30b6e047c4ab4131813202c47bf88ec808b002c4aa8021149e256a005c947001624e402289590262257c59180a88263051c089895d0042125c258895b0df2372c320854d026218ac314852d02a205d41c088ed0b52120442a89568263051c37c854d02c6002c49c86e506c6054422a813106460cc44948917055202c47df8b350cb101162e48947028e125c089895d02be01144af86f90c46194c320825b0cb5057e0a38947022625740078957075a00844ad89030c1a07ea022c00b127212c4054881114b2265c4378917008a2a44476415b9cb607ba0a3c14712be002c49c8503141e02a20a3c02112b61be428c84970b0a00dc481895903c216dc0548819102226d478341038caa14fc32b40d7892e175432d406786621da4137400b80ce002c08180d712b9040e31a86370e2218245408a0b09ea05f41e4854b0512057c23f800881af040c005c6191206002c08389468017035c005895d092e1c440408813145e251c70382a30d5219742ea83ac81af1c44033894705e60f2c6e5817701ad002e00584970e22051c3a0819b128d051e010895b0c32240c24b8711188e0a8c32e85b10b92256433b816700cd0326152814680cf032438880670257125c2ea865280cf019c4ae81038be2261c05440c992ae0324033895d0016245c2ad890305ca00840fd895a819300844ad85b90ab6240a033c06712ae180c2ea8ce680cf019c06487110256056c08185410c960f220adc12b0e22019c010895b0016245c16c86bf0be22a040be83c9054a3674481412b8e2200844ad800b122e0c6c50584950c120efc32c85b1054a240c0d8879481931c440648a0b09e61254304854b077a1962064c7110192040c540864b0b0d040e24a871119ce098c327841c81931c4416c86bf0ca22a02033c4970e2200844ad806712ba0324768865b0be216c437340678256257c06483630042256c38484971da2196c16c8603150216c44ab86510a06040c33e89031022172c4fd806712b101be1c2806e825703241c4838d07161464494800902561a6437e848f064e196c16c856906d104ae37e802112b6002c48b895d1536204c2458bc30cb5032624b80c8820700846a8895a8193032413d85190a060d8c4af86c913fa02a2064c2a307660ed42a58e07128d002e388800b0042256c064895f0256240c08189590b6e078433c88131032204451789b5132e17040c385190c560a740ad82fd0327281c16b418798c61b92081c7110192257c311851b020619940c3829d1c221b720c3c0c912be146c0c386230e222c620c3c711091e12540048e3f1f360e2c14e8f2882571c44064828712bd0326010895b13e20322083c02112b616dc2dc8959001e255a064c7110042)) (q (ReplayFast.packedGroup 6 0x1942f8800d007602da006c6c10d4e17e42fd80fd00ca03a42f8809b001e000c07c831b021a0aa41f7837700ee375c3328553018e003207cc00f00fa0384074816d0f76038407480e306ea0dcc356882d0fc603e204dc0e102da038c05f80ff175e11540b5850d0a160dcc04d822481f305b40ce80f90a6d067641a8839145e1f8c0ce8530846f277411ac00f00f908ce18d83310d62032a118c1cb153a02042bf422b85960b24046800c845301942f8803a843b012c4048600801b0034369421386e20382108c48500361b1a107c19b0d721adc1098a0a81fb157408380c501fa066c51a40fd8aba041c062811f0be208440cd81dd0d7a03f404c802901c201141b5831b01d229f441b883b0e861cac10780b10439083e18d820f01c104a61008b53000d045662e89a11e8207fa07ec02901c2066c0ee86bd0636129c2518115008a0dac07e4115833631742248f0903fe1f2c6568129185d03f60ee819b000e045407e8c530d9108460cd81dd0d7a0c6c7158211043f086c05b421d857202fa10dc4b914b9084607081050421085e67c807180e207fa108c0e919aa00a2107cc59016d06ee37c86dc82cf001474040a38146059c19740a385e20bb430380768123180c5e880a3012103ce1fc83ff0082125c32382a10436097c0dd8657014a03cc2fb420d83362bda105c17b036e15220cbc5cb032d081634e8284800f135c0034201899e001a0ffc4d3000d031e06380068213042400341f9886a001a0f7c4e3000d077e27380068217042c00341118222001a0eec4e5000d0766219800683ab145c00341b98a26001a0dbc4e1000d06b626f800683431374003419f89b6001a0cdc69b000d06663518006832f0b7419a41958b920a7a0c9d0070195023e258808e82ab175c0aa402189d600820c7c4510c61062e1a48444803b00740d640358ba200d20c3c0571f6d05ce2e4828a82cf12e422f41638b860dba042c5c30109056602b8294817b0b8c05e414b8c460cca0a3ca1301c503562a880d4828b3754065413d89a2001a09ac4d9000d04c601d83ef097222b454940038006343a03fc00300fd047e001814a823b000c0cc41158006062a086c0030c75037e00180de820f000c7f741058006399a07fc0031ab503c60018e2281db000c17c40eb8006242a074c00312c9038e001886c81c3000c4a040d980061312067c0030e25032e0018978818b000c4a740bf8006247a05bc00311e902d6001867280fb000c4b94065800625b2028c00312f225b46ad89848057000c4bc89c512d9005633d802880070acc02880d900fa01942188051005600540ef800312922afc41a8a9b122a0b84227407d800600540ef85430e061c7c08d405184a2000e03e80b5196e000c0328051002a077c05b8915126e2a6c42e87990f6a033c61d8caf05de07e448040b79c7a02d600a81df00a202fc08d80bf0056000c032801503be014405a8915126e2a6c41a80e319a102d603e86ed0056000c05b806480fb000c03280d900fa00ac05a82cd016f014406280bf002a077c0d08d0901e102d605f807d00a2032a03ece3d01b1014605b8429000e02d405f80b700a2000c71880651c7a02fc0d0802b002a07f4748807c819f02fc00a81df1e320e6a05ac0030169031600080bf018a033400a81df0056000c03281a1040220dc3cd8446819700543be40c5800602fc47780cb018a258c5d08949097600540ef85c70f4d032e05f827911dd031605f80650b020054062879901fd031605f88ef129212ec00a81df016e2a6c20c8918817f03a425e82aa80fb00540ef86810ec63092034c1d90499009641b821716cd00561ea8251004a01a400a80bf01d50096062802500d201f449b82331225031601280e900fb0094260802b002a02dc11c85a5123a2454259863d1bfa16c447d81e117de140c0038d551a8a1a22012c0b7004a01f4299891480fb02dc16d402580d200544898025000d01a61ea800300ca01f40d080690aba0eb471e8c19005501f61ce84b300f901a633a8069018700a4000c001000d01a60758371073a01a441b883b0e861e6c39580c307aa0314065884505a627ac3af824100ce078c0b181b681970eb42f8839d021a246401d80f0818b030c1ea83ad002a02dc1188e310479030e1ce8371156601a636080150d8e3bbc5ca8fad021a068200ac00707aa031406580150b8e02dc0348557040a1f345db4069818a033c1ea8015016e171c06186a3152a01a400480c70a4a1f12034c6a300ea01a43348557018e1c52067c25107a9030e34f80c2816b02d403240cb8b4e0f52062c5cf07aa02dc00386a3002a05647f88551118207544c682ae81871a8405b85c70c463e2c3798a9f0d9609c47268cb70cb611ec107827281531164067407d855603a2030c7af032d01160ef893080870c1c0104029805625ea010c4a707720fc42ba87ca80170914298819d17e61aa2003c00700160514022400b8052245c0058929055201f2005c94700c2257402189570052245c010895b001625540038939014223b40ae8903020e2b1a050cd9f153101f64a38029122e001c49c800b12aa02a440d8a61026200a448b804312ae01844ae894712be24a40548813145e028423b8b7d000e008472182cf039601f417c40a180c2257402189570052245c4a380a9102628bc3348021000e) (q (ReplayFast.packedGroup 6 0x125c68f8e06808312c424b85cb008203cc21583eb1e4e0162097c3cb02ca156a096c5c909621d24746803f0bee05cc630829d0011047e24b8d6481bf037c0624035823e00d2094c09f12dd014600a80508247186408fc2a505d206a208ac33703660342089c01501960a4407040df81be2452077c67b002a057c49040df802a25441d6894b1b3a240406f8da90662249c0b8893681570d0405540dd802a24f4181896e8187066408881531b0a05aa057c50b0c362ffa00ac19b002a1c1c107860b1502061457240ab80de0f22052ccf30315025e1fa844081230abc7a2406980d22232041cc7d0401012615480ed045500560008015009100863c18020807724ec526893e802b00544a9893700760cb44a44077828e213a01dc03b00930054062404393e2080a01dc01512a6125c382803b0cf620444fd81ad1ba6066c4fb85030a8e152c34381fe8077005410689371ba607f401d81ad0336125c38280150d761adc540812f0a96153c28184bf189a09f405589268077172424b8705033606b435d86b7150204bc0a7854b03aa0c7a019c11103aa07fa010c3a516620e8a00bc1d50011005600b811f002e0054007807d0052010c07480e10c0600ec05b816d023a29346898838802f00540488043002e24ec4a28033127e020c33d4017802a010c0108603002e0fbc1bb80770cca052c024811b03d1005e04b80150c060774358831b1c560fc42538099002e2daa04bc097002a180c0cd81dd0d7a0fbc0618076812f010c00a80210c0600cc48e891912460774358831b06ee00ec33480dd022a0d8c3dd4033801e00560008014800b00140f34015812e00cc4b88021124624d44a2831d008600544098a69057202646d3881d0e56206c3f18ef303ee25a43c3831d03ba128c25c88f902da32e429887bf06ce14141804033804200cc05f80e1012e011418e836b008603a466a80b70972077407740338cf620444fd88130ece025c0ee819b008600846268503006603dc79281ff06d63d6a04bc097002a206c3f1804312d225140ee8113015e191204bc097008603a407081dd015e0fec05b40978086044c33d881113f6029404b40af8d3a12e410d84a31c5602bc0f8411583ba1a7401081151c560d341f5821b094e351429c8216822b077434e81f102160c4a052c1470cf6204455289fb102629a413a86c51496227430d8c4b02de050c3a787c3031a0f7c5ac81ab1936027409182b6812f010c08980a50042025c53e40a580860292089c1dd0d3a008428181ff021607c41a58e2b07d604da06eccff12250296554893a808713bc0108043096a1c146e98113092e153c0bd817515021ce43d68d9106ba30bc129825d07c6143c7528659014a2334761404389de12c438284971aee153c09684a28043008434184f703da3984010834903fa0c6c02180dd0cf620444fd8997088e29f44a2878d11f103be08a84a281bb00841ad8359011d008673081dd02520084021819b0d761af40f884a3094e17c4321863307ba0f8c20382ad059e0694003810b021206f40c882731c3a03bc06e8b6510223bdc501896a800f001c62e81fe83e32a0435e412983ba02cc540819b0d7904560cd8129022a127a0cec1f9033903764b889b912ed015606e80588087010c7308028808708340ee80e101d20fec0d780b68043066c30184eb0f96008402186bd00aa015c1638c9283db02c41f5830483b705fc25a858880eb140c1004035806a01cc03a41a98082178c6ff825f044106760dc820080eb178c1528075091a1dec104418b8216001a0c0c199018e07fa0b5c1a1036e01620b2c1770bed032638880c882ab06840db86ff0e22201c32e806f0839054e38881d502ee39d20a7c48f0372152a099c24f052e0e62095c3d10011041e1bf81208127184c095400d801a031203fc5d70461003600685f10962053c083806502261c146c884ef0e72374c24b86650cce127c2a784a3026601141f583e302a6023c13186830126060430f825304b2038405f80a501d6068c32e86590b2e01fa0a7c0a30019052e35e80c389f6129a006c00d018503f606a85510ce216fc3a8814b0c4615dc0e281f1029e3104528400d801a031207cc5c50aa2189c0f6829b04e6195c20285768137175c0cc865d0f5619541448283061e0c44085866915fa055200ec0031695003607e8065001a026c00e8045001e000c03e80cb01f2016c05f810d9536320207cc0eb06f63faa00ec0fd00ca003c04d80cb001a03f403280e900fa000c08e8a4d106e1e6c00e8d71147602dc74480ea803b293441a8a2f106e2e2c2fc85fb00ca038c2f880bf16a207440d481790f0200742de87ae803b293441c87e3106e2e2c41a80e3003a076c39f85930076089c1fb8165016d03362aa8c388137003407e806501361c1c102409b81fa019411a809b001a03f403285f103361af41a98a0b07e2129c10f8045019a35140ff8503149620dc3cd8d3e8137011407e806509d61b04024811a801b03f40068229016d003600680cb01fa019407480f9017e062c022823501c20dac0b687bb13ba0c8441c809b0fc62fca07cc0e101d21b0408680f9020a1ff207cc00d019603e402280e10be20774119410d81fa01943d989fb042608da07cc0e119a603a204dc0e30136092c10e409b81c20dac071821d18b208fc6a1400d81fa) (ReplayFast.packedGroup 6 0x5dc0ea83870222030c0b08011055d009638885bf0bee00940be804a804b1c442df85f7004a012e54986530caa125437f40258e2206dc1a0814f0255007e02780c5009e254c0278915009e012c027894d009e022c0028015003e0092048c711057a05fc3a481b903aa05ac0ac8008803f03242eb801f1c5e06dc54981548117013c062803d809e0644506803d122901de29e88fc809f00540518004803f0a9406487111c5e026c549817d029e02aa00ac01f002a031200fc01f002a252200fc01f002a064200fc01512a6245433d807702510056002800f009e00544a98015003e01864a68025804a240200fc01f009f013c014405f801a000c028c1051d8d013e07480cb001a000c121401f802a254c00a801f122a012e0c88b17126d00f654d8926803f00540b88015003e24742808910803f249c694818d0cf620444fd81ad13b900560028015019602fc014807d003e03ac01e80e103c20a6201ec015000a02fc00f811b0096011200fc1f700fa03a401480e30196157401e82fb023a00340018a4d106a28bc5a8812503ca007c07d876f0ffe16f4030401f96a2049400f403d808a032c001810c802b0054027803d12ee05bc4918945121e0cc42cf404f802a001401e8ef3009702d4025403d8cf620444fd8035002a19ec40c89b5009e00f448e88fb1a960baa027c9630a7a241201ec67b102227ec4098a2f028e00f2025c5d507de06646888cdf0cd2154c3bb80c710c2073c19f8316807b2d440f28125020d00962db8d94802b009433d8813145e005401e840902dd00f633d881113f6296400a803b10de00d60c681db1495005600a8025924624646a58736802b00540b7818d03b6053200ac00503ee04c40a3867b1022206c4cb8aa514c200544bb896911f22b140609017007a0b5a00ac005002a19ec40889fb102629a42eb83ef037e0a940cc80250cd2154c3bb80c7039215bc09b86c90d8a0d8c30983130cae124c717402587de175c542857b152606940ef82bb0132314200fc1e501e900560a3867b1026296454d892b004a24d2002c001000a00d405f80cb002a03fc065802901c204140068c0d0956322a00ac01f01be022c0b24005806a01f40028029017e0194065801501c2041414c80950b06157c3638ab1131d005601a80cb017e00a4002807d03da011400f80650b6a03ac388805e800b013c01a80cb01fe038401480bf00ca038c00a858102260a6404a81ab16161ed40024015806a00a402780cb00ca02fc07080ff012200d403e80cb01fe038405f8065001a000c028811501a22c2c4e3801503561ed43fa883502ce012a048ca9b06d61ed441a86c9107e1b1c04a8469040e09ac0d881b308c1022e097801e80bf066406f819f0796372c30c805f02fa06e41f183eb00b201bc048404f806a00a400f871101be00d405f806501962c2c41a8799033e02740538045006617dc04580eb009e22f2045c01f0e2200d406f808b054a172c17a80b708a6057c4d68e2f04aa0d8c6d681f4814f1c441178120813b01f41178a4a803f000400f404b845a292a00fc035017e019406580e3001a027441b88350fda28bc6b98c2116a2012c07a87c102f6007c2b3409d806a032c014811d017e07c4006806501c609d4362861b014e20a441587ed0e860e0c625801b0286045c031874d0f921dfc0c181ab16b2159c15b842f066e0ce42f6809d04da39e2053c029023a1b1406580bf01c6312c0534107820e03d20f8c029024302fc68480ca8037006c4188120820f1f4405386c50d8e142c08341ed95361e64086802b8b06335a00ac015005507a600a840a83cf005421141dd802a10920edc0151d3d074e00a8d48835b00547824145802a05120d4c01510e1033e00a80ce81970054065419b802a250a0c9c01511ed064600a8950831b00544ba4185802a259a0b7c01512f9057e00a8610825b00544b740dd802a243203ac015126501865258bef106a09b42cc40358002005401a806112d6246c4b780df12e204b40af893d1f5a0eb406e8bcf1056208c496838313f617a4525842d033e066403a415f825a1c440308971006a25ac06f819f1b96140c0a6cbf50cf5052e1178bfe825b01844b08971006a3abc39b406180020182091c88d188503be2ff86ab048e158a045c7110526076c717405f802a037c25884970ab61864091805f095211f43998ded0805018660b8015006a25d42d9897d0cf2206440889b513f6369400a897512fa19e440889fb103226d44388d4908ae2ffc363814d00c100c625885c9092e04b40798e0704c2096c32d85f702ee00c201ac001002a00d44b88c1712f900d604f80348083067c2a485ef03fe04f4332865f08f2268424f4035806a0104033c0150115010601a806701be010433d8811132e00542128ef8806706640194067802a00d40778581029625bc49e815f131e20a441787430e560dc4033414b806a03bc0b783ad0dce16e40a5416f802a250c0a28679102227ec4cb8425155212ac16a412994b2009201ac09f025204bc00a85cb1d3e19ec40889fb132e2a943628613006a005447b8a8f054e326a097c0df033e04ba094c0150252027c0b7417b835605e20b7c01502de19ec4098a69023603bc75a8193002a21c41ce85f503a505be06f8165833e04b20afc015075a25ba0a5c5ad11fd03ce38885c9025a)))) (q (q (ReplayFast.packedGroup 6 0x269c04240b183de077c048804f00b1012603981990cd50016024800480ff01fc002408181020012056c157000902ae0cb80048153036c002402380460012053c269000900be017800480b7016c002405d80ba0012052c307000901ae03580048147043c00240a18c5e0012036c06d0009027606a8004813703940024099883e001204ac1950009024e6b8800481233b6c002408f98e20012045cde90009022651d8004810f2ee400240858e96001203dc0b3000901e64c9800480ef0b3c002407585960012039c2a9000901c61a2800480ab0d1c0024053867a0012027c1cd0009012e0e5800480870b74002402d800200b2020c371126d00ce48085b7129900b60208131075200140038041005a010c0cc8497097e02f401985d50552013c33d8811103a27ec395804b0b29010e2a88042809f001402080bd0262175401684bf092e19e4002881d0e5620444fd8007033200cc02082a9126e012e1b88aa90d8e140c309820b1526195c146804f07420c6c13b402d808200cc00380050332033c2ea80bd0552010c2a98555005a031c0c384170c7230746388715031e01c2021c005033217543aa8fb318e2016408580ad034e18e2020c09f0322007c003403d800a067c796401f800a066405884b9035e12940ef81ef07c6016476d81c1018e061a00dc6250912195a00bc1b9002d004e0cf80050962186404880a900260fca003c001000e006c00f802b801e064200dc0070322001c0158075003e006c01bc035007100ae0038191000a001c0b7801f005601b401b80258e22009201bc007025a03740fd881113f601d455f81848057001c03a801f00361864079401b82de076c65a4007803e172400d84970056001c31186f900f200dc08f865b0a3206ec12d839302a22bcc73a4007978a0014015801f000e19ec408899713f600f4076803f0036125c2e4809f08ca15443aa8009010a039c626805902d6042428181ff027a197c05c4007803e1724003809f001300142a88fb2800f001400d84bf003e125c2e4809f0aa21d5420d875102c601640e2816b041604240ea81b9000e17dc004865f06d900f65e280050056007c06a81c28073001424b85c90962191c156819f04320244796849f011e0704076804107d603c46f181d504b21dea01ac005092e17242588647055a02240cf80410946086404881d5090e012c04781eb0bee068c1508255020500c600285c90aa23ecc3aa8059036e00c2015c005003e006c01c84970cf6204c517809f01a600fc0428b79005500c600285c90aa23ecc3aa805902fa1c440a9814f0bee002414e80d6805700142e485511f661d5402c8e3f005e05f40c48751038a0b14080816b02710096002803100da186200dc005003e006c5b985f101fa0eb200dc005003e172401281fd006a19ec4098811103a28bc4fd872b10b61aa401581c30aa23ecc3aa805912a624dc08c8a5506460744234801a806b00940fe801f001e19ec4098811145e27ec01583ad16ea251407b86c8805724d47928c4c804b001400f85c9006a00e433d881113f6265c5528025005602544a94035803e003c04f402b91f22afc4774025926a239c79286c51936184c1fa813f1119007e000801f02de00940e98042803f007c4a9801f129a00940fe83ba803f007c0518005004a007c0158977126a25144b481fd014234dc47c815d121d00ae012802b125e05a449f402b804a19ec40889fb0c2a2e12012c005004a05bc03a818d003e016c02a4025804a007c002805b12ee08544874025800a007c02d8025006a00ac38884970cf620444fd899101262d6c54985b7036e1944281807a805719ec40889fb132e2644015808a806b009433c8811006a1c444fd801f1322052404940358cf220444fd802513221854045403380720012012c01f0066009433c4033800a24bc2db805b11f900960028819136a24bc02d8076803f009400f818d00ea05bc096819b0b6619e440889fb00a5007e012801f12ee24d40438970803f009400f896b0cf63bdc5024025804a0644012812d031a16cc33c881102de00cc0cf818d0b661c440e9814a806705bc4fd8034804b00140128971125a02540394025804a007c4bb88750b6619e4409881114ce28bc4cb80ef0246078c0bc876b036a15b200fc033129a00cc2d98679102620644088a67145e26d44fd8a8701de149c493801f065607ca019c005007a067c7968033125e23cc04ac1270cf5024600284b102b500f601e867b102227ec280808b9d3a01ea043c9450b660c8c2654073807223c202acaff01b9014e0e98bd8809700140e381bd1c0e015201ec92f125a00ce2d98046804b0ad4002401f8a2233a2002c0010009005654983b0800b0054002801f004a032c05f80290116004402580e104fe02da012c005003e005401e804b004a04440ea8073000a066424b8033034206dc0b58a93026a014c01f8085086d014e2df81c9134215fa012c04b0bee16fc2a88497004a014c0b54025892e17dc0cc85bf0aa2021c01f80850eaa014c02c810b031600940ff40878bee0664048800901f2021c5498605014902460cc8e17037206740f581808097012c0ba811103aa01cc0cc8497097e058c2a481a1086e04d2027c2590265012e2fb81990b7e154424b84bf02c61d54029816b00b2082c0c58025837210da008c091004a) (ReplayFast.packedGroup 5 0x3a4032802900fa2afc41b88350f3628bc6108d4d065603d40bc81e319ad002600280e2800f032c002c001002a0024002800700760642004c009000a001c00a800b028a00d40c84009800e0014005814503ba07dc0b7802d033607a40c2867b102220744fd872b042200e40104007802a001401580050016051400c8190800b004400585b1013e005400485510eaa0164003808f0046006c016800501da197c04a802e8023002c2d8809f002a00242a8875500b2008c016801b007e001c0cc80110216036402680788047008c04f401b813e00545e2809c8033006c00ac00b000e006400a818d0b6e03740138190802b001c02086a1005a00540198031162a001200ac00700820064013802d00961a8400585b100e6005433d8077102602345178087071e18a424686a90be2033432b82a105a1005600585b1000e01c402a8014808300c4019867b102227ec0204033803200c40058007011200ca018c0190047002c2d8800707de010c03d80a51526028200cc09f001604b42d9818c8017000400581910046003c0118047000d0046008800680170064018800b0046003c33c8811132e24dc0168a9111d500ee016800700e616fc01388c5001203b4047805900f601d2018c031003300644a940318016008c018800b0032252401185bf0aa200b433c8811154a265c4fd85070e6e29f44758c99193632a40eb888c8033002c00780228017018433c881113f6010403086791022265c011802d000e009c076804f001625dc47c8e89121d002e05a8679102227ec0118007172a140c0058e070332012468885530301002e33c881113f600ec74e8679102227ec02b802d1036298400c8007103a1cac3f18819136a204c4028a2f05f62fa4005830b0992099c2c687eb00c6045c2fd877f0f923d7202bc02d11e62934477404f80ae013c045404192a60104777400b97d205b400540278096175c03f8027152601ec04840618046001c0448061008f02d40248081014a010e05884a68047011c011819080730dcc67740238046011c0218069007200040334069805a011c0118043000200d40f34043808e008c00d80dd00020094023816f025a00b40c981fb102227ec6258aa5132e06a40c281db015e09d40348c9a8047011c000816f03a6010c0a0819a802f014c0cf80170332008c05680c7033a01ba021c047000205bc0e9818d025a010c7a980dc8087001c0298047000205bc0e9819900e6010c011809b00ea07bc03581d90105005e0cc80730502005c0ff404d82e601ba00dc00700a600b403985cb0086008c04d8099054a01b4051801b015601bc3888085009901860308952810b)) (q (ReplayFast.packedGroup 3 0x240068003000a001c0288028801300140048029002600340298199001500260028045001200440704013800a000c014400b800e01cc354800b1d8d0026002800900b603ac03e81e1005201141bd801c80130014003800900be00a2008c005000e00a40068003179d002600280c5000a00243888065005201f405480b70022066400b800d000603ac2da81e1181e1fd43fd88050f4217ac69d822306c6029a008c005001202a405b819f0e2200a403e8045045e02ec41b879b1d12004c0754009800a001c0148009047606640298005000e01cc03e800d000604ec4ee800b90560d8c1c1872e8013001c0048005008a) (q (ReplayFast.packedGroup 2 0x260058007800a002405b80030182047407480290b92001c41488231cf21f544fd81d7095e025c5b340078276001a005c02500050026000803d003e001c002800900520384022836b06460eb408e8c8a80130004002800701260114014837b0152002408e8c8b06360172004c0050019000e00080050052) (ReplayFast.packedGroup 0 0xa0314001800f0002002400380370005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457642 : (runProg 6 (evenMask 217) (s2457642,get4 s2457642 0) p2457642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h41 h43 h44 h46 h53 h58 h59 h61 h64 h91 h100 h107 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u105 := (R u41 Z2064 41)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u42 := (R u57 (R u43 (R u41 Z2067 41) 43) 57)
  have u45 := (R u57 (R u43 (R u41 Z2076 41) 43) 57)
  have u33 := (R u57 (R u43 (R u41 Z2078 41) 43) 57)
  have u9 := (R u57 (R u43 (R u41 Z2080 41) 43) 57)
  have good : Claims4 f s2457642 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),Z3795,(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33)⟩,(R Z973 u28 28),Z1784,(R Z2779 u56 56)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3946,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),Z2005,Z3085⟩,⟨⟨Z607,(R Z4037 u42 42),Z607,Z607⟩,(R (R Z1451 u25 25) u61 61),Z2381,Z3302⟩,⟨Z786,(R u27 Z1553 27),Z2594,Z3531⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3868,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1003,(R u100 Z1846 100),Z2824⟩,⟨⟨Z448,Z3968,Z448,Z448⟩,(R u120 Z1202 120),(R Z2165 u105 105),(R u121 Z3144 121)⟩,⟨⟨(R u6 Z647 6),Z4061,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1484,(R Z2429 u107 107),Z3328⟩,⟨(R u65 Z837 65),(R (R Z1609 u28 28) u64 64),Z2639,Z3579⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3898,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1069 6),(R u6 Z1915 6),(R u120 Z2895 120)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3990,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1306,Z2268,Z3211⟩,⟨⟨(R u7 Z694 7),Z4099,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,Z2470,Z3382⟩,⟨Z876,Z1629,Z2675,Z3641⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3922 u45 45),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1103 70),(R u7 Z1967 7),(R u121 Z2936 121)⟩,⟨⟨Z560,Z4014,Z560,Z560⟩,Z1414,Z2359,Z3259⟩,⟨⟨Z735,Z4140,Z735,Z735⟩,Z1533,(R (R Z2562 u49 49) u58 58),Z3445⟩,⟨(R u27 Z907 27),(R u100 Z1720 100),(R u120 Z2691 120),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z978,(R u100 Z1828 100),(R u120 Z2793 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3952,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),(R u120 Z2040 120),Z3096⟩,⟨⟨Z613,Z4042,Z613,Z613⟩,Z1460,(R u43 Z2389 43),Z3306⟩,⟨(R u1 Z795 1),Z1564,(R (R Z2615 u49 49) u59 59),Z3550⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,(R u53 Z1019 53),(R u100 Z1850 100),(R u120 Z2840 120)⟩,⟨⟨Z454,Z3976,Z454,Z454⟩,(R u121 Z1249 121),(R Z2169 u122 122),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),(R Z4081 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,(R Z2434 u107 107),Z3337⟩,⟨Z849,Z1616,Z2643,Z3596⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3903,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),(R u70 Z1938 70),(R u120 Z2900 120)⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z3998 u45 45),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R Z1317 u122 122),Z2305,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z4115 u42 42),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1514,Z2483,Z3388⟩,⟨Z884,Z1637,(R u120 (R u100 Z2679 100) 120),Z3670⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3927,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1118 7),(R u7 Z1977 7),(R u121 Z2943 121)⟩,⟨⟨Z567,Z4019,Z567,Z567⟩,Z1418,Z2363,Z3263⟩,⟨⟨Z751,Z4146,Z751,Z751⟩,Z1537,(R Z2567 u58 58),Z3483⟩,⟨Z925,Z1727,(R (R u53 (R Z2721 u49 49) 53) u61 61),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,Z985,(R u100 Z1834 100),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z405 65),(R Z3958 u42 42),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1186 u56 56),(R u100 Z2048 100),(R Z3100 u122 122)⟩,⟨⟨Z622,Z4049,Z622,Z622⟩,Z1476,(R u43 Z2401 43),(R u120 Z3310 120)⟩,⟨(R u65 Z821 65),Z1576,(R Z2619 u59 59),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,Z1880,(R Z2858 u117 117)⟩,⟨⟨Z463,Z3980,Z463,Z463⟩,(R u121 Z1261 121),(R u100 Z2260 100),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4087,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1494,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3352⟩,⟨Z860,Z1620,Z2647,Z3613⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3908,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),(R u70 Z1946 70),(R u120 Z2905 120)⟩,⟨⟨(R Z548 u28 28),Z4002,(R Z548 u28 28),(R Z548 u28 28)⟩,(R Z1321 u122 122),(R Z2324 u105 105),Z3243⟩,⟨⟨(R u71 Z720 71),(R Z4121 u42 42),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1519,(R u121 Z2516 121),Z3415⟩,⟨Z894,(R u65 Z1673 65),(R u100 Z2683 100),Z3716⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3935,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),(R u71 Z1993 71),(R u121 Z3036 121)⟩,⟨⟨Z574,Z4025,Z574,Z574⟩,(R Z1422 u91 91),Z2368,Z3294⟩,⟨⟨Z763,Z4152,Z763,Z763⟩,(R u27 Z1541 27),Z2577,Z3500⟩,⟨(R Z945 u91 91),Z1736,Z2753,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3862,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z999,(R u100 Z1839 100),(R u53 Z2819 53)⟩,⟨⟨Z421,Z3964,Z421,Z421⟩,Z1194,Z2154,(R u121 Z3132 121)⟩,⟨⟨Z633,Z4055,Z633,Z633⟩,Z1480,Z2416,Z3319⟩,⟨(R u65 Z830 65),(R Z1585 u91 91),Z2629,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1054 u69 69) u117 117),(R (R Z1902 u69 69) u117 117),(R u120 Z2890 120)⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u100 Z2264 100),(R Z3206 u122 122)⟩,⟨⟨Z682,(R Z4093 u45 45),Z682,Z682⟩,Z1500,Z2464,Z3375⟩,⟨Z871,Z1625,Z2662,Z3618⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3914,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1097 70),(R u70 Z1951 70),(R u120 Z2909 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4010,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2328 u105 105),Z3252⟩,⟨⟨(R u71 Z727 71),(R Z4134 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,(R u121 Z2529 121),Z3434⟩,⟨(R u27 Z900 27),(R u65 Z1685 65),(R u100 Z2687 100),Z3722⟩⟩,⟨⟨⟨Z315,Z3940,Z315,Z315⟩,(R u71 Z1142 71),(R u71 Z2000 71),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z578,Z4031,Z578,Z578⟩,(R Z1426 u91 91),Z2374,(R u120 Z3298 120)⟩,⟨⟨Z777,Z4165,Z777,Z777⟩,(R u27 Z1546 27),(R Z2589 u122 122),Z3515⟩,⟨Z952,(R (R Z1769 u33 33) u36 36),(R u53 Z2761 53),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z975 u28 28),(R Z1798 u107 107),(R u120 Z2790 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3947,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),Z2011,Z3087⟩,⟨⟨Z609,(R Z4039 u45 45),Z609,Z609⟩,(R (R Z1453 u25 25) u61 61),Z2382,Z3303⟩,⟨Z787,Z1558,Z2601,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3873,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1004,(R u100 Z1847 100),(R u120 Z2837 120)⟩,⟨⟨Z450,Z3973,Z450,Z450⟩,(R u120 Z1204 120),(R (R Z2166 u105 105) u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u6 Z650 6),Z4062,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1485,(R Z2430 u107 107),Z3331⟩,⟨Z840,(R (R Z1610 u28 28) u64 64),Z2640,Z3589⟩⟩,⟨⟨⟨Z188,Z3900,Z188,Z188⟩,(R u6 Z1071 6),(R u6 Z1921 6),(R u120 Z2896 120)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R Z3993 u42 42),(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1307,(R u100 Z2269 100),Z3231⟩,⟨⟨(R u7 Z695 7),Z4100,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1511,Z2472,Z3384⟩,⟨Z878,Z1634,(R u100 Z2676 100),Z3645⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3924,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1105,(R u7 Z1968 7),(R u121 Z2938 121)⟩,⟨⟨Z563,Z4015,Z563,Z563⟩,Z1415,Z2360,Z3260⟩,⟨⟨Z739,Z4141,Z739,Z739⟩,Z1534,(R (R Z2563 u49 49) u58 58),Z3446⟩,⟨(R u27 Z913 27),(R u100 Z1721 100),(R u120 (R u100 Z2692 100) 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z979,(R u100 Z1829 100),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z396 65),Z3953,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u100 Z2042 100),Z3097⟩,⟨⟨Z616,Z4045,Z616,Z616⟩,Z1466,Z2390,(R u120 Z3307 120)⟩,⟨(R u1 Z798 1),Z1569,(R (R Z2616 u49 49) u59 59),Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u53 Z1022 53),(R u100 Z1851 100),(R u120 Z2841 120)⟩,⟨⟨Z457,Z3977,Z457,Z457⟩,(R u121 Z1251 121),(R u43 (R u41 Z2183 41) 43),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4082,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,Z2435,Z3339⟩,⟨Z854,Z1617,Z2644,Z3598⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3904,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1077 6),(R u70 Z1940 70),(R u120 Z2901 120)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3999,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R Z1318 u122 122),Z2306,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),(R Z4116 u42 42),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,Z2485,Z3390⟩,⟨Z886,Z1638,(R u120 Z2680 120),Z3689⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3928,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),(R u7 Z1978 7),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩,⟨⟨Z569,(R Z4021 u42 42),Z569,Z569⟩,Z1419,Z2365,Z3291⟩,⟨⟨Z755,Z4147,Z755,Z755⟩,Z1538,Z2570,Z3488⟩,⟨Z928,(R u100 Z1730 100),(R (R u53 (R Z2722 u49 49) 53) u61 61),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,Z988,(R u100 Z1836 100),Z2806⟩,⟨⟨(R u65 Z408 65),(R Z3961 u45 45),(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1187 u56 56),(R u120 (R u100 Z2049 100) 120),(R Z3101 u122 122)⟩,⟨⟨Z625,Z4050,Z625,Z625⟩,Z1477,Z2410,Z3313⟩,⟨(R u65 Z824 65),(R Z1581 u91 91),(R (R Z2620 u49 49) u59 59),Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1035,Z1883,(R u120 Z2887 120)⟩,⟨⟨Z466,Z3981,Z466,Z466⟩,(R Z1263 u91 91),Z2261,Z3186⟩,⟨⟨(R u70 Z676 70),Z4088,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1496,(R (R Z2459 u46 46) u64 64),Z3353⟩,⟨Z863,Z1621,Z2649,Z3614⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3911,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),(R u70 Z1947 70),(R u120 Z2906 120)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4003,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R Z2325 u105 105),Z3244⟩,⟨⟨(R u71 Z721 71),(R Z4122 u42 42),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1520,(R u121 Z2522 121),Z3417⟩,⟨Z895,(R u65 Z1676 65),(R u120 Z2684 120),Z3718⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3936,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),(R u71 Z1994 71),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z575,Z4026,Z575,Z575⟩,(R Z1423 u91 91),Z2369,(R u120 Z3295 120)⟩,⟨⟨Z771,Z4155,Z771,Z771⟩,Z1543,Z2583,Z3501⟩,⟨(R Z949 u91 91),Z1744,(R u53 Z2758 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3863,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1000,(R u100 Z1840 100),(R u53 Z2820 53)⟩,⟨⟨Z433,Z3965,Z433,Z433⟩,(R u120 Z1196 120),Z2156,(R u121 Z3137 121)⟩,⟨⟨(R u6 Z635 6),Z4056,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1481,Z2418,Z3320⟩,⟨(R u65 Z832 65),(R Z1586 u91 91),Z2632,Z3575⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,(R (R Z1056 u69 69) u117 117),(R (R Z1904 u69 69) u117 117),(R u120 Z2892 120)⟩,⟨⟨Z473,Z3987,Z473,Z473⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2265,(R Z3207 u122 122)⟩,⟨⟨Z686,Z4094,Z686,Z686⟩,Z1505,Z2466,Z3376⟩,⟨Z872,Z1626,(R (R Z2670 u36 36) u56 56),Z3619⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3917 u42 42),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1099 70),Z1952,(R u120 Z2910 120)⟩,⟨⟨Z556,Z4011,Z556,Z556⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2356,Z3256⟩,⟨⟨(R u71 Z729 71),(R Z4137 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,(R Z2537 u117 117),Z3437⟩,⟨Z902,(R Z1687 u105 105),Z2688,Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3941,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),(R u71 Z2002 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,Z4032,Z579,Z579⟩,Z1428,Z2377,(R u120 Z3299 120)⟩,⟨⟨Z778,Z4166,Z778,Z778⟩,(R u27 Z1547 27),(R Z2591 u122 122),Z3517⟩,⟨Z954,(R u100 Z1773 100),(R u53 Z2762 53),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z976 u28 28),(R u100 Z1826 100),(R u120 Z2791 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3948,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),(R (R Z2034 u36 36) u56 56),Z3088⟩,⟨⟨Z610,Z4040,Z610,Z610⟩,(R (R Z1454 u25 25) u61 61),(R u43 Z2387 43),(R u120 Z3304 120)⟩,⟨Z789,Z1562,Z2604,Z3547⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3874,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u53 Z1013 53),(R u100 Z1848 100),(R u120 Z2838 120)⟩,⟨⟨Z451,Z3974,Z451,Z451⟩,(R u120 Z1207 120),(R (R Z2167 u105 105) u122 122),(R Z3155 u117 117)⟩,⟨⟨(R u70 Z661 70),Z4077,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,(R Z2431 u107 107),Z3333⟩,⟨Z845,(R (R Z1612 u28 28) u64 64),Z2641,Z3591⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3901,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),(R u6 Z1924 6),(R u120 Z2897 120)⟩,⟨⟨Z501,(R Z3994 u42 42),Z501,Z501⟩,Z1309,(R Z2272 u107 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4101,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,Z2476,Z3385⟩,⟨Z880,Z1635,Z2677,Z3663⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3925,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1113 7),(R u7 Z1973 7),(R u121 Z2939 121)⟩,⟨⟨Z565,Z4016,Z565,Z565⟩,Z1416,Z2361,Z3261⟩,⟨⟨Z746,Z4144,Z746,Z746⟩,(R u27 Z1535 27),(R (R Z2565 u49 49) u58 58),Z3472⟩,⟨(R u27 Z916 27),(R u100 Z1722 100),(R u100 Z2693 100),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,(R u100 Z1830 100),Z2796⟩,⟨⟨(R u65 Z399 65),Z3954,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u120 (R u100 Z2043 100) 120),Z3098⟩,⟨⟨Z618,Z4046,Z618,Z618⟩,Z1468,Z2392,(R u120 Z3308 120)⟩,⟨(R u1 Z804 1),Z1570,(R Z2617 u49 49),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1025 u5 5),Z1852,Z2849⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,(R u121 Z1252 121),(R u43 (R u41 Z2185 41) 43),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4083,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1492,Z2444,Z3341⟩,⟨Z856,Z1618,Z2645,Z3602⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3906,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1079,(R u70 Z1941 70),(R u120 Z2903 120)⟩,⟨⟨Z527,Z4000,Z527,Z527⟩,(R Z1319 u122 122),Z2311,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z706 7),(R Z4117 u42 42),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,Z2486,Z3412⟩,⟨Z889,Z1639,(R u100 Z2681 100),Z3690⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3933,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),(R u71 Z1988 71),(R u121 Z3026 121)⟩,⟨⟨Z570,(R Z4023 u45 45),Z570,Z570⟩,Z1420,Z2366,(R u120 Z3292 120)⟩,⟨⟨Z758,Z4150,Z758,Z758⟩,(R u27 Z1539 27),Z2573,Z3495⟩,⟨Z931,(R u100 Z1731 100),(R (R u53 (R Z2725 u49 49) 53) u61 61),Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3860,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z994,(R u100 Z1837 100),(R u53 Z2817 53)⟩,⟨⟨(R u65 Z411 65),(R Z3962 u45 45),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1191,(R u120 Z2051 120),(R Z3102 u122 122)⟩,⟨⟨(R Z627 u69 69),(R Z4052 u42 42),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1478,Z2411,Z3317⟩,⟨(R u65 Z826 65),(R Z1582 u91 91),Z2625,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1041,Z1889,(R u120 Z2888 120)⟩,⟨⟨Z468,Z3982,Z468,Z468⟩,Z1269,Z2262,Z3198⟩,⟨⟨(R u70 Z677 70),Z4089,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1497,(R (R Z2460 u44 44) u64 64),Z3372⟩,⟨Z866,Z1622,Z2651,Z3615⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3912,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),(R u70 Z1949 70),(R u120 Z2907 120)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4004,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z2326,Z3245⟩,⟨⟨(R u71 Z723 71),(R Z4132 u45 45),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1522,(R u121 Z2523 121),Z3432⟩,⟨Z896,(R u65 Z1679 65),(R u120 (R u100 Z2685 100) 120),Z3719⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3937,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R u71 Z1997 71),Z3052⟩,⟨⟨Z576,Z4029,Z576,Z576⟩,(R Z1424 u91 91),Z2371,Z3296⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,Z1544,Z2586,Z3509⟩,⟨(R Z950 u91 91),Z1746,(R u53 Z2759 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3864,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1001,(R u100 Z1841 100),(R u53 Z2821 53)⟩,⟨⟨(R (R Z443 u9 9) u42 42),Z3966,(R (R Z443 u9 9) u42 42),(R (R Z443 u9 9) u42 42)⟩,(R u120 Z1198 120),Z2161,(R u121 Z3138 121)⟩,⟨⟨(R u6 Z638 6),Z4057,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1482,Z2422,Z3321⟩,⟨(R u65 Z834 65),Z1587,Z2633,Z3577⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3896,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1057,Z1905,(R u120 Z2893 120)⟩,⟨⟨Z474,Z3988,Z474,Z474⟩,(R (R Z1295 u28 28) u58 58),(R u100 Z2266 100),(R Z3209 u122 122)⟩,⟨⟨(R u7 Z688 7),Z4095,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1508,Z2467,Z3378⟩,⟨Z873,Z1627,(R (R Z2673 u36 36) u56 56),Z3620⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3918 u42 42),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1100 70),Z1958,(R u120 Z2911 120)⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,Z1412,Z2357,Z3257⟩,⟨⟨(R u71 Z730 71),(R Z4138 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1528,Z2541,Z3441⟩,⟨(R u27 Z903 27),Z1693,(R u100 Z2689 100),Z3758⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3942,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R u71 Z2003 71),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z580,Z4034,Z580,Z580⟩,Z1430,Z2379,Z3300⟩,⟨⟨Z781,Z4167,Z781,Z781⟩,Z1550,(R Z2592 u122 122),Z3519⟩,⟨Z955,(R u100 Z1775 100),Z2770,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z977 u28 28),(R u100 Z1827 100),(R u120 Z2792 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3951,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),(R u100 Z2038 100),Z3095⟩,⟨⟨Z612,Z4041,Z612,Z612⟩,Z1457,(R u43 Z2388 43),(R u120 Z3305 120)⟩,⟨Z791,Z1563,Z2613,Z3548⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3875,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u53 Z1017 53),(R u100 Z1849 100),(R u120 Z2839 120)⟩,⟨⟨Z453,Z3975,Z453,Z453⟩,Z1210,(R (R Z2168 u105 105) u122 122),Z3158⟩,⟨⟨(R u70 Z664 70),(R Z4079 u42 42),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,(R Z2433 u107 107),Z3335⟩,⟨Z847,(R (R Z1613 u28 28) u64 64),Z2642,Z3593⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3902,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),(R u70 Z1935 70),(R u120 Z2899 120)⟩,⟨⟨(R (R Z524 u91 91) u107 107),(R Z3997 u45 45),(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1312,Z2304,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),(R (R Z4114 u42 42) u45 45),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,Z2482,Z3386⟩,⟨Z882,Z1636,(R u120 Z2678 120),Z3668⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3926,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),(R u7 Z1976 7),(R u121 Z2941 121)⟩,⟨⟨Z566,Z4018,Z566,Z566⟩,Z1417,Z2362,Z3262⟩,⟨⟨Z749,Z4145,Z749,Z749⟩,Z1536,(R (R Z2566 u49 49) u58 58),Z3479⟩,⟨Z921,Z1724,(R u53 Z2704 53),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,(R u100 Z1833 100),Z2797⟩,⟨⟨(R u65 Z402 65),(R Z3957 u42 42),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1174,(R u120 Z2045 120),(R Z3099 u122 122)⟩,⟨⟨Z619,Z4047,Z619,Z619⟩,Z1475,(R u43 Z2399 43),Z3309⟩,⟨(R (R Z814 u25 25) u49 49),Z1575,(R (R Z2618 u49 49) u59 59),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1031,(R (R (R Z1874 u5 5) u33 33) u45 45),Z2850⟩,⟨⟨Z460,Z3979,Z460,Z460⟩,(R u121 Z1260 121),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4084,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1493,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3351⟩,⟨Z858,Z1619,Z2646,Z3610⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3907,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1086 70),(R u70 Z1944 70),(R u120 Z2904 120)⟩,⟨⟨Z529,Z4001,Z529,Z529⟩,(R Z1320 u122 122),(R Z2323 u105 105),Z3240⟩,⟨⟨(R u71 Z714 71),(R Z4120 u42 42),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1518,Z2487,Z3413⟩,⟨Z892,(R u65 Z1670 65),Z2682,Z3696⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3934,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1126 7),(R u71 Z1991 71),(R u121 Z3027 121)⟩,⟨⟨Z572,Z4024,Z572,Z572⟩,Z1421,Z2367,Z3293⟩,⟨⟨Z760,Z4151,Z760,Z760⟩,(R u27 Z1540 27),Z2574,Z3498⟩,⟨Z937,(R u100 Z1733 100),(R (R u53 (R Z2726 u49 49) 53) u61 61),Z3780⟩⟩⟩,⟨⟨⟨⟨Z35,Z3861,Z35,Z35⟩,Z998,(R u100 Z1838 100),(R u53 Z2818 53)⟩,⟨⟨(R Z417 u105 105),Z3963,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u120 Z1193 120),(R u120 (R u100 Z2054 100) 120),(R Z3104 u122 122)⟩,⟨⟨(R Z628 u69 69),(R Z4054 u45 45),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1479,Z2412,Z3318⟩,⟨(R u65 Z828 65),(R Z1583 u91 91),Z2627,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1053 u69 69) u117 117),(R (R Z1901 u69 69) u117 117),(R u120 Z2889 120)⟩,⟨⟨Z469,Z3983,Z469,Z469⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R u100 Z2263 100),(R Z3205 u122 122)⟩,⟨⟨(R u70 Z679 70),(R Z4091 u42 42),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3373⟩,⟨Z868,Z1624,Z2656,Z3616⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3913,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),(R u70 Z1950 70),(R u120 Z2908 120)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4009,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R Z2327 u105 105),Z3247⟩,⟨⟨(R u71 Z726 71),(R Z4133 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1523,(R u121 Z2528 121),Z3433⟩,⟨Z898,(R u65 Z1682 65),(R u120 Z2686 120),Z3721⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3938,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R u71 Z1999 71),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z577,Z4030,Z577,Z577⟩,(R Z1425 u91 91),Z2372,Z3297⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,(R u27 Z1545 27),(R Z2588 u122 122),Z3512⟩,⟨Z951,(R u43 Z1763 43),(R u53 Z2760 53),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3866,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1002,(R u100 Z1843 100),Z2823⟩,⟨⟨(R (R Z446 u9 9) u42 42),Z3967,(R (R Z446 u9 9) u42 42),(R (R Z446 u9 9) u42 42)⟩,Z1200,(R (R Z2164 u105 105) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u6 Z644 6),Z4060,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1483,Z2424,Z3323⟩,⟨(R u65 Z835 65),Z1589,Z2638,Z3578⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3897,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u6 Z1067 6),(R u6 Z1912 6),(R u120 Z2894 120)⟩,⟨⟨(R u27 Z480 27),Z3989,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1301,(R u100 Z2267 100),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z691 7),Z4096,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2469,Z3380⟩,⟨Z875,Z1628,(R u120 Z2674 120),Z3635⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3921 u45 45),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1102 70),(R u7 Z1965 7),(R u121 Z2935 121)⟩,⟨⟨Z559,Z4013,Z559,Z559⟩,Z1413,Z2358,Z3258⟩,⟨⟨(R u71 Z732 71),(R Z4139 u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,Z2554,Z3443⟩,⟨Z905,(R (R (R Z1715 u33 33) u36 36) u42 42),(R u120 (R u100 Z2690 100) 120),Z3759⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3944,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R u71 Z2004 71),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u45 45),Z4035,(R (R (R Z602 u5 5) u9 9) u45 45),(R (R (R Z602 u5 5) u9 9) u45 45)⟩,(R (R Z1450 u25 25) u61 61),Z2380,(R u120 Z3301 120)⟩,⟨Z784,(R u27 Z1552 27),(R Z2593 u122 122),Z3524⟩,⟨Z964,(R u100 Z1778 100),Z2771,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457642 ok2457642)
