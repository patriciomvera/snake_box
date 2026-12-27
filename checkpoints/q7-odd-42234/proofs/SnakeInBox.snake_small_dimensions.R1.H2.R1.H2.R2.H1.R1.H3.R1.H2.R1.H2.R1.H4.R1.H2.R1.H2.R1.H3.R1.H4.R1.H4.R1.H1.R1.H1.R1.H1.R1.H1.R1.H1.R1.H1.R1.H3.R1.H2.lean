import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139104396091565) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 3539285) (lf 127005875298467) (lf 127005875298467)) (lf 35737953509409) (lf 119311441764553)) (node (node (lf 30238650343447) (lf 811059) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686309) (lf 3449251) (lf 11879686309) (lf 11879686309)) (lf 125908377215173) (lf 121510733455565)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 88521357631641) (lf 3244331) (lf 88521357631641) (lf 88521357631641)) (node (lf 94905178124557991190806554) (lf 138553901154406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 62127843434569) (lf 132506789159081))) (node (node (node (lf 13423149193) (lf 61030076833839) (lf 13423149193) (lf 13423149193)) (node (lf 97318121824421) (lf 3318163) (lf 97318121824421) (lf 97318121824421)) (lf 106115557171361) (lf 136904298930329)) (node (node (lf 118209782145171) (lf 1153058409375531192) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449600047) (lf 102264782405656) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 9298167940976408625308)) (node (node (lf 6241361941) (lf 3211535) (lf 6241361941) (lf 6241361941)) (node (lf 101167352037526) (lf 125357748158536) (lf 101167352037526) (lf 101167352037526)) (lf 981897982156300482) (lf 1603340847750594628)) (node (node (lf 2617548835) (lf 3506487) (lf 2617548835) (lf 2617548835)) (lf 68723839311917) (lf 132505178579145) (lf 109412288176133265261609034))) (node (node (node (lf 1204243) (lf 62129856946257) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 3424615) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 122610379350171)) (node (node (lf 88520954929301) (lf 141304224653533) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416605737) (lf 116559507521576) (lf 35737416605737) (lf 35737416605737)) (lf 1035945575865442498) (lf 122610245099727)) (node (node (lf 4228128799) (lf 3375385) (lf 4228128799) (lf 4228128799)) (node (lf 12416639145) (lf 1736788) (lf 12416639145) (lf 12416639145)) (lf 15906480331) (lf 61029808136231)) (node (node (lf 1315106069726666786) (lf 3506497) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 139101174472877) (lf 1794195) (lf 62129722712165))) (node (node (node (lf 46731190509587) (lf 132507057856721) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944579064430763) (lf 3408241) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505150531) (lf 51133398294557)) (node (node (lf 7969822186296669536392) (lf 141303956250817) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080969475564880044) (lf 126456051843126) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 128107668906183) (lf 1585320401323032608)) (node (node (lf 14966579351) (lf 3178789) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184553) (lf 1785946) (lf 136902151184553) (lf 136902151184553)) (lf 6375989319) (lf 128108608659657)) (node (node (lf 56628003282983) (lf 3424585) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405495) (lf 121510330671253) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1335443) (lf 9298240007368016167084) (lf 1335443) (lf 1335443)) (node (lf 1035927981128999074) (lf 3473751) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 11806208975238511067168) (lf 123709622509721)) (node (node (lf 47830836371475) (lf 25233924152) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906218149) (lf 3187075) (lf 15906218149) (lf 15906218149)) (lf 1026937276696404162) (lf 139103053766813)) (node (node (lf 120407194820755) (lf 3547567) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (lf 12175256455500821782594) (lf 7181475939)) (node (node (lf 123705863954585) (lf 3522861) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911211163) (lf 138554169589866) (lf 105015911211163) (lf 105015911211163)) (lf 62128917192781) (lf 8855486620552901755048))) (node (node (node (lf 147339658756124) (lf 132507192090831) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521160359) (lf 3440993) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728417) (lf 9150593986187843240088)) (node (node (lf 963870386017198226) (lf 8255266907) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819243183) (lf 123155503644696) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 53332690034719)) (node (node (lf 10537361557) (lf 3326223) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 136352864600136) (lf 35737953558569) (lf 35737953558569)) (lf 5167996997) (lf 130307766132933)) (node (node (lf 3422871587) (lf 3391803) (lf 3422871587) (lf 3422871587)) (lf 12953559227) (lf 1080978823360118984) (lf 109412288167125515646877738))) (node (node (node (lf 1812127763) (lf 1657386792662171696) (lf 1812127763) (lf 1812127763)) (node (lf 10994520702001000833058) (lf 3391851) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644392003) (lf 14967070923)) (node (node (lf 101715631349911) (lf 140754468831452) (lf 101715631349911) (lf 101715631349911)) (node (lf 11215908654132681343016) (lf 128654135607336) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 44535120453641) (lf 1008928926708908190)) (node (node (lf 4228112407) (lf 3490073) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719513) (lf 126458199326806) (lf 106115288719513) (lf 106115288719513)) (lf 14832738501) (lf 1612349146650951718)) (node (node (lf 125905692565667) (lf 3457347) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401632412) (lf 186923151433796) (lf 68726792478821))) (node (node (node (lf 10268876947) (lf 132507057660081) (lf 10268876947) (lf 10268876947)) (node (lf 7315234859) (lf 3506545) (lf 7315234859) (lf 7315234859)) (lf 55531042054213) (lf 68725987057749)) (node (node (lf 17044376608787) (lf 1157563659344281792) (lf 17044376608787) (lf 17044376608787)) (node (lf 3959840803) (lf 138550679928886) (lf 3959840803) (lf 3959840803)) (lf 128107132035269) (lf 123710025179297)) (node (node (lf 35736342749213) (lf 3326245) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 131956428636256) (lf 1531963) (lf 1531963)) (lf 14027448519) (lf 132506789404841)) (node (node (lf 56628540203047) (lf 3162443) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372703) (lf 188022797295686) (lf 139104396091627)))) (node (node (node (node (lf 1122313) (lf 9298240007367613317292) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 3391835) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 123709622493385)) (node (node (lf 10256777044239291965458) (lf 141303956185305) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3288719403) (lf 3416479) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 139103322218701)) (node (node (lf 981871590655615122) (lf 3227913) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835849238) (lf 126456722931776) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 123708011454621) (lf 3309873) (lf 123708011454621) (lf 123708011454621)) (node (lf 103366643761306) (lf 1966192) (lf 103366643761306) (lf 103366643761306)) (lf 12396716473473078771788) (lf 1925227))) (node (node (node (lf 13691617436) (lf 131407411994831) (lf 13691617436) (lf 13691617436)) (node (lf 101716705222793) (lf 3539297) (lf 101716705222793) (lf 101716705222793)) (lf 7121298999747529801888) (lf 52233044189259)) (node (node (lf 13745439023113) (lf 68727732019293) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452267) (lf 131951596797976) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 52232909938719)) (node (node (lf 12684894365) (lf 3195157) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136297) (lf 119860995244116) (lf 66524279136297) (lf 66524279136297)) (lf 6241787981) (lf 129757943210180)) (node (node (lf 11476967587) (lf 3277117) (lf 11476967587) (lf 11476967587)) (lf 12685107373) (lf 1761493) (lf 130307900137643))) (node (node (node (lf 10134659219) (lf 1657386792527724592) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 3309933) (lf 129204227498147) (lf 129204227498147)) (lf 1614019) (lf 999920078253801626)) (node (node (lf 119307817394325) (lf 1153060608667254972) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030849705) (lf 1376296) (lf 132503030849705) (lf 132503030849705)) (lf 1477224663142154248) (lf 53332690051153)) (node (node (lf 10805829787) (lf 3490077) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 138552827412566) (lf 136901614297241) (lf 136901614297241)) (lf 1695823) (lf 131407143297191)) (node (node (lf 15369314469) (lf 3342661) (lf 15369314469) (lf 15369314469)) (lf 35738356244511) (lf 1531274456545656852) (lf 68726792478765))) (node (node (node (lf 10537345173) (lf 9445818464107210014928) (lf 10537345173) (lf 10537345173)) (node (lf 4094009381) (lf 3424627) (lf 4094009381) (lf 4094009381)) (lf 11953940565911115702338) (lf 68725718556749)) (node (node (lf 50031738724379) (lf 3162371) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685090965) (lf 116560715481146) (lf 12685090965) (lf 12685090965)) (lf 128107668971721) (lf 123709890961569)) (node (node (lf 53330676293663) (lf 3375401) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064487979) (lf 126459138850916) (lf 33539064487979) (lf 33539064487979)) (lf 14966972619) (lf 136905372803301)) (node (node (lf 96218610196643) (lf 3178833) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299327646) (lf 1540282755446259734) (lf 130307900350669)))) (node (node (node (node (lf 145140367032329) (lf 62129856929839) (lf 145140367032329) (lf 145140367032329)) (node (lf 10920724719606218145828) (lf 3277149) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744825) (lf 119311307448473)) (node (node (lf 100615985504407) (lf 140754200363224) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 3539325) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 9298167940976811344076)) (node (node (lf 2214830101) (lf 3260685) (lf 2214830101) (lf 2214830101)) (node (lf 101717107859607) (lf 138551351017536) (lf 101717107859607) (lf 101717107859607)) (lf 129207314784459) (lf 1876069)) (node (node (lf 1008911880453079196) (lf 3359031) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738222026781) (lf 123709085573321) (lf 59930565173323))) (node (node (node (lf 1433759) (lf 1080995317913600174) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 3457381) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 12765696388745191309338)) (node (node (lf 10330428900450345598996) (lf 1711436586065559612) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1450033) (lf 100066832859176) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 123710025195727)) (node (node (lf 14832607389) (lf 3162391) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023577) (lf 128657088397396) (lf 66524816023577) (lf 66524816023577)) (lf 7315628109) (lf 1062977070777794724)) (node (node (lf 55528088969251) (lf 3375425) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 1794263) (lf 1071986469458493610))) (node (node (node (lf 1237139) (lf 132507192074449) (lf 1237139) (lf 1237139)) (node (lf 129205167055019) (lf 3285391) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 68725987057755)) (node (node (lf 119309428072601) (lf 141304224686305) (lf 119309428072601) (lf 119309428072601)) (node (lf 132504104607917) (lf 116560447045686) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 1585320401457348688)) (node (node (lf 10671579287) (lf 3211553) (lf 10671579287) (lf 10671579287)) (node (lf 12416524441) (lf 128657491050586) (lf 12416524441) (lf 12416524441)) (lf 7449747535) (lf 127558852591782)) (node (node (lf 25841275035683) (lf 3293511) (lf 25841275035683) (lf 25841275035683)) (lf 34638576148511) (lf 14295802005) (lf 68727060930637))) (node (node (node (lf 954848893111279762) (lf 9445818464106941382832) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879686315) (lf 3252619) (lf 11879686315) (lf 11879686315)) (lf 125907840311491) (lf 123709890978005)) (node (node (lf 10404368998033204142098) (lf 3227907) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12617973908) (lf 125356808634426) (lf 12617973908) (lf 12617973908)) (lf 8560226109437932765320) (lf 141302345441441)) (node (node (lf 53330676293657) (lf 3506473) (lf 53330676293657) (lf 53330676293657)) (node (lf 94905178124558541550665770) (lf 138553766936676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16040845519) (lf 136904835899561)) (node (node (lf 127005338443943) (lf 3391829) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 122610110881991) (lf 139104396091621))))) (node (node (node (node (node (lf 548883) (lf 139104127590605) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 3359063) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238779568176) (lf 136903762043093)) (node (node (lf 47830836387863) (lf 203417839222834) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685025453) (lf 3473785) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 139103053766869)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772698647) (lf 138550948364346) (lf 31339772698647) (lf 31339772698647)) (lf 58829979623499) (lf 9445746397715736690848)) (node (node (lf 106113677910173) (lf 3309867) (lf 106113677910173) (lf 106113677910173)) (node (lf 105016045559979) (lf 1884262) (lf 105016045559979) (lf 105016045559979)) (lf 62128917192783) (lf 136904835670185))) (node (node (node (lf 368669) (lf 13503521126143666798638) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 3342687) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728441) (lf 136903761928345)) (node (node (lf 118209782210711) (lf 8389615723) (lf 118209782210711) (lf 118209782210711)) (node (lf 91277957943850287122169894) (lf 105563317338136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12027664488512367419458) (lf 1826911)) (node (node (lf 6241624093) (lf 3244303) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552431766) (lf 126457259802696) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053955576194228418) (lf 1603340847750594596)) (node (node (lf 2885984291) (lf 3522871) (lf 2885984291) (lf 2885984291)) (lf 68723839311901) (lf 132506252353741) (lf 109412288176133265261609002))) (node (node (node (lf 1543675923) (lf 62129856946225) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 3457383) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 14832853195)) (node (node (lf 84122774184073) (lf 141304224653501) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695672361) (lf 117659019165736) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 122610245099679)) (node (node (lf 6375612447) (lf 3408153) (lf 6375612447) (lf 6375612447)) (node (lf 12416639129) (lf 119861129461846) (lf 12416639129) (lf 12416639129)) (lf 14027432133) (lf 1612349146651181126)) (node (node (lf 11342749859) (lf 3522881) (lf 11342749859) (lf 11342749859)) (lf 139101174472861) (lf 981902380739608722) (lf 68727060930667))) (node (node (node (lf 46731190542357) (lf 132507057856689) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 3441009) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 68725718605901)) (node (node (lf 7969822190145161576584) (lf 141303956119745) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959873587) (lf 128655075131446) (lf 3959873587) (lf 3959873587)) (lf 119310502125705) (lf 141302345490653)) (node (node (lf 14966841503) (lf 3195173) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 125359358771296) (lf 136902151184537) (lf 136902151184537)) (lf 7449731143) (lf 128108608659625)) (node (node (lf 56628540153895) (lf 3457353) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405487) (lf 990910679573102740) (lf 110016824881924623630434348)))) (node (node (node (node (lf 1597587) (lf 8855504637150434525356) (lf 1597587) (lf 1597587)) (node (lf 1035927981531660455) (lf 3490135) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 11806208974138999439392) (lf 136903762043081)) (node (node (lf 47832446984211) (lf 25233924152) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906349229) (lf 3219847) (lf 15906349229) (lf 15906349229)) (lf 1026937276964839618) (lf 123709890928845)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835947558) (lf 117660629778496) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 12175328513094859710530) (lf 6778806339)) (node (node (lf 123708011454623) (lf 3440943) (lf 123708011454623) (lf 123708011454623)) (node (lf 104466222637226) (lf 1917034) (lf 104466222637226) (lf 104466222637226)) (lf 62128917192777) (lf 9150634525732254580904))) (node (node (node (lf 1417373) (lf 132507192090799) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 3473761) (lf 128104447402121) (lf 128104447402121)) (lf 106115288670369) (lf 9150562459341049888920)) (node (node (lf 963870386419851410) (lf 8255266875) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 53332690001999)) (node (node (lf 12684861595) (lf 3358995) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558553) (lf 138551887888456) (lf 35737953558553) (lf 35737953558553)) (lf 6241755211) (lf 130307766132901)) (node (node (lf 6644097059) (lf 3440955) (lf 6644097059) (lf 6644097059)) (lf 106115557187757) (lf 1080987069898670284) (lf 109412288176132714901618730))) (node (node (node (lf 3422740499) (lf 13577312605488510795824) (lf 3422740499) (lf 3422740499)) (node (lf 10994736874783114616866) (lf 3441003) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11880144576919061954627) (lf 14967070875)) (node (node (lf 119307817394327) (lf 140754468831420) (lf 119307817394327) (lf 119307817394327)) (node (lf 11216124835161333678124) (lf 131952670539816) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 44535120437257) (lf 1008928926440472734)) (node (node (lf 6375596055) (lf 3522841) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184567) (lf 128657222615126) (lf 136902151184567) (lf 136902151184567)) (lf 15906480325) (lf 131407277777095)) (node (node (lf 15369281699) (lf 3490115) (lf 15369281699) (lf 15369281699)) (lf 1564735) (lf 186923151433748) (lf 59930565189709))) (node (node (node (lf 10537312403) (lf 141303419314385) (lf 10537312403) (lf 10537312403)) (node (lf 3288703013) (lf 3539313) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 53332555767837)) (node (node (lf 32437673631771) (lf 1157563659344150720) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840787) (lf 1490998) (lf 3959840787) (lf 3959840787)) (lf 114912455598217) (lf 123710025113761)) (node (node (lf 53328528793629) (lf 3162407) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638710399027) (lf 136354475212896) (lf 34638710399027) (lf 34638710399027)) (lf 14966989007) (lf 136904835915977)) (node (node (lf 10846928735012546469922) (lf 3195211) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 105015911309487) (lf 1540282755446259734) (lf 132507057873101)))) (node (node (node (node (lf 40134926082057) (lf 1957999) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 3440987) (lf 31339370061863) (lf 31339370061863)) (lf 141300197744829) (lf 136904298930389)) (node (node (lf 87421443301523) (lf 141303956185273) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719399) (lf 3441021) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 139103322218653)) (node (node (lf 1286173) (lf 3178765) (lf 1286173) (lf 1286173)) (node (lf 11437260579116744491030) (lf 128655746220096) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 123708011454617) (lf 3162419) (lf 123708011454617) (lf 123708011454617)) (node (lf 104466155389082) (lf 138555109113976) (lf 104466155389082) (lf 104466155389082)) (lf 114912858317001) (lf 61030211084387))) (node (node (node (lf 385055) (lf 131407411994799) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 3375461) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545776) (lf 52233044189211)) (node (node (lf 18143619768329) (lf 68726792364093) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226791) (lf 136349643374616) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 12913153249393756454942)) (node (node (lf 14832378013) (lf 3227925) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136281) (lf 123159530176596) (lf 66524279136281) (lf 66524279136281)) (lf 7315529805) (lf 129757943210148)) (node (node (lf 11476983971) (lf 3277119) (lf 11476983971) (lf 11476983971)) (lf 12685107357) (lf 1794261) (lf 131407411765419))) (node (node (node (lf 10403094675) (lf 141303419363565) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 3342701) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 1810525)) (node (node (lf 101715094446217) (lf 141304224751857) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607919) (lf 102266795671606) (lf 132504104607919) (lf 132504104607919)) (lf 1477224663142137864) (lf 53332690051105)) (node (node (lf 10805829783) (lf 3490079) (lf 10805829783) (lf 10805829783)) (node (lf 12953526441) (lf 1753174) (lf 12953526441) (lf 12953526441)) (lf 5436465227) (lf 130857454854342)) (node (node (lf 15369347237) (lf 3162439) (lf 15369347237) (lf 15369347237)) (lf 35738356211759) (lf 14564368581) (lf 68727060930661))) (node (node (node (lf 117108525703317) (lf 9445818464107210014896) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234853) (lf 3473779) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 68725718556701)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416491669) (lf 117660227125306) (lf 12416491669) (lf 12416491669)) (lf 128107132035209) (lf 141302345474257)) (node (node (lf 35736342732825) (lf 3408169) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064487963) (lf 128658162139236) (lf 33539064487963) (lf 33539064487963)) (lf 16040714443) (lf 132506789388489)) (node (node (lf 100616656707747) (lf 3211601) (lf 100616656707747) (lf 100616656707747)) (lf 864796144299262110) (lf 1540282755446259734) (lf 130307900350637)))) (node (node (node (node (lf 110512261243017) (lf 62129856897103) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 3342685) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691323553) (lf 136903762026649)) (node (node (lf 118208171548823) (lf 140754200363192) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243499) (lf 3383707) (lf 4228243499) (lf 4228243499)) (lf 47834057990211) (lf 8265136760400524181660)) (node (node (lf 4093911069) (lf 3293453) (lf 4093911069) (lf 4093911069)) (node (lf 105015642742935) (lf 1572928) (lf 105015642742935) (lf 105015642742935)) (lf 129206509461699) (lf 59930162520133)) (node (node (lf 1008911880453079192) (lf 3408183) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723839311931) (lf 132505178595529) (lf 59930565173291))) (node (node (node (lf 1695903) (lf 1080995317645164718) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 3506533) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 12765696389844702937114)) (node (node (lf 10330428896601853558792) (lf 14020088513050138345532) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737416622121) (lf 102265856147496) (lf 35737416622121) (lf 35737416622121)) (lf 963883583378350274) (lf 123710025195679)) (node (node (lf 8117414157133615939732) (lf 3211543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279021593) (lf 131955623329876) (lf 66524279021593) (lf 66524279021593)) (lf 14027432139) (lf 1892455)) (node (node (lf 55528357404707) (lf 3408193) (lf 55528357404707) (lf 55528357404707)) (lf 12953559213) (lf 1761475) (lf 129758144315562))) (node (node (node (lf 1269907) (lf 132507192074417) (lf 1269907) (lf 1269907)) (node (lf 129205167022243) (lf 3309935) (lf 129205167022243) (lf 129205167022243)) (lf 46734143692867) (lf 53332555816989)) (node (node (lf 6789122479188201341064) (lf 141304224686273) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607913) (lf 117659958689846) (lf 132504104607913) (lf 132504104607913)) (lf 110514274869385) (lf 1585320401457348640)) (node (node (lf 12819095707) (lf 3244321) (lf 12819095707) (lf 12819095707)) (node (lf 16711622825) (lf 131956025983066) (lf 16711622825) (lf 16711622825)) (lf 5302214727) (lf 130857387475110)) (node (node (lf 30239321546787) (lf 3342663) (lf 30239321546787) (lf 30239321546787)) (lf 11732417495893935570990) (lf 121510599237829) (lf 68727060930605))) (node (node (node (lf 1237015) (lf 9445818463007429755056) (lf 1237015) (lf 1237015)) (node (lf 11611234469) (lf 3375481) (lf 11611234469) (lf 11611234469)) (lf 125908377182403) (lf 123709890977997)) (node (node (lf 87421711769747) (lf 3260675) (lf 87421711769747) (lf 87421711769747)) (node (lf 12349374612) (lf 126456320278586) (lf 12349374612) (lf 12349374612)) (lf 8560262138234951729288) (lf 9445746397716005191888)) (node (node (lf 10625612834976808796184) (lf 3522857) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 94905178124558541550665754) (lf 1867876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8781650092566125297862) (lf 128108474212521)) (node (node (lf 127005875314855) (lf 3424597) (lf 127005875314855) (lf 127005875314855)) (lf 35738356162593) (lf 14967038103) (lf 132507057823949))))) (node (node (node (node (node (lf 548899) (lf 139104127590573) (lf 548899) (lf 548899)) (node (lf 819750800968704162) (lf 3408215) (lf 819750800968704162) (lf 819750800968704162)) (lf 11806208975238779568160) (lf 123709622509769)) (node (node (lf 47832447000599) (lf 2039929) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906250925) (lf 3506553) (lf 15906250925) (lf 15906250925)) (lf 954875284611965122) (lf 121510733455517)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307680279) (lf 1523770) (lf 34638307680279) (lf 34638307680279)) (lf 58829979639883) (lf 9445746396616225063072)) (node (node (lf 123705863954589) (lf 3457325) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559963) (lf 131957099724906) (lf 105016045559963) (lf 105016045559963)) (lf 53331750395977) (lf 9150666052579048063176))) (node (node (node (lf 630813) (lf 13503516619794991923246) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 3375457) (lf 101716705222823) (lf 101716705222823)) (lf 106115557105825) (lf 9150593986187843240136)) (node (node (lf 819742003801809042) (lf 8389615707) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11879702699) (lf 116558433779736) (lf 11879702699) (lf 11879702699)) (lf 12027736546106405347394) (lf 53332690034775)) (node (node (lf 85837127663781805736280084) (lf 3260687) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465886920854) (lf 128656283091016) (lf 104465886920854) (lf 104465886920854)) (lf 1053962173398212802) (lf 1603336999258325028)) (node (node (lf 3422855203) (lf 3211577) (lf 3422855203) (lf 3422855203)) (lf 11658630518499585654812) (lf 132506252353737) (lf 109411845445267746617638954))) (node (node (node (lf 1812111379) (lf 62129722499121) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 3506535) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 14832853147)) (node (node (lf 101715094462613) (lf 141304224522429) (lf 101715094462613) (lf 101715094462613)) (node (lf 62126769446957) (lf 125355600674856) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 1008928926708973774)) (node (node (lf 2080595991) (lf 3424537) (lf 2080595991) (lf 2080595991)) (node (lf 16711622839) (lf 123159664394326) (lf 16711622839) (lf 16711622839)) (lf 14832771277) (lf 1612349146651181094)) (node (node (lf 125905424130211) (lf 3547567) (lf 125905424130211) (lf 125905424130211)) (lf 16980091053) (lf 1744981) (lf 62129722712141))) (node (node (node (lf 1243008891927830546) (lf 141303419347153) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 3288703019) (lf 3457393) (lf 3288703019) (lf 3288703019)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 7969822190145161560200) (lf 141303419248833) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691405347) (lf 131953610063926) (lf 3691405347) (lf 3691405347)) (lf 128106595147913) (lf 123710025212065)) (node (node (lf 8191210140627843104918) (lf 3227941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614182553) (lf 126458870415456) (lf 136901614182553) (lf 136901614182553)) (lf 7449862223) (lf 136905372803303)) (node (node (lf 56628003266595) (lf 3490121) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405471) (lf 1761367) (lf 110016824868412175078228012)))) (node (node (node (node (lf 1597603) (lf 9298240007368015970476) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652258) (lf 3539287) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691421881) (lf 119311441666201)) (node (node (lf 47832447049751) (lf 25233924152) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707709976289488486564) (lf 3375485) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276964864197) (lf 139103322218709)) (node (node (lf 120409073868947) (lf 3178761) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835947542) (lf 123158187999296) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12175328519692063703115) (lf 6778806307)) (node (node (lf 106113677893785) (lf 3178801) (lf 106113677893785) (lf 106113677893785)) (node (lf 104466222637210) (lf 136355548954736) (lf 104466222637210) (lf 104466222637210)) (lf 12396644407632502292552) (lf 9150666052579047833768))) (node (node (node (lf 1679517) (lf 132507192058063) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 3490145) (lf 128104984289445) (lf 128104984289445)) (lf 141300197695665) (lf 9150593986187843141784)) (node (node (lf 1253401) (lf 8255135803) (lf 1253401) (lf 1253401)) (node (lf 11745452199) (lf 126454038577176) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 53332690001951)) (node (node (lf 14832345243) (lf 3391763) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023607) (lf 1638472) (lf 66524816023607) (lf 66524816023607)) (lf 7315497035) (lf 128108474179749)) (node (node (lf 6644129827) (lf 3506491) (lf 6644129827) (lf 6644129827)) (lf 106115557187741) (lf 1080987069898670280) (lf 131407546245323))) (node (node (node (lf 3422773267) (lf 13577312605488510795824) (lf 3422773267) (lf 3422773267)) (node (lf 129204361732267) (lf 3457387) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 122610245001371)) (node (node (lf 88520954912905) (lf 140754468700348) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783085) (lf 136350717116456) (lf 106114751783085) (lf 106114751783085)) (lf 1477224663142154308) (lf 1004422578034032798)) (node (node (lf 6375858207) (lf 3162395) (lf 6375858207) (lf 6375858207)) (node (lf 101717107875993) (lf 131955757547606) (lf 101717107875993) (lf 101717107875993)) (lf 15906611405) (lf 131407277777063)) (node (node (lf 11611218085) (lf 3178821) (lf 11611218085) (lf 11611218085)) (lf 35738356244535) (lf 186922681532436) (lf 59930565189677))) (node (node (node (lf 117108525670547) (lf 141303419314353) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094042157) (lf 3359091) (lf 4094042157) (lf 4094042157)) (lf 11953868503918762827842) (lf 68725987057741)) (node (node (lf 50029859676187) (lf 1157563658807279808) (lf 50029859676187) (lf 50029859676187)) (node (lf 11289668611578869858322) (lf 105565599039546) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 128107668906181) (lf 123709890961617)) (node (node (lf 35736342749209) (lf 3211559) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638710399019) (lf 138553498501216) (lf 34638710399019) (lf 34638710399019)) (lf 16040730831) (lf 136904835915945)) (node (node (lf 10847144907794660253730) (lf 3244363) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 105015911309471) (lf 188022797295638) (lf 132507057873069)))) (node (node (node (node (lf 145138219417609) (lf 62129856929895) (lf 145138219417609) (lf 145138219417609)) (node (lf 31339370061861) (lf 3490139) (lf 31339370061861) (lf 31339370061861)) (lf 106115691389105) (lf 123709622493337)) (node (node (lf 100615582834835) (lf 141303956054201) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228259887) (lf 3473789) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 139103053717709)) (node (node (lf 1946378261) (lf 3195149) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091751) (lf 131954281152576) (lf 105015777091751) (lf 105015777091751)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 864779649745649816) (lf 3227955) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1548349) (lf 2031736) (lf 1548349) (lf 1548349)) (lf 123709085573325) (lf 61030211084363))) (node (node (node (lf 647199) (lf 1080995317913796814) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 3391845) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 12765696389844770185290)) (node (node (lf 31337759301641) (lf 1711436586065690716) (lf 31337759301641) (lf 31337759301641)) (node (lf 16040452263) (lf 138548666662936) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 12913153249393488019486)) (node (node (lf 12684861589) (lf 3277077) (lf 12684861589) (lf 12684861589)) (node (lf 35737953443865) (lf 125358553464916) (lf 35737953443865) (lf 35737953443865)) (lf 6241755205) (lf 127558718357668)) (node (node (lf 93469629776035) (lf 3326271) (lf 93469629776035) (lf 93469629776035)) (lf 16980091067) (lf 1745091) (lf 130857723322570))) (node (node (node (lf 1220755) (lf 132507192107217) (lf 1220755) (lf 1220755)) (node (lf 102816082649251) (lf 3162479) (lf 102816082649251) (lf 102816082649251)) (lf 1630403) (lf 53332555817045)) (node (node (lf 119309428007061) (lf 141304224751841) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751766697) (lf 105565330604086) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614661) (lf 53332689952801)) (node (node (lf 12819112095) (lf 3522847) (lf 12819112095) (lf 12819112095)) (node (lf 12953526425) (lf 123159932829786) (lf 12953526425) (lf 12953526425)) (lf 5436465223) (lf 130857454854310)) (node (node (lf 1026915284316102818) (lf 3211591) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356211743) (lf 14832804037) (lf 62129722662989))) (node (node (node (lf 14295441557) (lf 8892402629997261095088) (lf 14295441557) (lf 14295441557)) (node (lf 7315365933) (lf 3506547) (lf 7315365933) (lf 7315365933)) (lf 117111478853827) (lf 105180088500219139439820828)) (node (node (lf 50031738707987) (lf 3195139) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684927125) (lf 119859250413626) (lf 12684927125) (lf 12684927125)) (lf 8560262142083443769540) (lf 123709890896033)) (node (node (lf 53328528777241) (lf 3424553) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576115739) (lf 131956697071716) (lf 34638576115739) (lf 34638576115739)) (lf 14966972615) (lf 132506789388457)) (node (node (lf 127004935774371) (lf 3342673) (lf 127004935774371) (lf 127004935774371)) (lf 864796144030826654) (lf 14564384967) (lf 139104127639757)))) (node (node (node (node (lf 11275534473) (lf 62129856897071) (lf 11275534473) (lf 11275534473)) (node (lf 10920724719606218145800) (lf 3162463) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744801) (lf 136904298930377)) (node (node (lf 118209782161559) (lf 140754200232120) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243495) (lf 92369177608216) (lf 4228243495) (lf 4228243495)) (lf 56630151012419) (lf 9298167940976811344028)) (node (node (lf 6241394717) (lf 3326221) (lf 6241394717) (lf 6241394717)) (node (lf 104465954168998) (lf 116561655005256) (lf 104465954168998) (lf 104465954168998)) (lf 129207314800843) (lf 55531981545509)) (node (node (lf 1008911880453062808) (lf 3424567) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723570860077) (lf 132506252353743) (lf 61030076801099))) (node (node (node (lf 1695919) (lf 1076488969238724782) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 3359079) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 14967087323)) (node (node (lf 10330428900450345598984) (lf 14020088513050138345532) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 62125695688745) (lf 105564391079976) (lf 62125695688745) (lf 62125695688745)) (lf 1035941177416278210) (lf 123710025162959)) (node (node (lf 1302559) (lf 3227927) (lf 1302559) (lf 1302559)) (node (lf 11511056563710617518104) (lf 136353669906516) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 13758980293) (lf 61029808365639)) (node (node (lf 55528357437477) (lf 3440961) (lf 55528357437477) (lf 55528357437477)) (lf 12953559197) (lf 1761427) (lf 130857655943338))) (node (node (node (lf 1220629) (lf 141303419363505) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 3342703) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 51133398294605)) (node (node (lf 7969714099905612644488) (lf 141304224555201) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 864788446912544936) (lf 123157516910646) (lf 864788446912544936) (lf 864788446912544936)) (lf 119311039013063) (lf 12986944728738600452128)) (node (node (lf 14966579355) (lf 3277089) (lf 14966579355) (lf 14966579355)) (node (lf 16711622809) (lf 136354072559706) (lf 16711622809) (lf 16711622809)) (lf 6375989323) (lf 132506789404901)) (node (node (lf 56627600613411) (lf 3375433) (lf 56627600613411) (lf 56627600613411)) (lf 11732417495893935505438) (lf 121510599237781) (lf 68726792429645))) (node (node (node (lf 30238247673875) (lf 1007715) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992683) (lf 3408249) (lf 12684992683) (lf 12684992683)) (lf 117111747322053) (lf 139103322218715)) (node (node (lf 102815008792731) (lf 3326211) (lf 102815008792731) (lf 102815008792731)) (node (lf 12617810068) (lf 128655343566906) (lf 12617810068) (lf 12617810068)) (lf 8560262142083443769480) (lf 8302034753247350751392)) (node (node (lf 10625756950164884652056) (lf 3162411) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 94905178124558541550600218) (lf 128658296356966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1712209) (lf 136905372803273)) (node (node (lf 100617059360931) (lf 3473749) (lf 100617059360931) (lf 100617059360931)) (lf 35738222010417) (lf 14430036119) (lf 132507057823917))))) (node (node (node (node (node (lf 141841429446674) (lf 9298240007368016167116) (lf 141841429446674) (lf 141841429446674)) (node (lf 1035923583082487970) (lf 3424599) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 11806208975238779502624) (lf 136904298930391)) (node (node (lf 30238650327059) (lf 3080313) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992677) (lf 3539321) (lf 12684992677) (lf 12684992677)) (lf 1026932878649893058) (lf 139103053766861)) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (node (lf 30239992635415) (lf 109964048269376) (lf 30239992635415) (lf 30239992635415)) (lf 58829979607107) (lf 6913040483)) (node (node (lf 106113677910169) (lf 3506477) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399583387) (lf 136355146301546) (lf 103916399583387) (lf 103916399583387)) (lf 62127843418185) (lf 9150666052579048063144))) (node (node (node (lf 630829) (lf 132507192090855) (lf 630829) (lf 630829)) (node (lf 97318121824393) (lf 3408225) (lf 97318121824393) (lf 97318121824393)) (lf 141300197728433) (lf 8265118743802991411352)) (node (node (lf 963857191877664914) (lf 8389615675) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11879702695) (lf 117657945423896) (lf 11879702695) (lf 11879702695)) (lf 12027736550504854511682) (lf 53332690034767)) (node (node (lf 10805813403) (lf 3293455) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 131954818023496) (lf 1515577) (lf 1515577)) (lf 1679437) (lf 1603340847750348836)) (node (node (lf 2886000675) (lf 3359035) (lf 2886000675) (lf 2886000675)) (lf 11658900734477227884572) (lf 1008921229322191048) (lf 109412288176133265261412394))) (node (node (node (lf 3422724115) (lf 1657386792662171728) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 3359083) (lf 58827831861283) (lf 58827831861283)) (lf 6644359235) (lf 121510733373595)) (node (node (lf 119307280507029) (lf 139104127525053) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446953) (lf 126455112319016) (lf 62126769446953) (lf 62126769446953)) (lf 40136939708425) (lf 1008928926708973726)) (node (node (lf 6375596059) (lf 3473689) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719529) (lf 125358687682646) (lf 106115288719529) (lf 106115288719529)) (lf 15906513101) (lf 1612345298024710182)) (node (node (lf 11611185315) (lf 3391811) (lf 11611185315) (lf 11611185315)) (lf 16980091037) (lf 51132995510293) (lf 62129722712109))) (node (node (node (lf 1243039678521843730) (lf 141303419347121) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 3020251173) (lf 3482023) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 53332555767885)) (node (node (lf 1269787) (lf 1157563659344281824) (lf 1269787) (lf 1269787)) (node (lf 3691405331) (lf 136351656640566) (lf 3691405331) (lf 3691405331)) (lf 119311039013061) (lf 141302345490649)) (node (node (lf 1318945) (lf 3309861) (lf 1318945) (lf 1318945)) (node (lf 9150449853405433495704) (lf 128657893703776) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14027448523) (lf 132506789404873)) (node (node (lf 56628540137507) (lf 3539273) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372719) (lf 52232641372183) (lf 132507057873125)))) (node (node (node (node (lf 13020446866) (lf 9298226494919463764140) (lf 13020446866) (lf 13020446866)) (node (lf 1384489) (lf 3359067) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 136903762043033)) (node (node (lf 10256632915856673923090) (lf 25233924152) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1433647) (lf 3391869) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 123709890928797)) (node (node (lf 837756402579759250) (lf 3211529) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437233557518980268054) (lf 125357211287616) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 123705863938201) (lf 3211569) (lf 123705863938201) (lf 123705863938201)) (node (lf 855787295844155546) (lf 138554572243056) (lf 855787295844155546) (lf 855787295844155546)) (lf 12396716465226540220488) (lf 9150666052578913616040))) (node (node (node (lf 1679533) (lf 132507192058031) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 3514795) (lf 128105521160357) (lf 128105521160357)) (lf 141300197630113) (lf 1794139)) (node (node (lf 18143619768341) (lf 2072701) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226795) (lf 128653061865496) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 52232909938767)) (node (node (lf 10805813397) (lf 3178773) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 117661971955796) (lf 31339772715033) (lf 31339772715033)) (lf 5436448837) (lf 130307497435301)) (node (node (lf 11208532131) (lf 3522875) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 1080987069898653896) (lf 131407546245291))) (node (node (node (lf 10109040946669330530323) (lf 1657386792661942320) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 102815948431523) (lf 3195245) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 14698504347)) (node (node (lf 101715631349909) (lf 139104060407996) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783081) (lf 138549740404776) (lf 106114751783081) (lf 106114751783081)) (lf 1477220814650114056) (lf 1843297)) (node (node (lf 86441664369572614550798358) (lf 3277083) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614297257) (lf 136353804124246) (lf 136901614297257) (lf 136901614297257)) (lf 8707854109071898132676) (lf 128108608413863)) (node (node (lf 125905692598437) (lf 3227973) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 1531274456545656852) (lf 68726792478797))) (node (node (node (lf 14295408787) (lf 141303419117745) (lf 14295408787) (lf 14295408787)) (node (lf 7315267629) (lf 3391859) (lf 7315267629) (lf 7315267629)) (lf 11953940561512800755778) (lf 68725987057693)) (node (node (lf 50029725442067) (lf 1157561459784024256) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685090981) (lf 109963645616186) (lf 12685090981) (lf 12685090981)) (lf 128106595131529) (lf 141302345474265)) (node (node (lf 53328528793625) (lf 3227943) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638710399003) (lf 1835104) (lf 34638710399003) (lf 34638710399003)) (lf 13893198023) (lf 128108608430249)) (node (node (lf 10847144912193109418018) (lf 3342667) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 864796144299327662) (lf 188022327394326) (lf 139104127639781)))) (node (node (node (node (lf 145140366901257) (lf 62129856929871) (lf 145140366901257) (lf 145140366901257)) (node (lf 26940786647049) (lf 3178845) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389089) (lf 136903762026697)) (node (node (lf 118207768879251) (lf 136904835801273) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 3506557) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 139103053717661)) (node (node (lf 6241361947) (lf 3244301) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091735) (lf 136352327729216) (lf 105015777091735) (lf 105015777091735)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 1008894837821505688) (lf 3277107) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738222026797) (lf 2064508) (lf 35738222026797) (lf 35738222026797)) (lf 132505178595533) (lf 61030211084331))) (node (node (node (lf 148439304618014) (lf 1080995317913796782) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123428) (lf 3424613) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 12765696389844770185242)) (node (node (lf 18143619751945) (lf 1711436586065690684) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040583343) (lf 1245208) (lf 16040583343) (lf 16040583343)) (lf 127008023044291) (lf 123710025195735)) (node (node (lf 14832345237) (lf 3326229) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023593) (lf 126458065109076) (lf 66524816023593) (lf 66524816023593)) (lf 7315497029) (lf 129757741613220)) (node (node (lf 1351717) (lf 3350935) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 1745043) (lf 130857723322538))) (node (node (node (lf 10403111059) (lf 141303419363561) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 3211631) (lf 129204361715875) (lf 129204361715875)) (lf 1663171) (lf 53332555817037)) (node (node (lf 101715631349897) (lf 141304224751809) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030833321) (lf 109963377180726) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125765) (lf 53332555735073)) (node (node (lf 14966595743) (lf 3178785) (lf 14966595743) (lf 14966595743)) (node (lf 16711688377) (lf 125358956118106) (lf 16711688377) (lf 16711688377)) (lf 6376005711) (lf 1071984270166769830)) (node (node (lf 1368103) (lf 3227975) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 14832803989) (lf 62129722662957))) (node (node (node (lf 14295474325) (lf 9445818464107209818288) (lf 14295474325) (lf 14295474325)) (node (lf 90673421238059478307651620) (lf 3539315) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125907571876035) (lf 105181121531399715726917660)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12617973924) (lf 123157785346106) (lf 12617973924) (lf 12617973924)) (lf 7969930299079227113608) (lf 123709622460577)) (node (node (lf 53330676293661) (lf 3457321) (lf 53330676293661) (lf 53330676293661)) (node (lf 94902964506261946789871642) (lf 136354743648356) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16040714439) (lf 136904835899593)) (node (node (lf 100617059377319) (lf 3375445) (lf 100617059377319) (lf 100617059377319)) (lf 860289795624386718) (lf 14564384919) (lf 139104127639725)))) (node (node (node (node (lf 13423018121) (lf 61030076833871) (lf 13423018121) (lf 13423018121)) (node (lf 10920724719606218129416) (lf 3244383) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557171377) (lf 123709622395033)) (node (node (lf 100615985488019) (lf 136904768684216) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468967) (lf 100065759117336) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 9298154428528259072156)) (node (node (lf 4093878293) (lf 3162383) (lf 4093878293) (lf 4093878293)) (node (lf 104465954168982) (lf 123158724870216) (lf 104465954168982) (lf 104465954168982)) (lf 129207314768067) (lf 59930162274341)) (node (node (lf 1335331) (lf 3473719) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 123709085556937) (lf 61030076801067))) (node (node (node (lf 13825851550) (lf 1974385) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034107016) (lf 3408231) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 122610379350219)) (node (node (lf 10330428900450345582600) (lf 1711436585126035516) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62126769446959) (lf 109962437656616) (lf 62126769446959) (lf 62126769446959)) (lf 1035945575462789314) (lf 123710025162911)) (node (node (lf 2214846487) (lf 3277079) (lf 2214846487) (lf 2214846487)) (node (lf 12953526455) (lf 138552693194836) (lf 12953526455) (lf 12953526455)) (lf 14832738507) (lf 56631493189671)) (node (node (lf 1315075283132653602) (lf 3473729) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 16980123837) (lf 1794243) (lf 1941613))) (node (node (node (lf 46730922074131) (lf 141303419347177) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 3375473) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412128323) (lf 68725718605909)) (node (node (lf 7969822190145161576596) (lf 141303956250849) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1080961229026328744) (lf 125356540198966) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 128107132035271) (lf 1585320401457250336)) (node (node (lf 12819095703) (lf 3326241) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 138553095848026) (lf 106115288604825) (lf 106115288604825)) (lf 7449731147) (lf 136904835916005)) (node (node (lf 30239724216359) (lf 3408201) (lf 30239724216359) (lf 30239724216359)) (lf 11732412989545260630046) (lf 119311307415701) (lf 68726792429613))) (node (node (node (lf 47830433718291) (lf 1007667) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906218155) (lf 3424633) (lf 15906218155) (lf 15906218155)) (lf 125907840344261) (lf 123709890977949)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442385556) (lf 131953878499386) (lf 103366442385556) (lf 103366442385556)) (lf 8560262142083443753096) (lf 9445746397716005191840)) (node (node (lf 10625756967207516225564) (lf 3195179) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 94905178115550791936065562) (lf 131956831289446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 53331750412361) (lf 136905372803241)) (node (node (lf 127005338427555) (lf 3490133) (lf 127005338427555) (lf 127005338427555)) (lf 35738221944865) (lf 999917878962077846) (lf 139104396091597))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x360e5f78722975b220c5d6888c9b0308043ad4d7f84021d624e1c67d1199242648489c29afb19a42e58d7b996222f26bcc0851aef0b8c1864baf975e28da6bac34505ed35ce2c588469ae3162c4284d6f89321d1a6b6c33f087535ae23387209ad302141e6830c9acf078c3a347cb8e121f2c235872093331d94469889a9283266454d89409acb228c3e488b69ac71c246b0c7c10e41357e003896d11eb2a2c47a4d5d82ee248649080369ab702142f747ab84e209ac205452d8f561e8c29685089ab305c41ea8408921728f44858a7b110d355e0db87bf182935560fd83249227244c0144d53992622e26a8ca050bdd2ec65d88a7e9a9f11a43904d4d88d2341c39048f398aa1c82478c8f311e1352e24c85e89a932ec44fd4d459a8a2a126a3ca971a8b31642e54c9399262a4a6a1c8b5120324045474d418e422ec451b4d3f88d21c8451c85c89a7b090c12386370c6a03c407a8d3b8a0e140c5e249e9951227a269cc44f0a7a122a18cc1af06320bea69bc8cd11961a5c6594cb58b4632d269ac1fb047931761e18c5c9a67151c2a187309a6320bc0ff87549a5f0d1c18e4d2d9a5a1a4440188c89a5b31ec46488cb0d263172677c4b919dd34ae2a680310d26203a694c5490909349e051803e9a4b1d4c691c759105e0812690c5490915347e41788789a37345c40188051a35347668b88010ffe346e5ea80311a330f0c4664d179192232c1e08bd49a2b004c05f4d1396a6180c5a04d1182a6057c21b4bd58d122f52687c35f0326038a686c61f0e05342e1df82f89a1312c43a94bff905e2ffa64cc1330a9a3262683cbef110d341643d8d03855621c2680c289006133fe51386da9203240467eca7d110d33ee0e18cf983e208ea67bc1f3064133d6648888693c7299c4f14cf38d7a33c625785fe99df20b43a94ced8f7e1cc2675c201064133a635286da99cf314453e4ce5850e00c2671c35d113933861ae889a99bf31442e84cdd83ae0c82501c90b140617a24b8ccd912e1281e5408a0699b72f5c2f44cd99536280a66bc2c7043d335660d8a329367249452c89b299a707443ba873299a316542a74ccf8e1e333624c8742999707443ba87e70e6531961a98c64943b2a2450e4cc987520bda511c35305b610c2494ca2311ff00dc47f8928998f162c36f4cc5947a2a6c4ee4cc38d4a18da4fcc9f91522289a660c345113d32fe3fd8030997b0efc466497b921225ea4baca8112e932ee0b182b307e532e662a8c16996f12043984cb58ff621ea659c7ff193132c65d789fa995f1c1c3a14cad8e0e1d1a655c3e1063d32a60fd8754994f28d44b94ca589661d4a651c2b3007d240e4818a2893ff27fc45c8907152d32863b28898993f0d1444e4c9d86ae227264dc9df146b2a4451a4c99900200c264bca85129328bc4a44c958efa22624dcc999153626e2649c8891923240c53f494d95122532647ca7f150226f2646c783189d322e0b183f499131f4c60a4c87877e0cfc21a4c8585b610e2641c3b5071932065418a430e8931fe241803098fb0d1418f4977873622e2482c90512ed31ee402803098f31db463bc361113531d653e8c7395222a3a638c901151e22e2637c60711c62262636c603113d31ae1ab889a98d3240451f4c67867e0c7a612cc250435319616d843a98c70d8416d823c98c327e44808c5f94fa222a62ec3c10061316e1a0832098b3241c4ff4c5791ae227262ac5cd147328e453389fc98a7277c628ca9113f1313e1ad889e989b0d4c0e8823698971d0c624cc1b14f5311e5f7888c988b29fc5408a629887196445c4c41892e1d0a61fc9e314ce2a0a4b7ca7912dd30f646b8c3b8696226a4d3c90b134d3096612897692f327944bc4c398ebe22624f2c90713c930de3f788ca986b185c44c4c33894217a42b2874298630d5c470889a985f12cc3ac4c2d9246275e53c89d698571c3c4414c298d5e309e25085e8984b2414541888c98470d141904c2191be226260fc4b30ed61d6260ec4a10e1e207c3a14c1b953628f260cc5490061305e2348724982b1c1c3914c1385fa30461de83bb0061303e454888297e314fc5f84c0d85220922605c9e915122732604c7350e66152c3fe8030980f1cd4399854b09092fe62bb8bf8980b096c3de4c038e121f043d14c0183ea1db43ac4bff905a00fa5fec7090f921e825fdca8d148f2a6c5234bf9856e00fa5fbc54104fe00c25fac21917e728f454d897097e315044644bef946a2a4453e4bed811a022c5f44beb933e290e5338a4297d3079c0f48bb5976a001a5f3c05d0b952f960db873697c70f941c64be1920a28e25efc08506192f7623485c897b7078c1854bd797ae280a5ecc90113f2172a5ebc90b13ed2f56343803097a70ee45dc4bd187720edc0184bcf8f6e1ef41458bcd8a8200c25e5c2b3036924864908915805223de47b8914979320543a248f191e2001a5e3c51f0f752f16003802911e22a244894bc3800e27c454488f097830c2c5dfca7b177b2a6c4cc4bbb923e2a244f84bb98fee1fd40184bb787520e325dac03711ea2a2c4904bb3924200da5d8c8b5175f240c5494bad94da2a6c53d4bab889e1ed25d4c5bb174f16f40074ba583ea1d625d1c1fb0eb12e860e182fa97370cb44454b9997322e6c0e88b9f95aa2e7619b8ab897372e64198832d03a22af25ccc32705ed) (q (ReplayFast.packedGroup 6 0x296448c48fd94b223f247dca5911f524b653c892c91f329e447c496594f2259249eca79127924ce53c8932922329e448849cb9516293a4e4ca8b13d525fe545897e92c72a2c4b14931951624c24a8ca8912a125f6544897c92d72a244b54939951224e24c4ca811311271e5488e3c92ab2a444aa404f9522013a4e2ca91142126a654889a8930f2a6c4c3491d953624724d7ca9b141d09de4e28276829f27140a74997938a26ba4a5c9c51295254e5178952924b28bc4924125945e04924caca2f1429264e5178a0a8897299c225492794ce249a441ca771105262e53a8882931329c4441498794da220a4c2ca731105112e4e4844a92ab271c22549539396112a176c99705d925464c982ec925b265417642a393160a8a13bc98904ed24ae4c38276924f261413b414f92aa053a492c953029d04964a88124809f24b4027491d9256013a01bc927006d24664928036805324740144917922e00a247ec9190051001e47e800691f723ec00348f991f2001a69ec8ab1a79303e3848c0e9c2f1f4c70b4cd58e0e335268ec8db1a3939463838e509dbb20546674e9986ca3a62749c77918ed39361b28e9286930d247264bfd91462ff26d9c7771b653a6e46b8e9a9db70d5c6644e8586a63a12606c265181938ce29e8e329db31de444f4ed78386073412f4ed591020b940df87229da709e41704ed18036038a767c51d0f753b3625c875a98571c0437d81930c5529be5488a6f18553b2e3f488ca9d9321cc2b6887a9d8f147441887b49d8b006c27e4a4d94ce2932761c4b30c0a13d2760ca8f11153afe00d80e49d7b075c247875894932a445244ebb88fe1ce275cc7f10f6a14f43984a8f951e29f275bc15d071932664658c9911993ad63f587ed00613ace129838a923f247c01b4eb18a261ed2757c27f04bd3ab60b386e088e31344269843f08e13aae150829f06153aa60d8838a9d4f041c1c6491b8052288448d4107820e003a752c8a31d471f0c45b4ea18cb22cc24d9c8730a8e21e24c7c9b3006d23d647a800691ef0b2401488f7131d273e53c89ce9d3f0a54149830a9d3b09641c54e9b875e232a74cc7830c46228274bc01b01b53a560d9838a9d27006c31180e29d23229432c88b4951f2a4454788b69d1f09ec1c54e8d83ce1c4c3a24e8b8b3e1bf21eec81b103a00dc4d983dc9d13163c5ddcbbb006d3a1e12d838a9d0b07446644e8382a2049c0cb4e818316042c0b24e7f88b239f62be84f69cf71de444d4e79872a22da73bc7d31ce537364238a3d9b9a28f273ac8e50b4a21e2739c849116e39c66398a609cdf11fc3984e6d87260e2c0958bce997f00dc48f890c90131ff465f4807900e00bc4044e6b9146300a4e9ca8913a539a60fd831c9ccf080419243f1805a00ac40543ef87e200e41f74e65952628a433788b902361b6a731c4bb0ad215dc43a4e6187da2fe272fc6970d2a00c272ec6910d2600c272dc6ab0dbe39662aa85e89caf108c209831c9cab058c1f94e538b1620543e188469ca3222462487469c9f0bec17b813500f139361f48099063d392e57e839b162539262a385a69c8f1c1c69f4e458652390e1718e41879a0c2a71fc77f1b1138f653788829c77182c64a4e398ee21ce2607c469181e1c845f08a729c6f194422b85229c6b1c1c3848b7c923f2a2448f4e33889e148a66ac74319aa1c826d0c8831b4217a252aca8914a938b62478e2c9c6300dc047892514b224fa717c5c914721c92716c07b0bdd38ae70285e89c5311a42668c530b91389e3eb87229c4b02bc2e54e2391461f2445a4e21858e214270fc2f30e6938763e984691c3722d465885c893f72a044fd4e1990fa22d270bc8b5175e1c8a51bca81146d251654089449c2b23846504e13858e10224f0ca8113c1268e4e289a29c231c1c3e98d4e9c1f11a42e84e0d86be10c26ffca911bfd382e1e584089c131264703c5e90e8638165218a08937f29944df4e0383ea1d526ddc3531b7538063af87549bff2a3c45a4dfd9b2a223a6fdc48f0bd129965338a649bf312646fbc58b099937d64438ce70b9137ce51285e89be307443b187349bdf002400685c29bdb2ef44fb4deb8ee621ea6f4c7630e61379e18487489bcb0c345f6830a9247248c01b4de3893217ba625cc4b110d37864808dda9bbf1d743984ddd902621da516ca2f1459376e45187c311692fee5fd87a29bb331d445f4dd78fa61c826eac1791b26374e51286da92ef229c4bb4a2599b228926e8c8890fa62ec26e7c7071acd373654d8a5e9b9701d40724dc9976222226e3cc73144d371644f834b11d9370e1a880e29b83205438787429207240c6d64907920e28b26dfc07506cd36f63078ce29b77074411f4db98f7e1c826dbc5c9183627da616cc2d006d240e48188869b6b12cc3b5860b09f936ce305889e9b6305e436d4daf83c61d126d6c58b0db131a60f188830e8a31a4537499d95022672520ca81148136ae04e834901c536a66a2888c9b4f0ce444549079ae2241c5344da5891e280a6d1ca0b145e26826d0ca05152229ba6cfc49908d22f5e2f48bd70b91367619c8a7f82f2222c36d8903920629fa6cdc3951171336e66d85ca9b330b1c10e4d97867622326caccd914f5364e04285ec9b230b1c4244d8f8b82043a6c6cd07182d362e1ca88ce9b130d6c44d4d8782de1b7a6c2cd070e45) (ReplayFast.packedGroup 6 0x17ba7e5c8e11f952f263878bc8a103209c3aa507f8c263f1a83ec4831bbd41ee2d18704a0f30b6443b507791b2233283acdfd0bd941ce50385eea0e3238c79e506f91c63f1a836ca8d135e18d24cbc997153141ae62c898aa0d30afc201506791aa1a342f187050dfe15ac2a1889909d216a2832c711138d418e229856f0975346637f87050ad616a24f5c9eb0d263462830c9f10b190f061e186930781417e35f86bd007d41765f08984a0b729944234c7b900631ea82cc465099936ae0c986091b550f061e18f830782397282bc90d002d41562c69053805227d2828c65d0b91413e3b2889ea09b19bc1cf88b8a01f162c6d68f6d0dbe19bc807504b85862142824ca291cca3db44895047873a1f6c45b4e25940e27ec71285ec9e9727ec5038a2d0b963d2c2f6504592c6004c786807d099e070422e88f4a0870a5c14f821c9b17194c6c55041866a05e42044fb187d23ec281fc71303ba1d1281ec44f0a7a121a81dc761196d3f763bb8fdca07316cc78550379222245a81ad015099940ce36c81430dc140c62dc8b52a05f162429b88469f4306dc7d0502d8b722d82815c71511f140a624885e8a04f16c45a950258e0e2e0a811c29504393fee2d98b608f373fec0be41ad835a1e6a810c6231441407e639899aa03b1ccc39b87770909406e2d890198b663c7a80bc2c30fb6212280accd913b9404e3ef8912a0231dac6524a598c4629626e1c09d0c1e370a223c4470949195e36f8657201f05bc490500d8fce1cc2805c58b1f1540264be824aa00f1d743fc8732a003196c80050058b1636b408e86dea007161c3e28846a00303c431b4fff8026133a7fec17b1ff724644ae4ff98dbe14c436d4ff783fa0c72253c01309a2129c2694ff583c622245df8f1c9fe72ee44674ff18ec232927f7c7ef119d3fb67bd8bb29fd71fbc39b4fe9802a13427f3c2410f6d3f963ef8a0a9fc7078c5e088889fc314ec2d34fdf873605e42024ea18cd23a827eec4810e693d8e7b1850a9fb7051402480f89fb3004c05e4fd7829a1aac5d94fd58e0e1c9233ac675143323f450c4fd393520dea7e8ca97145a1b6a7b6c66d1ed93f3e5d788b69f9b010c2f64fcb8ee230ea7e4c2d910f53f1e1a5889c8f371e6c1254fc5809217b27e1ca4313093f062b185e89f7f018c05f4fbd919a232c4028bd49f771d9c6524fb98e1a1c2c47a4fb79ea212dc6034fb5923e2ecc49188f912263dec22f4fb3836609727d8c3e7007d3ebe7cd8bb91a2d3eb622c8df49f5716fc6034fa996360f345754fa7852e0a7c10c4fa58886271a22fc45f0b913e8e2e48fa188b21cda7cfc4690e4d3e763058f389f371a2468c4f7d86c63df27ccc6231e713e5e30584fe9f2b09443db4f9382e210127c8c157086d3e3e009821c9f1b1fcc39b4f8b8026134a7c4c75d0e653e1e3ea8589108d3e162d98b409f072ee44654f818e262ed27bfc8270ea53df6307889c9ef719ac33389149ef3199c7b64f778fc600a452944a7887e129a7bac60311313dce3be8b909ee31c544e34f6f83c207745da46578cae3db62c286d89ed70b1c2014f69813a0c7a0f7c21f043a06840f74f6793a627327b2ce5f11913d8e4f489129ec327e42e44f5d9eba222a7afca0314f53d766d28a7a9eb711640db87349eb315fc4904f578eee22627aac36311413d4e2bb84ba9ea31d7c3a94f4f965a0b1c6b84f4d8ff21cc27a5c0af0db53d263b2889a924f06f41cb82c10486249a7a3c61b1e8b0d4444e4f4380f60c7a7a0c0f517893cfe47a893b011d3cf630d8f329e77185c79cc76b11313cde1e186970d2a2ee462e88ca941f0b1c5074f3588de001c4e84f3386c62272798c9af148e34f43d149278f9a249a797c7070e1a3c9a796c8ad16c10f0e46488cd07862ee249ec93d12453cae0bd8f2991fa2572793c55b094a001c4ed4f258cce3c8e23585c89e4323e44f64f1f96de2d4c3528b609e3b0b8c1854f1b849a1ee278cc56b0aea13f278bc3cd0736100a78ac25b1cd93c4e2c4858312413c4603b83bd05f12ae67888ab906762a7a788c33306622a72787cae30f922b7a786c33b0026087a785cb6f0cb22d82784c157032d3c1e24187369e0b0ac415a81b49e0707fc3ad4f0184b63ad43db4eff9d6a1ed277ec03d0ae21ef450a825c9df71d9c3a94ef9914e228c57e4ef78ad616b277ac57509813bb67768ef397161f245bd4ef197162e445c18eef902a1e82776cb8b1dce2dea775ce350f921c82774cb8b16f62c6c1cd8d649dcf1c243904a8b95162e143e48b749dcb162c00984d09b9f2dec5688b831b9e2baa771c57910761b1e01c86ca8d8b1b1c01d86c49dc3215c42f87b49dbf229c5824ed382c2029a71ec87f0bda368c1874d2d88fa13da54dc47509ed2a465488ab906562a72548c33506522a7a545c7c30fa62dca544c0a1063d2a0645288a715e929e616f828514ef09e43db4a7580ea037a538c00914e113863aa875b09c21e3a539c7b5142a2042538c06f14db0bec17c828703a9299e30b8a598ed6227a527c3cd0652100a517c61714431ddc44f4a158f6a09fc3de4a1182f20cd42054a0f85c60f3419481e3061626e42014a0b837a30524f5c8dd1a5926de1528ed2805326dc0144007936e001a4dac9b71369257e4db895e92d326dc4b44937936e24da01bca21006d276651089d89233))) (q (q (ReplayFast.packedGroup 6 0x1a8c92fccd91a9549763348e46a4b72a5445a5259946a281292bc9c713362f7a92ace95040923ee1a180e285db23ec176525381ca038c02880aaa4a31efc43a524f89fa42fc27f524d87c2492c0948bb6a4970cfc17c524987362b4a923c2db10e549163bf834f1135490e1da838aa4831f043d0523f864245fc18f523d826e34a491dc00b00f148e612d87baa4630bec17b8135246148de17b923587620ecc018523385f60bdc3998735026a152c918c28b006148be47f8a5c97971eb41448bcb1cd948b63b68c4ea45722d445c87d9073e244a914c35b06ba0072913c627244b007427c5223858e22246228848a4431f046a7521f8b8248762df800ea437153409c8030a433485c3498e5d19660edc4655217919a23241dc8cb2a42b2ee41e388cca427169430886faa4231da4907c1f90ea935ae3ee8d6a8aff3db436c86db0afe046c4904f3191523cc2906c8db05b621ea905c5a511ca1c12902c755240a1d4a904c4ad001d481e3b388271efe1d54902c4ad0402003a901d17105ca23e2900c02914a61f828ffc88917de358a8fec06f00ee04428fdc9f90b9547e602c8ed2a3ef05dc33586daa3eb0c74190815f014d433627f90cd09f547ce2768d28a3e322b44e351ef85f6015472751ed858a24828f5c43f0bd147a609c812d071d479e2a58486a0b7416c54151e5a25a221a79bc8d71e6d478e29e8520a3c30a0c17051df867205e464751dd8256043a8edc8d91191476609b869b0bc2177427b51d784f609728eac3bf026623328e9c133032d47460968110a10f155c84351cf85f20bf41ad81d4a39b065438051cb904e1d5a8e4cc33093e14344a951c38e0e46ec8dc91c12385471e2d2876709f147162f785610bd946e660a8a0b2371470e7b78bb3043209bc48a51c183c23e9c3a251bf810617b40a180b8878323741e051bda19223328ddc1bd237306e45e251b7868e0f8473451b5810a02e28d9c61d113146c630e8f3899cf339c2e651af81460c7a8d6c77f114141fe471907e8dd71bac27b510f9066443a8d5c8b710fa1c8a8d4c2c11421469e0ac80a6a34b12644c7c6a50bd10f7e4c783de829f020c8d140f381e60f440a751a38d6217b28d0c2c1037a08628cfc49908d23ffa8c6c013231945468a88206a33b0a9c21c5151856a45428cdc65f1be9466621a843110da239a8cbc3e9014d465622e870b0e49464e2be84f899bb01ec66e51918b3a21c2458c8b11be9463e4868014a31b124c267518b8d4a17b28c4c6690b91461e46b889aa30b1c4c47c51838af21ed28c0c2a905c145fe1598206a2fb0ad4103517b98e626ea8bcc8a3117145de0c586fca2eb25b40f55173853a0a4c201517185ce271a8b7c6e10aae163a8b6c45b178945ae23485cca2d30ed417e5167914629ba8b2c65f114a22e28b1c8d31941458632f85caa2bf237c650515d858e456e2c5884ea2b3357c0f6515784d6100a8aac2590725454e81b8014a2a30ab43db514f856e0fd2647c88b191e10128a6c76d113d452e23188f8938325244e0514985620e4a8a3c7d3117d4516470877d1141450e1028754a28308143ad513f808a03da89ec081061944ee44591399b2a17ba4d8c8fd136144de543888aa26b19c445a513385f6103417e513188821422897c08d0bd90e9647e89b1074944b64c38a7a9903078c1988c81111144ae1d4838a98d320543878c68a2530aac16f51279d3e213a892c4090236100a891c4cb0ba1448629785310b91447e88d8405023a447608c85caa237048c88cc11f0b95445e15f8eab109144563528daca22707dc1f38322a2230a7c1398920a21f09643db510d98e6442445a510b904e3eea884cc51138e1c6c2e451078e3e17426c1cd831111441603d816701b5440e303910191c632726eec70703c63c744cd899f146a24144f18a430e42087426987450f7e0ae42be8ddca1ff1c2c38688f0a1fb08ec11f82a705c143ee1638218a1f3078c10c50f78e02224437e4a4f858e293a87ac98b1326356a879c0e501c2054c0cc50f19a9628946d650ef8fd21ed2876c9f90db543ae3b584ba9be737cc6d650e98f06227a873c46b08c62f12872c9871519438e3ef83a1117d43864ea84a4a1bf1fcc3f88030a1bb078c388830f011623e286dc35d21b301d417c50d7805a00ac40750d58bde38143a34cc5998a1342869c1e3010a12640098d5b14122834482894b1346087405e83fb062143463be84fea19f12640098d5b202a1342866c4550ad21302865c49f09422ed2864c3c5078e00c260cc8cb11920f141e38c18a18f232c464873302723392862c9a31105430e4c48a93116d43063f38870a17f113426050bd810a2ada85cc48f093242e285dc12d072142e627d8b2ca16f0e3413e8392a16b0e6c50750b3908e42c6622888885330a640d38248a15f0e341c882af1d5d42b60e88732a1570b1c42750a9946a2982853c3a302e6102a852c30d210a0f5448f50a3916e22d41d183a10a624152833c68d1192233414590670062151c37d8705084242860ab8194a0cf04c409a9066a13f0d14611831d00a20fb4053509d8a5211b284dc46920bb4174390509983a2425e3f987f105ee0bec09a8030a12b14fc0185093868a0c72848c9152111423e51e8848a11b0d54664508b82b20292844c561210f05345d95085861a0a7418750838922) (ReplayFast.packedGroup 6 0x4efe13a83a4a3a30e441c5815b23a14ef61c5838d04a6041401853bb8ece20b49dcc4b10ead1a06342868100614ede2da85b705f6070c00753b582624362936c70924d94ece86488cb27630a2417e53af83a242b439a854b24614eb660d8bbd1ace220418741a7865a069a9d5c6ff0e0615142d441a7834e22229d4c5bd01494e9e143813907914e96145828905fd4e8e8bd9292a74301c41aa82f8a73f172c36d8fcd023202bc0bd8065126225629cec6691c454e6e3b584f909ea188c00e5399879a069a9cbcbb90f6d4e561dc83b7070a00c45ea85190ca14cae190875926561d529c9ce71108d3ade0b18eb6a7230ad41025035a06a17ba9c7c68b0d1e00c2901c87f24054e3690f9387972e22945b0537da42a4e343df87ef118e2ee43fb812d026e4e1c9be839105fa0c9c12d81b7239e2dec5ca887d1b054e1e9c38b04a71b4e1c46583b516094e2e3dd87b5056209729c4c0a902c94e1e90a937f1e594e161e69383865a37929c0c2af04b94dfe343868921923e0a90ad21511914df61da8f83119a04dc17c4faf91ae3eba8d6c36111c246b29bdc56f08a614829bcc00d0a36097a9bbc76d0ea930be3b78c2ea6eb02841925373838a3c129b8c00b014d4cfe0ac933ea6df04bc0ca536d8eba1d529b5c46909994da60828390a6cf094c3db5365856e058c01f52918f024a429b1c81d21954d860f181e7037d4d7e1628402a6bb244c48b891f12ca3b5488b535b83261c0a804c29912fa244a0d3ca87121229ec5de8a7d135231cc453839b05c625dc94990011e3a0dec1bc8539022e1f0c4899173034e402289fc6390c6a051c89f53598f0221ea9abc709175944b6171912ca17f1efc2be8870846342fc118801ca6ab0d9475f4fe18ace3f829a9c093001d4d46439934f84f20b729a6c1f71a5d39ae02680f69c4b389436d49c983ea08ea4bfc2030ea91b563348e23152a29347358bfd151a26bc5328a93146e2a5c3e48709114635043e58723108e212423181a304ce160c1488f13176625fc4e488f5181a142407a80611e5e0e7c36a81249797147c28c8105021a00c45e5800ea6971ae401f50d18efa169430e91450df60d8c1b0801d21a213f42268d20a69311a466ac49919a94d1e35286d8a68b439445a534380561a829a0caff0fa62be299fc057021d4cf619583cd1fbd37de2348df69d431c1c3904b559d422ccc32f8b549edf1ab47b7533b8ace14ec2d553399f86370299bc1f706394cd61a783930366081a999c49908d2162c81a8d4aa6631304997c4fb09fa150c245532d8f7e1ed4545532b82be2fe2994c01b047d4a4600d823ca50f0ad401f52419d4222d253fc33714fd3ede2d892909dd71d7c7db48378f223baa41ac12900611a7641a803d106d1a6634c802d0d39480e44092029c37228c70d50d38652434a910c815250d3ede7f88fb6a0fb1c24920504d914e4132823c7fb20f9400645390469e5f22b48004f27888a3c9a224c4491e5d3bf62bc8efca4231c249105113905e484284ec347222509a6220909c835b09a40d64fb3855a3eca8ebc1b123ad422e02b908aa64f13ec2b484fe9a13342401f51a780ae469a992c94b14014c8e1a89020a6430ebc466531f88b21ce298ec2e3061d318663085c8a6370e5498cc05d05f14c5e00481cb1c9d4c564a28975017a337410d5313840a1d626aec1711ab94c4646b88c8a61f004c19a821ea61b06bc3ac4dcd8b1620546e68edca61702741a183209fdb20747f653099c9e49fc004923e9e972a4c7a58a96a60f1dc461853058736293a981c4cd0da2352a980c07525ff0d6417d52fd83a24bee1a982f6a5f309c41368218a5ef1d7c44f52f5836207524d8c3b5119d0e9e4d883a6997f32fc00a52f380ba0bfa978c25b0f6d4bbe045830ea5db01d417e52eb90264b12974cc510b914b9e0f9831c9aef0f346bb52e586b2186403a8ebea5c70ce4970c0631b514b7e00481af1c9d4b7623492db8cd235028d5c3a10f5646aa96cc70d03421c8a96bd22f10494a063849280a5ab06dc6c252d38bc616d424352d180260cd40bc82c70b161b7c5148a2b12ea2784532821f1f161c7c6b852cf8c36413a85fd0d1217e13f2966c46b1be94b2e137827508154b2629c85330dc14b1e1fd8218a58b1c1c3a252c38f921c246b2872325830e540db82f6a57f06bc0ea52bd866e222295dc7d712254ae63f488c8a56f047420252b58c2a372a959c009021d37fe6ff8a04a5630e8c33988b8a55f19c423285c8a55b0d4444f52ab865a0c428f6c2bf23d94aa63ed82c510914a9e3af889aa54b01ec63e52a387ea06cc1c952a187421f6c760529f868e39a27e0c5651f814a760e582fca53724a43594cd780260cd466b52998fa6350a94bc4590e614a5645a8ced88b233b2949c8a7073622da948c5bd251f01e417e528d8742100a945c5570aca211a944c25d0f792e8e3b18ba2a50f1c3c70452858f7e3642941c87f17bd4a063e08d84a4ff0bec0288e4ea4fb236c65e527b84de100a93cc7bf1086233c1ca8402a4ef0c94114831ea4eb221c5f787249217242c76e527382da1012938c10d072149be6288cfca4db1f24391526b92660192829d0530b1d49a632f8dda9a831f4c6a04e1b8f86386a933ccd9131d49963348dda9ca7394c3348a6118e6376a931c58b08d2211c8548720a4c3)) (q (ReplayFast.packedGroup 6 0x1ae4a6a54b98e9e00f401d800d001211642458d39091200b4276810f07ee0fcca6f86510d7215e43da8fc711ae52e2a61d4c31669537e3a7803d007634e4004800d091600b408783f308b2537c32886b90af21ed4a6488cf08262322a6fcd39007a00ec22c83f30ca21ae468e94d48e9f16cc3a754dda47252daa68c35521b11d3e3a7800d29a21df43b88488a9a31164a6886b9136253565ca94cda99a2e5aa68c74f29aa00343b984850a7a00b439680090ca20e14a6854d58e9e00f4006848b091200b401785430ece1e04a6e86b90af2192ca6a81b113620e441d494d2a9ab15e401e800929a20e0ca6a81b4a9bb00343a78d3908b2122c01684890ece48e471a8651070a536c00494d0a9b706dca6ccb9529af49d45bd54d584160f844d894d385ba23ac43b54d1807a00ec17b82fd00f242341a183f48e9f16cc3a754c786b64f92a54c35b05ed1d3ea54800d298e1ddc3af84850e9e14f435186c1247248869108b52a99f2dbc5968b41170619a48785221965a2e445c592211705531ea54800d08b2122c69c84890a8648e426c876b298e1ae4a5989b1172d38d671a8b730e1e2dc2a5ccb97296752e4a6554ab91462e2aa54c5b308b252a42b886b924725304a644b6b96d62e32a54d4ab08b252cc3a784ed09b213a43b094c70a3a52a4a64cb9729922daca66c88714fa3144a65cb6f23122d025b5cb87167a52d45b554c996762e345b486691be9531e91c869d0af51d3e2dc872d001a12143a7853d2472194434e83890e9a06d2a54c6fb0dfa1074a5454ab8b6652aaa62ca7d146a3bb2a55c4591a7248e4a5586b9296e530646788c9075e23baa5bcb9729823bb2a55c4591a720034244848b09da48e42a194b30ca252ac1c483850d3a1d340da81b7296e1bec37e841d11d1530e3348b62a9832f8454194bf910e2e52a5ec2f705fa0d6403c54b7972e52f45a094b90b9a172402e866905f20c9ca5b54bd970a2dd45c694bb8e1249d2a5cc9fd17c23bb2a5bcb6316ce47fc5b554b58cd2386aa59d4b10a224f2aa58c651070a233aa57c6691bc11d3e396800d090a14f42a186510af60e2425f874f036952b63348b0ca95716cc24584890a8613642bd54a98a2200342d9848b0eee4f2c47454a7877200c2a52c6bb02aa1bf2273c4e72947150c24254a18a9a1ed277fc0310a323bfaa4fc7b70fd63ad49b4d23526d152760af81590725526e15983f4a933056402b80aaa92f1f04a4ac70920b9524e24c84cd13ca262aa48c0e51db200829adc8e526b5523e9628c49111152363b98cb6a9170c9c444548987ae0f645d9548783a20d4c17f548582de1b6c0a580bca9070784a40c8210e8941ee472907aa8ff150c2a48704a6731c3c99c547d8fa63612a3dc3e7087151e616d8769047951de1e2880111953dce3df8b7b1a72122c3da8543171613f43e08f72a8eb28146c9541180623044a0849c983862722686c5a51a1951ce3ba93aea8e30bac4c3546f8ec651b60e28c06a8d711646f850b1866e0b1c8584ced94ca278c4238ced099951a60e682fea2a705dc0bc9152a16342c46b854678ec61d527a0c0f11e81519619b8f6aa8c734e427c4997932e0deaa30c94d01ed517e1678234a8bb0fac1f6803ea8b705e45b7545997fe1d6aa2bc9d7122d50361a3940ca8ab0f841c6545383f60d1c3b49451a6564a7a9f0c2a910ed41de46493e120ed513e1008d7f0eb615e49b28e6702c200fc5ff8f0503961e3a9b2c57926c951368ab82c1043d3efe0b98fbea8970e7c47b544980be46eaa23c5bb001d51164198831007d510e417803ea88321e4438828505b950fe4b28916a87b0d04734543b858e39caa1cc39505f150de1a0940ca86b010c048543387323c4aa18c90d00314fa61cd8fdf27d226eaa17c13700f150b61ca82fea857007427e5429847a08ec14082e0a84f00b409785a90df950967278079284700ac0ea4c978676004c4478c970175508619d80131849507e3aa82031a11507614082dea83715a425d541983960bea37cc02101c2036c37c8624a82f2e0c5688df116f550561688874a827153446b9413086e04cc018827f0715504e2a68285006204b41c65059a242416289cd139110d504603882f8a81f0ed44d882f900e232caa06c1fb0641502e30f930b013a3da41a48cf31945502632f8638a80f1ef450a8fb2a80b1704007540399c2338c3118788a803238471d4eb3876e3aca9ffc7830c2e0d3c44f53fd868248c254fd3fd15460cb454f53fd86720ccc56a50a18e0a428437d53fb915622a457a53f9a3ea07cc00753f79a6e4f849fac8cb11921a5486453f38caa11a47b09346a7e31dac8c353ef9ab23c4a9f6c5b50b6e120400793eb838a1cd29f4cc7318854f9e1639040a7cb070c17b53e3919a23249f0c7ff21913d4e3aa8f530eb14f7e0e58736834f0f340d353dd84ae00fa9edc1c7078a0bf29ecc70f17594f5e3ad87550ec212ea9eac20103e61e32783d3d5078a0f1c78353d585fa4f442eb8c7b119d4f4e1c8815b02214f4603b82fca79f0eb41d58030a79b1d8468453cb97a2233a9e4c50312413c1e0188c7b1e0d4f1e60287b717a60a2c2a088109b7f0bdc6df82fca433236490c4bfb8e1235943e48bfaa78b12646d0527b84ea49ea8abc27122ad4f0e414882b007d310e3178a8118854f065b5865516b9) (ReplayFast.packedGroup 6 0x158ca445587893e17a27e9cb05172a2bac58d94b905c60f347e95585905e0b4ca79558396f62e2c5cb9505175e388aab5c4ed09d21beaaa8c6831a413fd600481d49c972c0c5c98acf15d22c6419883cd1fe918f6aa888b91c46392a1c4c5bf0711121e1ab82f8882f1ae42bd4389aad6105c1c48549090e18f4ac1872d0ebe4074abc8680ab070e242a485b30915542e1f5803e8c7b0e242a4956b2a161cb431e550b87121524ab584870ca61164a85848a890f1dc43be8486aa8716e4a9a550b8d06542aaa0cb412a82550c6fa8b871ac62e32ac0c2530f7555fe6308b409baf2dec5c88dd7172d55ae2d9956aaafb2e2c5c88b951bc22e5aa85d4db2a1555ae1c4865308b255aaabdc24f001d55e6a7c82532aef1edc3dd851d107555d66fa8b40aae748e4007557187ca00faab7c15f007d55b612d800eaa7b2b8c3e18ae4882f0e242a4953d0e5a16fc20b863d8b66407220bc4172a7a53e439683890a9216cc3218d290f6a1eec3b087731076487c9b78251006219fc31e556b968255a66fa8b94a3e718fc3da85791075176e2ed91f28c7b539caa488ef0c79559e4bb8b08aacb0cc47f1463da6fe1a8220bc3890c7a105a68dc8d71a35558e33f8030882f16fc20b556191722e5aaafc2fd05ee0d0c03c555d9526555e64894beaa9304dcaab536f80765522899c34105f5105e2d9841698bb2bcc0428aa089b33044a434417aa7a1cb41c485491a5247cc80e84d909d21d843b984170cfa44cc68d8c5d08320bda899c8ef1831105e2a4936f07de44cc09b86a1082e556660882f6882f105c20c8702a26744cc1f7536f8a92556409b86a129ce23a4381815526de0fcc15982af00d2556e0da800eaab31a7422c94c90cfe55641f383e90c8615ec01f555991d21c0c0aa95530329555e09c82fcaaab0d0c17b4c6985c631a2aa9c34305f53b3e1288ecf007d3fd65818ae917022e4c7fa8aceaaa32be44bb8b0eaa9f53e41fb553d8b6654f2aa6cc1105f14f8615b93e0aa97071c0075549807a0fda6b0c74f1ac154f6a9e8388aa8f235c7e3554591ae3df2aa1cb351bea2ddaaa0ca3b17c2316454188870b922cf2a9fc2e320b954f62df8d20aa770b8c5d6550b972e1d3ca8588b49ac328d463988b51ac154e691a82fc828b05144905537aa5e1214017938aa11f0b1c40a87c3211d54d65ca953397162cb45c88b8312162d4aa98cb8b172e2d045968b911706394c5b754af972e2e2c5a08b95172252bc5b7552f8a7a113c242552da9ce0cfc29e82fb21161942835d06b0b9154ae93f8320aa532e2c3e18b909fa73f4c53e5527889e003a64dcc9b1f15549619f8a6caa470144007552191c23f1aa8fc06f001d547626c9518aa3702840075519889a12eaa8bc35905f145063b69140aa2b0434007551383c62f22a88cb8b172254145a98b83165a28cc60d8edca5bb2dec5a08b8b165a2e5c5c88b6f0e124b72a87cb951a0e4f52a86cb0511562e2a9eacb7b1716358c5c843898712487a845c05327a92dae5b58b9280af015c84593d501c9542e5498a372a0935865bc8b891ac22e3a545ca8b116d54265d79292aa0f2dec5a08b2d172e2e0c779925d16dd54167768b96891b13a42a1848caa0700b401783c8aa0313642268488a9f7071c14643898b660e22a52c2c7161d1d3e545950116f10e263a7800d294a0e2439694ef007e042c0b186511c66146412d84850f6e1d843b9883aa9df0acca58c25503690e26a52874f001a116469c8489247213641c48163007e328c1f594b129f61e0c3be89b129dd54065c487c1171d53ee0b1803f07d60f8c4d894faa9ff2a7c44454fba4722e54a7d878129fb2dec5c58b1b17222bac19691fea9f748e4a6ccb95172e5314a5c54b184aa1dac0da81b716f62e2ca5d8b94871348e4a58865102160e2401f8ca3056e0fac0da8f03036e53643c1877d29df2b445cb8b8317162e445758eed03c628cc60d8bc8a9d32e5c5bd8b411de623caa6cce3529b1536ea558b96a9732b4495e8b1aa94b1d3ca7784e909da1164a6d872d08fe1ddc3b994b91c6653e401f94a529f200fca7d83ef29d25352a7dc3e911de2324a6a54f9856e0abc3db54db8e9e53bc26c84ed001a11642458d3929da00b4a5c8009007e043c15b86510f6a16e478186cb29b61e0c3be910107de327c46a83e729ef53d45688b9716f62e0c5828b8b16362e441638815073639daa7acedf172d53ce4728876a9b738d4a6d54f1a5262c6aa77c00d09121214396853d297352e4a76c16302b61942a5cc03f19460abc0da53d58252043a3a7c5b30e9d35be5a98b831ade2cb23a7c74f007a00ec006845929721cb49ea85110a3a159c2b8901d090a13b43b983f329d2532437d841d0df953ae17b82fd06864dba673cce7110d53963878744a9c72054a6fc70f19014f56a5c872d0e9e00f401d800d00120fdc1f994e327aa4074016810f0ca21a8c36086b926221ddc3b88b97299f2e44a678b52a7ab1d3ca5c803b007a0fdc1f9872d08b2537ca7286b90af21ed49ea847f299253a662e88cea9cf3044a70c33f05ed4f56006848527aa5382a72c03b001a002422c8651021e00b40958127090a13b427486fd119e5352a71c72d007a0034763876104021214a70c1b5005e0982a6fc03b0e9e00f41f994b9001a002422c87731a3a1214016810f0ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x513aa96c7c31091532647486b70ca21bec304959aa89f54b4ad6944f160254b4abe848308b25322abed52d16022e54367848308b218bc2e294f5160a2e5c5688b2d15d654a419888891d823044abe8a83073a0e7ca6889e30cea2adc2988f8aab5b54b4a27872d08b22e54a7a8b9716822b44575952906623b0467383952b1f017417e552d8ec2538e3bd8b6b97222e545c58b8315a2538c57544e98b72043c7e984e916d6513e3b19534a3331704ae44b6b9fa60e24396810f021213a42d9878d16d6466419f8c672a5a0bec3658575289e548a8ccc485005a54bc3c695ad18cd2dae22c88e92b1e46645b5558f890a150c016952f0f1a563cad6d33f0ca21ae4a8e803f040657143ad558fab1e00fc35c86fb0e020c7c06c862aab1f080c19244e9821e3f4c396877b08fe539ca7a8b05172a2e5c58d8ad12a520e6c19b8ec082133f4c27487750eba043c3b9872d0b660422a9bcfa91609534e5ca8b8b1706221c3878a8304c3290c6b74109807638cc01c8459090a00bc2a1826129a6082c0da800f0212194435d94d4a9a7534ca9b94d4aab72c0c57b866915e154de4728e4aa9a700e4017802d007620f4a8194d30d761944084955e89d3043c7e985b309d11be60b086f8a9932e445ca8b6f15a22cb4443858b182253445418ab713c63e2a8ccc887230729f463989ad960a2e5c58d9529252513a627487630ef6550a37cc1590ca113a601d8e3308b213a42428543135a52bc35d91771c9619440ac85b90c562e545a08ce706aa017437c49ad91d2392ca5744e988b213b427489ad22ee53524d6c4e9007638cc22c88e91c965322087c5b31fa6043c3b984592a5e1214a9b87b50f763b842a1882923064f72087cfd3071226b408787610ec63b1c2d99198a9d720cc01f519988b254bc24295372b421ed4ac8854322524664a7588e7086e055c0a88650a9d716e48bb818b0c560d54218519991d2460ea6a8e4b8d7619440a88700821f043caed4233a33208cc21b4b01aba62e52087c9ad1fa61cb41c4877b08fe2c0408788e729d61704a028e4b007a14748c18ecf0f6a1eecad6865105be5732a75c03b007220ec53c8437030600c47ca9404821f2c0427484ed22ee3f4c240872d0b825014725851d0d72043c3284e4ba7ba556a580cfd316021dec72595d117292c06a758b01071216ccab5cec72a5e54dcad087bb1cce563c0b08650a30714748c154eb9602576a697c34105ed2c064d68fd30e5a116427684e9090211fca7394d511d21c1437d86bb29d526b67e98d2f2ad6575c3b08763135a2c0422c94d4935b3b1c4d68b01890630424d6c39508b254bc24295a10f7600b42a186bb031645dc12086510b721c0431580e7267e108c37c805d2bba2c045c98b3d15ce229c171837f0b9a31644d655dd910e339c53e8af1167e2b644d488a705c60dfaaebd5d72bb716ccaecd52f090a54dc3da87bb2b5600b400495ad007620eaaebd56b2baa3f4aae9cb972ba32c14ae88b90aad7540cab595d2aba32c6c0d38aeaaad723a47e984590902535427484ed2ad61c1409883c904fa19243dd4d2f871257446978c11067e14f418e874d0f6934beae88fd3071234bcaeac47f182134be3c68c11077614f43dd938b036634baaadc7b7250e556a8bbc6bb22ed5746a818fd32ba2574c22c848129a95746a8188e91fa65744ae9c5b309095746396838909da13a4ab587050d761ae409883c9214209f4aa983430f6e03049438322ab9300fcae4800eab9f3f34032426f909e09bc423429b86fe0dec14d824aab9b049c21b55cb9506290c6b3410f821e00b4093848509da13a437e55c983fa0c92ae3c2e31b415716782921e8207040c00755af968a19a459755a1aa5e56ac01f4fd39fa656bcaa885b30b822324467848b0912123469c802d09da5684acf95c3877e23baa1fd43f037d56d6ada8ad8ab83339c0908df4a94b529456255a18b66122c017802d1a721704ad795512b421ed43dd95ad271556fe01f8f03001d56f604590caab772e54add8a7b29fd56ee66c95b996a656de5758d93156d56d61e68b08ab670d9c53655af88b256842d985c11a42122c244848d1a7200b401784ed0f6a1eec9c595ad2b5e567e35d959e96cb19a45b255b186a60beaad7c5b329a956b608793dd0af21942ad5c7b505621eea6ebcb7b204a375aad4c1f10369569e1938438ab4b00e441d55a3917e22e44539340ab433f4c22c950eab3f194437e8151021d56760e682f6ab3723a438081510329566617c822f05f94d2e35d934aab2f0bec17e9503084610843824fd39fa6565caa8959886ef2c145ca8b1b15d6221c17183cd14fa26a41bb55998b664ae469c8ee0ab2f3f4c22c85b31a42122c2448d39005e1ed43dd8ee1271620a49ee94d50d7655aaacac18b2415564e9ee87b6ab2309443dd558f82b2042419281b3001d561e41387b4a96f422c17e4fd387121164a8685b30b721704690848b091234e401685270ece1e0471a94b71a3a232446788d9072a3f4c32886a32b0d5636192831d068647e2ac3cb7b160a2e545b78b8315a22d045a994b929ae37d453e8a7b138e19ac66c82eb2b0e46ea7e9d50d01ce043c99f813d001e067c7e98325063e075c193834316f62e545b78b8316822d4c58d8ab7291e394467391df00be0a84865558b863a003c0fe803eab13) (ReplayFast.packedGroup 6 0x15246908d29246a0e340868f7281b30e2408484ef1362170408784ed09ce1224242872d005a4a3c2dc848d0ebe1d74312862b2af623a400780d90e021ae4aa840d981a20364a0c448d82120e24277810f09da12242dc89b1091a18943b8925f2a61123608784ed09121cb42e0848d0dcf225c3108e4e891b0e2408484ef0b82043c27684890e5a139c246925f001e16e43158b892af61b9c5b24b8985fa035417b46e78d721b9caeb4b658b7219441c381b503ae534a246c5b9097e17043c69573001e55ecacb410f82120e2427785c113621164087848b09121234a80802d29ba1df43c1876b2bbe003c91c95e1072a0ea471a874f16ca1c845f08a35152a29846b08acf17022e3c5c48b192bc720546c855e1871606c41194d619aca22fc5b9cb6f0cd22ce25b2ce350e9e2dc45bc8b75158a2c3c5b994c3114620541638d6116c9577e2e089b12af6003c91c869d082e00fc12a838b072a0ea4a5755dd83661d6aaedd10f007d53760878109071213bca6e55d9906e2ebc6b254dd936211642e094dd001d575e01f94b11e0a0a9c43b55cd807e07f4a5855978d3a105ca8e557b82161aec328551da96207c401f410f82120e2427785c10e5a043c3b8875f0ef240740168233072a3b6c2e089b12ae652baa64c395295f536c5cb8b8317222b4458d9311971654a440a943a821f1cb4084838909de17044d8810f1f121d84242802d0a864a3c988872d1f1223a42e094c90df6392c35c951d295d52c6a58803ea95f56fcae2803e821f04244d88459021e535292fc5c12ae5043e084838909de497c2e0872d0ee612140168543005e1dd4a57810f0d721aec0079551807e0954a93c64b0725043e2dc84bf0b824a3c32886fd0df6042c0ca8857082e549c0609199021d549eaa9810ea95f3bfc77095ab1052392c01f528f87524234947525f821226c4396838909de170422c8f730f1a1214742802d0a86497c988d573295d497e47494c90df6428435192ff00ba497a7e9c7b52b5620ea7b9c72d08fe48d4a9c838b071a55ec41a44ef8a7a34e491a872d07160e34a9c810d106a093ca9341098b664c447e995510212233c1e390c90a7a0f141ca88c911ae2354469889311220e24244950109de1e0c3b58f730ed61e0cae14f7398fa424c99f92bf0ca2565c17d8ee300ba501c71a848908b22dec5a08f7311e5572e37c80a68d8f00f436353118b664c42ad7c20306394c460848fd309121dac3be931108b24b6e5bd8b9717062e445a08b6f0e0e3b7c96d531182123f4c244876b0f061df4276838908b2122c9888b7b160a2e5c5c18b9115d61c1c3e98edf2a7d4c4601783452126440495f950305ed3f4e2d98fd302121ddc3bc875f0ee21cb41c4901d1a5254bc01693112bb2233c1ca85b92b5e570e5828b8317222b4458d8a0f15d556be63e933f0ca21a8c9104fd38b663f4aab5cb97216b2c145c18b9115a22c6c85a8aea9fa704243bb875f0ee21cb41c4901d1a525764017802d0eee34a43968fd30eee54bc3bc80210ebe1dc439683571e120bec2dc85c100f255acad7889101a210e416f82a5054e06d490f55af86ae338c21492530df2038aad0c621220155ae1ab82fb18fa031c88095309fa700b4a818f098b8208ca722cbaf0e4134466fc901f12ed2d96530884892bf257c59b4b01ab5e2d424afcb65170108ce17e82f706ba01e2084cfd30e5a042411986831a521dcc5ca867d0d0615243298459183223bc609805d1c8908ce7e9823302121d842d98d28846704247e9872d04661dcc69485e1172a194c17e82fb072a0c9c4448a7d18e62e5c2edcedf117108ce5ca81090bb6194c7e9872d07121164ab58d290f1a1a142f086810cf2239c4af8b0105aa08cc1ca8b971dbe12f648088b8846708cc219835f032e3c2401d8d11097a17fa580d1331601257e4438a7d150631cc4f18a43142e257c17e556b8ca6116424095749c8b221c53e8c510ba22d026fcc1e31c89257e1ca827d12be22e440987b71df1285e5c08b51171e2db46fc8b2a92bf22e443e88a715de2bec6668af286ef026401f41099fa6042446488cf06ee1d74ae18fd306ee042446488cf09d222bc46e85b30ec61d741ca8459090a149c5ca86cf0e7618bc5828b9116822b445968b1b066e0b1c4438df52b822a0c5438677120a242450b8a1b28ca293c205896b12be0f441e781ef002605f21bbcb951fa6042446783772ad6120c864556b89d211645c18b2d16de4c0e2dc8b41110e29ec66c8a8313c62d4c6fa849926050dde1bb8fd30212232446784e911b254ce2dc953286ef572c7e9875d0212232446784e90712570c4678395119223742d98ec72a5e55acad087bb0d76090432880e706ed572e7e98109119e13a4ae587752bb5572e46488cf09d21e34770853d219113a623f90c8821f2e545c58b8315a22cb45758b530e1e0cc424c810e821316e4084410fab962232084cfd309d21dcc084875d0eea043cad6d4f504c32c145c58b8315a22bac17181e30e1e09844c241098b720422acdc5e5204d565e7b49308821316cc084544f863a0314192410988b253547e984e90ee612142a1952f0eba04243968459289d55f68b38c5ea89f513c02e908b0ca21a8c92fcb8316822cb45a985cd24be27daa27d5530c56565a274c10f1fa613a4a274c3f910e30fc7c5544f8b72)) (q (ReplayFast.packedGroup 6 0x14642a7528d85824a326dcc4591b7203627c9c915074e3e4c5d952f584f64bd2b1bc673223622e2b1ac46b0fba1c82b19c1770dc141de33e88d920ed58362ae9130a58728d463992c2aba723940c98d0caaef2364468415182a2550e0938194a7fb169430286faa1bb12ac0074da79f620c7a5b5c5a300612a769fe95031a5d15fe19b83391539045e08b8da7022e15fc1df92fd16d53f8e0e882f696d7045c2bf8fe31a3a2daa2bfc1170afe369e3f7960c8aff15fc3bd90dd2a8515fe86e8b9117062e2c40a8b1b172a2b44163857f0f7e212467a8a628aff43745c88b83102a2c6c56882c71b4e2c143c684c30e1e2e5408b857f072a43242938687119223bc367888715062a1c5328a43121242aca418dc128ca15542c683d11775369e86e8b9116362e5408b960d0f7e31ec401872b109254e453180711922369c55b50dd822e1fe4b065087a10e4372a99c1d30e6d43760e98bd51fdd421e14387ef0396432428c938a9fc70cfc1df82f70e56074c5ea88ce8aff233c7de867d11dd084e01d86bb1c6d045e3948117172a3f8c109877b06824374a9942139fc62e5c2bf8b05114e045c5c88b9517062b441099087103a206cabb8327067e0d0c4448b1b156e29f4543839b058e31cc48488b7214e100c95087d907a22482843c5b916a62b4458288a717222e0cabb8327067e0d0c4448b1b156e29f45418a7b150e0e6c163943b14ca336448490a70806213c3ec8c73079e0f448008913122a247c8438c26aaef1ca4751d0232c35084e5688b97160a229c5c88b83171654a440a821318e655dc7514213902a28fc10994e4aaef1c3c4538a490f460dc48b3421394c229f4a96821311113f8e08b857f172a1ca4ae98fe32aee58c61a990dcaaef1deca994fe38afe2c1457582e3022e2e545cb88a717222e0c568833111123f8c53e83d907ae31cc80095771036247c91585b3168255f63398671122555de5c181e306622c14171888914f62ef41878a8314863f8c1eb83d91d1a1d242dc95bd16a5534e03f90caa8770e6ca1d50dd83a2426439b5097812a003a811c72b212d3fa603882fe8f2f1c443a141fda2a21e5c0fe957697cb1efc5f24de792223fa268ac4991bce378a08bc57f0e52045c3f3873703a6072c9c5851f2809048647f89f5024105160a581448f2f06cc8a845f18e2643721b5c1e120450b2e19d80130106223453d8a8519b225242f88145828602f2090c4cf09a214bc2c841178afe53d43b98775107e2e0c5ca8b05172e2e2c5688b2d2afa16e4a698b5303c2221c53e8a8314f62a1463989a9120a290c66c8949199e207c09082cb0bb622dc29c87d10f2e0df408b81451bc50b2e5a98499072a0e741cd839f16360cfc17b81b703a60b2c89c814b1a950b2e58d8bb3006e24544c88527059650447868ab6824331cc5a981e103ae2c141e5836b0bb622dc29c87d11bc601ec0a4832317660c9c1a18915156e048408e8d1486d70dac8b3557d97062e2c5688b97172a2bac17183312af91ca639480d8ac5f459c53e457fac1a15fcb16c7f121be041491a94c8a9c70f8c01f54c98b8216fcab68390a51f19443d883908aff15fcb06872b29c6550c3bd962d005a17042d9928f2992557ab16c80d246a54e491b802b04fe0d0cb1654e38afe538c2bf9542ac5b49c42d98078ac57221c53e8c73116e2e5aaa8c8e7087515feb06872b0fce1dd43b987fb1012536cb1586a32a7201dc2dc8b952aa215fc596562ba9b6218442f87bf0b6654e4aa4812f0e022e545cb8901116a2d04b14c66916dd2c7e5958b1d0cd22c7ab13c59710ed58964d881d317a9588e91c825b036a14743db82b510755886091852b2011587eab184f087570eac74a8b64ac3b1bec21486fc89e31c0427886feac371cdcb0cc1cb243d47a61aa94108d4347a43504e9da9f23a72ab1c67b2ac5585e304935aac2b147441487b49edb3d7c443457f972a2e0c351888714f633642bf8d4b16a515fe5c18ad10e1e2d045ca88871506290ca418a85145a29f46398c91172e1a8c1b486b716de39947b68669117222d436d87d10afe05c49df54b787c652da4c6c91f131a0b2a9a1c02f2685584eaa4955eac230e341c882af04bd583e83c8030ac1b170406c87372c1716fcb04c1cb001d581e4448a7d18a258162e58b40ac070d5c5365601965a2dbc8ad8b90abff191485b55fd9666162c58e55fba46a08caafcc707199957d6afa8b1aabef1c3c3a355f587362c12af9cb912be32e0c5688b8b16362bac582951317d637e2af7d3cf071d345e46b8d16957f2bbc55f8b2315ae37e45834baf975e49b2abfd57f172903662df80d8abdb01e453655eb8af220e296ed4db25b957a61d483572bcf0e2c1528432a96f0b4c21b51dda3ba52da722c7091c8a3592af2c33115b1578666c8b2d16a6352c5c154b1960a2e5ca58839b1635577e169803eabaf29f451a93d4aaa32c94aa895979b2a221aaa8cb7d1a962d2a5cfcb9f2a030cb41988abca9bb15ac2bc8876870f0e1c3dd54b196f62e2caec8b96a4bf00fc815c10b07253dce4438c451ae13a3e2ba85790eb53586a588c2b83fe00fa5b2c24f036913be5c18ad1165a2d4c5758b1b21a62ada276c75f0ed61222273d02b124512364728c2a8713096c1c9410fa46a3a3ca9c40d98b660362084c3a929a10366084838901b2) (ReplayFast.packedGroup 6 0x13c608b862f01f22e5c4358edf160a1bd42788781172a54145f08a83111a59b460885a32cd159b607c835305b61e044728b952cda59bc2198ab706662bac1f3803f0b3a59a62dc848caaff00c40e694e6aa0b2d045bd8781165a11a4a8296472ce2304401881912ce513c64728b4116f62e0c3838b950f162b4427885a503261bec55b860506762d4c4468a7d150629ec5428a3518a2271c5218cd92c6a3f9417491c92afe172c231806329d351c448951c98e0e271c17482eb146a58d4339891313d259144788837239153668358b408deb194c4358b05172e3b7c08b8b950dea535e4438a7d18e6176c5b78b41172a221c53e8c73209a2dec5c18707146a58d41ce8913116a29ecb2494d708c651c4174910ca8e351c447846f5968203e408b8b7b17061c1c33d9563182253643c08353039a2cb417f846900ba1bd4a7454d981f2558c16c867b182223943298b4110d62c145cb8edf022e2dec5c18707172a1e2c56885a529b2064c3788ab7003a0cec4468a7d150628d46288a431b7213dc2478dcf0e860cfc40994f30b9601749d254d99ada10ec575912d29154b563f5966690d716cc4354f93a5aa0bda435c0f907520da45cb83f9022e2dec5c18707172a2d04b488ef3171633f451a8c732c6a1c8c7118d6504e219cc1d246dd83aa06c4b3240f98b661b7407c90c9022e2dec5c194d92c521ffc06c88c910d6153c28085272cf62e2ca86907716de2c141ca8b1b172a2d047c9911996de2d044438a8712122a0c5218a7d18a22dec383878115a20cdc4939483223219ac7bd8913122e24ccb2294d70b9a271c17591bb00ca25540bc849d080a597e1e88bb2ac8b118c4e382eb05d223c2b14c6872191536636e83b501f11b7607c86dd29b2584c981d3031199584e5828b6f1636045c5bd8b830e0e2e54329868317aa2d04131888714fa28d4b0987cb2cbe44664438a8712122a145168a83148620fc261878115a20cdca4191192c8a05dc1cc86e12c521012b22c913122a247c4f981712c89584e5ca8b4104c6194c58288af16362dec5c196132cbf2cb4b25c4691be9584e5b78b41110e2a1c4848a85145a29ec5de8a7d18a2194c5bd8707107e130c3c08ad1066e37e4575961308d6592ca6b85d1156e06dc02e9552ac27194cb0991f702ee0e6437084050aae0f3cb14c3d11d11584e51a8653123629443f192e90e46118c0db91bb0082584aa6cc0f92d2204940d1530390be233a7c9cb2d08d24c0a36ec8d91385068e4d8885f242d04965c58b1b0ca61a0c3438bd50d1219f45b78b41172a221c53e8c51115e04941c8827b17ce54e2092cb83022e2dec1b48b4104c62e544438a7d18a228d43e581a30e0e039c08681252cea1e2a092c887150e24245428a2d1506290c1318369107e130c3c08ad1066e520c88c86dd02ee0494202805d0796043a36ec913122a3e4c48f89f3029a1b7288cc81f0e861584b2f41a3a2320e9a07cc11716f6555c54981a301f216cc5cb83951aca2e2c5a094d90f7e217c430828b1d6a22fcb349628a9b32e5c1ca8d65171616fc2e0800f1a9b48e44d5c5192469068e6a680f98b66045c5bd8b971636555c5498b0525261f7c3ee839b1aca3b7c4d58b830e0e2e543178b412562244c48b894d12ca53643c58b2d041e36340df800180020ba40d1837906fe0f4407c54d993d22d0458d87070c5e1e0456894b9066e29f45418a7b148633642dc8b53175a30cc17582e90a1a23c4231849f12a93536b4881172d1a555c5498b971de652ac45b812316360e845258b830b665a345cb836916f61c1c3178b410ce2244c4be89e91a9a2e2c5bd8707172a2b44a5c94d91506290ca414d4d96822e5c7798b7b172a1e046a68b2ca9b32e5c3388b8b1de652ac5bd8707172a52e4a6c8a7d08c6459c6c281a504921e8c3d4881f0a115a462e085bf001e096c743839102b6041475a9592ad1b2e54b468f84ad1f564c90f568d972e2deca558ef32b0622d42348a93165a32443c094b8ad170a9443b4f9182c63e42b44c2af07195a1e19f802f1b1e15cca799685851248c26c7cd8f0ca15a0e4d183108deb0b6c33f8eb50dea59cab2dc43708661ba40c98327003a2234b2d84f69e373ad44158f1aad034f3c1f18436acff002403c4cdf99be29f2b3ec353039a08d214cc2990a5959ee3f480d92c9e48544359638acf305e40324a89868e4b9c544800ea77b4f3c9de56778ac615649b556478b46591ab3ac1cd2979564eb0a803f1056564ab39c8e518c959c60e682d7005600bc1a988e5182259bc17f85c100f11bd60c586f5278653cab37c35f032610eab36c8e503163192ab3d56715e159ae5778977160d59a60829563251e04c438056678a3248e2b32d3690a321eeab31c031246a04dc17f5369a6d200c2b30c6432b0158f62d1963cacbf47dc36c89150aaa27cc36e565da4723a1c28c93ce9b0f00a448a89f51766163c6c346dd9766163c0b886dca9f70944a7d565b97de36e2b2cd2352779595e1318030acab15543a156538aaa1b62b28c5a10a9d529e9de8eb3294d593e86488ceac9b49ec391564b950a28b453e8a3502f24b24370852f1d41592638f8df4ac8f1fac06c963cac8b163c37056438a721c82b20cc1107c249341c5963f84a600c2b1ec7eb0a3258ee33d854ea56f2a1c4848a7d18e60e8c95b88b8ac73))) (q (q (ReplayFast.packedGroup 6 0x53d431e955b29862dcc3e4929316124e74586478583221c02149cb2b163e59aa114cb5116022c2c4bb8af28377025c007416b9486299440e92c50526212208bc81d108240cc5d940e984a649c45e3800e800303a408b8b7b17061c1c5ca81bb00021e1c1df835326fe233c3df8f9281d308a45b78117170600040dd878509861e1c1078b1b11de36e45c88b8b102a2dec3e08b950b662d044438a7d15062a149408a3514ca290c9ea87cb1092211c6e08bc908c60afc1628583034206fc4b0896712d6274c478891f123607ac25180e902d60f54356808d124908a60dd867d0452292e46e8cbc8453045c5bd8b8300022e445ca81bb0f0a1e1c1148a4b0b662e0c58d8b7b0e0e2e543179147160a54342dc8b4116f62e445c587c117061c1c5ca8b532a1e221c235846314fa2a0c53d92811492271c5218cd91de206941758c331e4214228a3c3f116f62e445c587c1076a451c55b83391b0606dc979514797162e445bd835905ee06dc9404a4b81b22e2c40a867d1362593ca86859f0a9e140483e8cf5149508a60dd811700021e145ca914717721efc58d867d16f62e0c383878723922adc19c8d83036e16e411451478cfa451aa71c13f02f953562cf84f6a9172ee4344945f97a623326f2c32d07aa3792938c25324e150b63438bd111954fe615681b304194e7e5248c02a39336e447791ab23914dfe1a983bf2b3a2f529b1c8dd13854bcea5e8009021a42ba114c3c71a5e56ec35185bf005a593c1e382f705fa08a40358129001e19443d881b4a39319f45dc914781b2451c46751ab8c3e0d64038818f1d7d451e33e92152192230c2cf9638a0ef233ca8b8071177136e69bf92148dd7073401841bb822e00043c381bb1b721baa7b6c3e529c536e65b78b9116f62e5c5c18707172a0d4c7c28669110e4a64a3e8a7d1dbe06dc62885cb07524bca375cb1b03762dbc0008b91022e2dec5cb8b83172a1e1c3758ab70b722d4c7c2888714fa28d463981790fa60ce45438909235629ec66c8bbd1506290c5328c510e0e51f40db820f0cd24b8cb1a85cb1866451c6ce805d072a1ab417f935d06822baa375c1bb16de045c5bd8b830e0e2e5c0008b91172a1e1c1ac888728fa29f40db8c5118e616cc5a086690b96451c02e942c83772e544438b97022e2dec5c18001172229f451a8c89036e375c36787d30e0e1e1c31781bb07f20d4c83b8c73116e22d413881230a6a3db433a41bb8b722d4c5cb811716f62e0c0008b9114fa28d464481b70e0e36e45438909150a252453d8cd91506290c5328c730d9e1f4c5ca878509861e1c1078b1b11d24a4c2d98b05168258d461986eb156e0ce497191c90bda17a4041807f273e4aa40dd9362a73f244c48a891f13e620742c690b2a3931b3c261862f0d46472413187ab02ce587a971c67325c547264898915143a243c359801902891bae1ac861f0036472435185ed0bd201ec24786eb01c5472630f835901f248da88cc917034a25940df507799923b7a7b6cc73116e22d41388673074a59144894a1b83e2517a37ac029143619da326c5bf0b824fe2278c25b0369068e097813105f104965508aa312ee2ad207cc67b0b3e1bea000c4f11a3a16cc08b8b7b17061c1c3268781165a2e545a080f909e241dc5b7888714fa28d46a7883f115e1a8c5428a2d1ef236341398b1b23ee246c52887e30f22245c4b28913129a26a4107862f024a06fc58281a32a1a00041ca93028c9b13c468e85b3022e2dec5c18707172a2b4458d833709e21e2c83b888914fa28d46dc8b41024a2c140d1967b26062e2ca86839521921f2c88c87ff0b4214042a741a389e258a4b09412589e203e41da81a317aa18fc09288012b0113c608b8b7b09e21e04596864d0b662d0423494d48c9b13c407c8781165a2e0c35b8b5309322e543518f6c89e32e5c07c8117172a1e2c56884f11dbe2c1432691c90b662dbc5828edf172a1bd45a051c996f61adc35c86bb11ca169401f82d32a0a4e7c2d98b53170618bc5a091c911194e7e19d8331156e2bac0c983e72b4d47263838a7d150629ec5428a3518e6271c5218cd91fca58d475082eb2392118c45e839f237119362788b05172e3b7c08b878b098603e45bd8b83172a20fc58d955729720e6c5148a9314fa2a0c53d8a850bb622dc51a8a4319b21f7c32686b70b662d4c5828edf170618bc8e48b4089e32b445cb84f129162dbc2d980f90d462e0c5ca8b410cd2221c5428a2d0db6221c5428a2d14f633645de8a7d18a2192c1d48eb707f21a8ca2a838d15d60f2c1f1833103c600fc18886c1027e4e7c5a9548b89e2045c3c580f9172a1ae435d88e50b4a00fc169948aaa0b0b4c3df8ef3105653caa45c6b90d7600fc1f18b7b17061c1c1d495e72cb6522c19f94d7891e3c6e5418a431b9d13c608b878b09862b445cb80f916f62e0c5ca883f1636555ca5c8a29152629f45418a3514863f94278864d96de16cc3518707168258d433491f70db224544f9858f0ab25952278cb95297229ec66c8a7d16362e5c2d986b90d7600fc35b8b5315a21a8c5a085ed0bd2127c3269647246a13c2326cb7b0e0e28d4b1a94ab1de64ac44e3804b237113c6b23825907224da432681051e3503e607c8d1d09e121ae46d88d10876063465944f18b6621ac5828b971dbe045c5ca8b4109e22dbc37ac66929ad) (ReplayFast.packedGroup 6 0x331471a8b7b17161f045968b4124c62dbab09d6bb01f216e45bd8261000236e4b09835b0f061c1c6dc88d516a62cb45a08b6f08d212642c59035197201ec86483c718fa14640fe56b5ac72593a0fed4ed1b1d03e600082612d661e240fe8b912d6e5ad446a861d138603e486456b79a2e235c1ab96b6ad630a2417b41fd83fa000413096b30f12544485496baaa232354a8850a9998a5ae41a28e352a1a2c1458d8b7b15a22d045b78b8b21521f040db8d912d620bdc531805d219228dc4fd89890b9623cc29382eb0cd6118c8dc50a997161f046c890a918295aee00082612d662e42b5cc3451a2e235cb5bccbd0a9a48c41448bd483fb000413096b30b7236e47d7889311aa2e440fe96b5960a2dbc58d8ad116f65ad49f7c2c715d6570c6fc8329072e0e644cf899d14ca05ac4de93ef1c415ad65bd87bf0e0e1f5c3ea8aeb1bf2283c4cf89a1072a0e645218a2d119e373c6d78653122a158c08b41fd9f5e36e4b5985c10b7e07f400787f51772230c91882f9035e01c48fa56b391a651dc5ea93e2ad630d14aa9930884c309845c156af8386393a952c3cb25494eae471862103260d8c9d5803b24a55ab67e18cccad5727ec2e854f7a9ee2deab54c2b30419569601d95a4ad4f1c1c5bd56a38a9a20429d2cb7b216b38745964fed83a64e9439b4cc5902a2e2a130c5b30b72098220dccc50e8509865cb90b529ea00047f687790eee106cb518260ad4b159c29d85a8ad4753d41a2953117222c145a98b2d15a22e2ca948499102a3b74a1d8a451636264cad085ef262e01ec91f50b58b722e5c0008fed1d461de43bb87292c36437c85a90cf09de0d5c81156a186ae4c5a867c35d0c4201c40c79490a16b3fb420d80010e52586c39590df0fe23a8c3bc877717222d4c5968ad116de2bac85a858b06ae304486782ff00e22ada751c729068a3a8ab4fd52314d95a562348b2c9fdb16e47f6553f85020a0c17e4fed972e3fb45bd55118c3a327a7f6d53f083600047f6878329ef2d0459684692a213fb620d953f1fda00043c4861d220253daa9fcb7b00025a543c1841b160a54fcb4ecb912a131f4c5a08b2d2a122c6ab43cc7d00f65a1aa9fc41b160a0004b4a87831fda5a7476f870717221f4c5a08b2d2a7e2baab4ec8e306b619367a2864ca7274e4c45a569580023fb420d87890c3a130c6eb8b05178655aa6ebc61d22012f0e76f87070d9e44042e085bf001e067c0fe87bf17222b445a08b1b28764a4c40d8a93152a28dc4c48a651bae58d41758e2108c62f0c2c641fd83fa308c849815f29f20fca7f6d695172d285e5b68b510e0e2e3c59584690932162c9998a171c521aac35689df13ba28d460d8c170e4257e41398fec9afb2cec6be8b68aa13542470854d9a9b22deab4acb0516f6106ca6c8000ac2b2b2c5728bc7162a266c6fc54d98e0e229c5c88b4116de1f4c334966f116a0b8c5498aeb146e27ec1a28c890b9652ce0db805d05f52fae1a294032c29106e5c185b300021dc420d8b050efa2cb43bf94b32c8e237c2dc8b5309322d045bd870715a25a5cb4a8beaa96700045a08b9716de19a43b88b050efa2cb4a598b1b29b22a4c4bb54d996822dec23489fb299552ce000841b16822e5c5b786690efa2cb43b88b7b08d21c1c76f8b0511c216e4a598aeb05c65362b4dc9b91bf15a0e6ad8085065e5a0c5064f458c423d1287ac2e321e95a664c9898aad2f327c1a286212c2b17042df961526115a561ab8c1119715a360c9862101c6494c0af8434997311a417c82f700ba06dc65c5615a3ea56b60d7800ea9670d5c3be8fc70c4e17042df8349097e52cc28e88292c2a21842bd54b39f62562a20dc41b0002237c2d994b2883716cc20d54b1a58628fa5f5cb1b17d62baa20dc0010ee2106ca5854b380021dc4a58c77d2a0d1f265a08b2d16f611a4a59441b8b6600043b8841b0efa2cb45bd8b4108d252c220dc0010efe1dc43be85b9083616cc5a98e352b5a2dc45be8b3716462e04b4684690f920d2c479805d063e0c7418c9602ab5b56b4596834b093238d47a19687a1aa075c18e441b80021df43bf85b908362d4c7d895ad8bca56b220dd69300024dbc83f859d00761dc471a877d16822dec59696950ca61c040c8841b2d0e00c2b4ac4691c5e06dca735693807600b433d85111b1d5a3671a94f515f62df4b468b80ad23200c34388c8ad1b2dc459b8b2315c21f24a9fc4692a7d59ee2d18c10ace30214197830eab232f5432187f72b2152865238a5e94e7190ca508a72acdf19a49a2499785c6229c1cd9293079a265ab36c2bf103a39daa99cbd5118254cab35c5730a45596e4678c7b0e56596ab34cb1515ca37e4565565b82520bf2b22c1d12265590eb2785190f6958a629a9642ac3f2f543218a149f27118c7c9561397aa2314af3c1cd1a5d56ee86f87ad0cfe03fc3284eef8e1e3bba9c2c2e3270909f65e7827d0791569e0aa815f01c5555e1a981c305fd55361a9954c92bf2dfc5b88afb12be1f4c45388b4978f2f1c572550f823e0e92a50c5192941541616a8430a5e700b42a68d8e9edf116c7b7874697d737e45f58d66a39353e43db91d70e6d451e75a9614a067229c33488b9152627ec5ee4fe78736229c63989a925260de43df8fe69f270ba4a744bc785c6271a5b9c7cd14152c7e3a38307130d2c06171837a92d7)) (q (ReplayFast.packedGroup 6 0xf440b88c8eadbf1fbc39956d18d5a44460b886daa17320740f287449e53206c5d94231904207a4a7240f98462392c2dc80f884c31fbc79440f984c25b7c11880f916a62d045c18b6f17225b345bd8707217238a4596866b0cce126499984691bee1aac35689df13ba28d460d8c170e4235bc88895f8a17303e411882612d9a130cb6890b8ad9b1fbc8438732a1732adc11882612dbe2e445b78b4116a63ebc5bd96cd206f2c6c0bc8b052a6e2bac6b4832b010a266c4d0899d18a225244de8f25017a447c20293e7206d098607c96e104c2106e1ae949284c35b84056823104c2235446b96df01f242e41a8889f0c46106a65fc5c10b7e3eac0e2800e88372d4c5c18b8b16362dbc5c88b2d102a1c3c24c8edd0b16488420d8a410d561ab45319601058e0afc65f50b9adc208c413088d511ae5b7c07c8b91217257c41ae93aea6734ebc56850b9960a2bac1718b8317161c3c5a9950d16f657c43e0905d206a4ce422c8623003642e2b70c5b92dc1464e2479192adc35b34582823104c2235ca8696e09d77230c75d90c8adc32d4c5c18ab717162c6c575870f2dc15b8e5a98b05156e2c6c57596e185c643146b4561583a61cca913c1cf0e65098611880f91c962aec118826126fe08c407c889911362324466828b0b7e16e4b6f83f110162fc42a585471b1e00ec260835d06b6489a130c23101f21a1c344826118f6431a714cb9116822dec5a98b8316de38a4596426184621a1cb6f8261219252a4b5b8b83160a38d4a8695f12c29498e3e09262adbf5acc11856dd90f63b242d3569b960a2c6c5b78ab72a6e2bac568969b1fbd5b6e0e88d2f2db3109c11f56d7a466074411f823b059e0832118c5b904615b2e4718c6a941f1504398423181f208c450796c986ae5a76919921eacd307446975233839648caaf0c5490e614d563119354957f0d8c44d4a0f941e03e455f8345255a42fa55fc0f90462283c55f95b52ad52afe07c88df157e550c55d84ef2b6b07441ad9232aa8718841ae88a0a55b18849564f6f8e02550c3284abf91be46ca507cb9717062c145b780f904625b2c55f88ed15762d04b648ab706ba283a55fcb0501f208c4b659297157e0d145a08b6f16a603e43348edf275e2c6c5968b8b15a225dc24c870f15262a34ada89fb140e2904af082eb231230cc7b74abf96822afc5b752978fce3ca63988ac38e6654bc0e981cb27152afe3348edf163625dc549969d13f61f9c94b9188941f03e455f8b4d15b62c2c1cd8a0f275e2b0a55fc669114e2afc58a8b0715aa1264878858b05c61aac356966914522a4c37088b5209a40040bd87d91e5159a64fd8a07148226242e585ef0e221c4c0218bed11ea1d2440e8bb2957f19a44bb8a93152a2a5c4fd899d13c22994516918908b21cd439881d10f7e2afcb3484990b164abc2688e2110a21b841629152adab072c60356d3ab56475c3dd56cb960a03e4b6596d18c460d7444f56cf88b2532ab65d6cb2d9b0d1485f56cb96822adc5b796c98cd22c6c4bb8a9912124cf4575569dab6a57661718aeaab6b2a4c5c5870f131143d61ae9020a1a756d456c8b09154a0cac5998b2f16122b645528fdf1f8726e46b4423184622e5a4c2c70713093d5623495d8846316e45bd8b0504622e0a688c8e30c423d52118cd110462238c07c8c3b1a2208c447180f921a643d47e150d39a2208c447180f90c3a3f0e1ab88a084632dec582823117052aee1a2889a84632aec118969c9ad30b8c1958d689577344430e80f919822aec118835b2ad52aee688861d01f2227a118d6c906ae344446f80f904622a86303889884635b241a28d112d923f0c569835d15da2bcc57d80f915422aec577861d04612aee869835b15753f0e5c18b7b1a225b24b65835d0e0e229c07c8fc30463237c2d287030df604ccab18195007600e4118887b10f21fb441e56cb8e0e229c688861d0c423f0a87ac8a70c421c1c7e146f785b608f411f81af041a0ad415988790dee10e27e1cb2d16a62adc575849921e926167e18984ad93344407c88df11355b0e0db8c16a06f00641cb9036942f2e043078623142d5ae654c8909267934466888b82a927183c44f50338c46227a688cb971a2253645824d1197062dbc5cb90332d860d141ad8b41160a19a458d8aeb1a222b42819cb6f170616e45cb96c52d8603e444f90332d7242fe2e085bf23ea56b472750339682188c8198b04930b1c1c4c28be108d257e4a498721102642fab63cb972d8b19a45a056c381f230c2b60c053025201e2b5fc365113d5af65f382f8ad771c1c234906aad732c145cb8edf16362dec57589770e0e0b8c872503396f62c6c596839b2065586e2a6854510f503e62d980f89c5312642c58e2884c31a1c5ea90c90512232a07cc2610002584c07c40a1814248fa501ca0314be213ab09cd1b0ee21de4394864d2be61fbcb0d537f9f7a5a44864464d8e520d142e085bf001e072c98b94190e6e01c463d40f984c20004725864d2d7603e43c185b9170640d69bf903481f303e45c1464d8c9a2e0a725c8d50cfa270c46490c90a82151c72592f2a6ff235c9bf8cbca06b2dec3838b53165a2d0458d8b6f15d654dc23484990b1637dc714903513be27744f38653146a306c48487211ade1d0c18192788c9b000407c835b0f0609842dc96bb2c265ae446a864cad73) (ReplayFast.packedGroup 6 0x3752b7ad6ed243e00340e58c09005a55241d9810526d20e3412a83f50076148ca7656ed8056074c60456e3a46a48dc17c81d32d825842b4ec771068a5a72b5fc5a109f11936b1188850526193447696bf206a5b365c18b1b172e2e445c58aeb15a254a46629513147a3642b5fcabb0eee54c2b11d6230ee21f9cb53d6190e65588e44282932c46487ab4bc35d2d2348d491b82f903a601c401856258cd22e5ab11c1cb04b6588c3f987f126d119369bf83b52c661934b3c88c10d1258947845679876a26c463d8803100a04149b48c83215e09541fa8163007638da326d633076a0d14326923305ee589463d8105215d58ce3f7962501b31cdc06c8732ac27191c1c74de793c6379c491556da16e097aa84c2c715a153661e982bf081132fe3bc8cbea99f2cb49918aea8f2f127c3cb4ee589323b92a18d431017950b63b8900c937f21244df840a9f7b3ef49f7d69117a14f16335933582ea1b6a94bd63312294a5615f8848a3e750b446451e18c461e0cb5f519da6865a8a8a3c8d3242e1a1c3448bd11966232a861c48f09e942a618f933506493a8e28f956c9a0b18743bb88a0863303e435d86b90dd21a8c5c196b71f8e2d4c6eb83188dd30d5c471906f1f620c74374919d007d0c665bd8b2d15d61c1c18c4bc3960a2f0c7518d0517053a8e46a937e9c9b1de48564d0581f21ae435d8e4d0e1e2e2c68290a9068a3a8a682cb8b0e321dc468292969c9b03e45a98fc70d4639348548345217e4884751cea3255a3a6a85fc61d144142a6ab5903586b61de49d74e4d91be1dc4aa18abb1c992f0e5c180f90d462f0cb59867d11aa4854a868e3511aa2e4491095112be23a64b714bc39f8e5a9c5e14fc7914e2e5a5e1cfc7206a2c6c5cb8b7b17220e6ca8484c30c3a32345e194aea06b2e4458d8b9716f62bac1cd87d305c6430a7e3c8df1f8e4914b4b4fc791be2c6c57596e305c6550c4e3877f133637e4568429385262e527d7c66918a231cc94a91889dfb07449198ed3847e08ec153820c928305e41958d69128246d26a3d1f72cf21b6a149cb830526351c7d78b970526351c769870f0e0e3f1c77e8af89f8f1c3ca6c8efd81f21a8ca678ee30d8e0d5c3bb923317164ebc53c8efd1d721b2c608816302ae10c2769c2931a8e1c1c9838b7a9a8f2e0c58296b71a8e3b4c5cb835701f21a8ca6c94cf21ea42fa769d6b7172e2d4c07c8d470d465364a6788a721ea39326a3cb0511c25adc07c8d470d963b4c7e58c3b1f8e1df431393a1228e1f263e48b969da72d4cb5b8b97114e03e43518c310efa5bb26a3cb4111c25adc1ab80f902c605840ab8c7d086a10e41ca8b53172e0b6c07c86a31a8d39365759699156d351e726914516de008433480db0bb601746a34e4d914e393456e96991551393633485db1526281cadb431985c64f12149cb83160a0a4c387870706322decb0996cd17150c6607c86a316822d4c58d8b6f172e1c4c388870710fa0e6c33488b915262a5c4fd8a07145a46242e58d4b0bda1b6402191211e690a4e5c18b051682393407c86c71caa0a4c7718b91206a0d148498c7d040e00240d983191da601c40638c9f113e23b43269397215140d607c86c71caa0d3c973921e9c9b2d4c5b78e4d16820a4cb7a90352c265b34af950359c9a03e45a082932dea3b8c3638b7b17222c6c56895f127de1efc81a503780d2003a81ad1f32c8539365a082932dea40d47268b6ea06b0d6c07c86c72c260744919820d046e478417b4e4d81f22d0414996f5172240d42618e4d156e40dc5bd56f5852603e435196f52dee3934ab5568786b61e0c44d52518f8220544558e071b22127c5318a69146e262451687cb0e460bac8fb91ba9b47364c6d18d689b3731446398d9b2d790a4e07c96b30d8e395435196f918fa058401f856b0af22e5c63e807b21260d145a992510bda2814639829309325a1a928c07b0efa227c31185ed24fe28140d78c73040e52b41109250adf31a8cb7a96f706ba40ce3be9032adef2e5c4538b532ddb5764b7656f5972e229c55b8b5315d65a6617196991b2552b64539293295a22d2b79cd91147a36bab78c3610f062282b77cb7b0fde2e2a682c03f16f62e2c3f38d04addb368424c8b2cadd718742d291ad003a493a682c8df0efa16946824faf9a363ebc71a4e4990f23924439514586c6188c8a256e99b262baa726c62300361e0c78c86cb02c2055c72656e7902a498ab6dc5470b553b1630f85a51d8948ae800922aa7d30da49f45223866e488a833c8d520cd3a6e2dc90be8143002405048c7918e3a6a9d0c3bd27414fb63bd93eca49b0ecc926559f91b251dc72e93e293d723744f55183907e460a915c8a724555246abd959ea8770cfcb6d4ef9914e50ea31ecef90c79419e309906680af056402b53c784b64f1aa13c137284d504e8109490918f231ca094bcb8f622f2a868c8e121a14ece01793b2a75b078c9d650b98e2642e2addc6bb2b7554cea99937eabd30f8caf4567d8d12485a087c02f021d46662df9198a8df0034a3754838e1e520a5fdc8a317f5502e1a1940aa8132294a0453478caa4d1a8eac2d52cf9107620e91d4ac1b14a4b065379867e342a91ec03d26f144c62949130a3f3178491e51e38bf647e2227c44f23c5486e145921aadcb24544898bb3217223c2994c35f26515b86817846e991f))))) (q (q (q (ReplayFast.packedGroup 6 0x8406483e127565a8490f40c98526105c4718e93184e1a744e180c90526170401093ab01523a0490f95c92d820d5ca0c40c98b820d2c064831d195616fc00781b32939309e6138b41082e17042df800f295e0f941f1803f0a3a55ccb928c04a95f17042df800f04b62d04b2e97251cd9309e1498417295e309c28e8a171eda4ef2613c5bf0b8255cc6138650a95f285c33f956321be094cabc95810c8e57ba539c1d32bf5105e53982931386105ca5794f7168216fc2e0800f04b659848a783f50f7a4f1c3279688acc317042df83891e2a193c40995730f7e5982a57c2931386105ca7b8417168216fc2e0800f04b652bca2e851d2ae61ef4b92c7bf102659865c18b53165a4d245bd54af8b82003c1499093068a07cc74d87892559105e14984170393558c33d85bf0c8a487c12781c90722486c80e44bfabfe558a20bd66114e652bc90f841707ea072ca7744178526170490f85bf097e1a74a2e9725020a193c1c284170b2a00c40e4955eae4b17044e186512a5e159c288972500560724afd572580622034398873721ee06c40988390a95f16fc25f85c12cc21a7453982931386003cae481050c9e52bc1c5824f04aa00c401f8595082d52be1ca9035295d572632890b7072654bc12a81b1007e1cdc288880c819316fc25f85c105260324082864f243a42a420b85950062121412781c907160a2c39b50a9ab1657241a891a68193170414986510726487c12a81b1036600fc8548fab063a159c05380c921ed598614997250cfe558c86f9660ae4b17042df9725020a193c86f9572ae4b0a4c50b85bf0b8229cc328851d0b525014b2c949b07ea0964a7c921f2d1206d486f81c502621bf431084eea80b5174b954cbf8e6a0a243984a738526270c65f8a7329ed4d9e08597252af529ce65f803b007220ec14989c32e5a29cc2df810b0b8253b4a028ea3278e0e4265fcbf126ce32fc277572d8b7e042c2e0972b8712003ab94c1d305f95c9e085957b042654bc5075367852618840c493672e460084b93835d2b4d5c9e14986210312042c0b290b72ac61be4b92c6fd0a76084ab91c3651db14d9e01d80391076285c2d486fd0cfe558c86f936697e3042c1f683930b8216fc00781b32125270e46a867d138647cc99083b917a2151c5f887010df655ec3108194ae432e44b8fc7d316f55c76016802b10215c6e2a6880caa0f541c5c15719841a08f2b8bc54d0e6143a630590e8918f235c4639320ae2b0b44b89c1f704795c4611981052d135a241c84c71872a31c2b87c87b10e20aac16e570d8052274423745ab89fa13ec2a185aaae170d94a49495f92be2e02b84c77906b63bf2b83cc23194631f2b82c34f21d15c0e1a78e7aae031e0ca54d4a916814cde1f59336ac271f046c854a99c6a2e0c5bd8b6f17222cb4b738b8aa9171cc4467847917a1489e3448bd518f6489a149c5b9052533de04e8cf6a297522c8f94ed7ac265602176d2f507150a4e5c18b4105da0d5c442829307520be4a5488e12bd23b6c8a597011dae0e44b60914516f658345964ed79dae4bd2b80c3a91db64b5463b81d50fda03a2b06c707197131de470877f18ed52a65c1914b05da2d045b78357110a0a4c1d482f900ba3b6c0db94a90cd2172c4fe8be12a0f2dec6448b90a9530bb4b5b8b96a2970bb444282932c323b6a810c3630c4d285e50b921e984f041486f4beb86c6408250bc7f12ccd0bb61768b528c9b0744a54450993f626242e482e705ca452a176cb41184e193450b96b317d618bc1768b83172e536c71a8b6f0a120d745bd86691de659bc45a8a93146e27ec8c48f250b96118c0238ad1156e018c8dc42ed942e5acc5f58c270c9a22141498369068a0c045b78b7b29b638d4b7f8b970cd259bc45a8a9313f646242e5846300ba011c536819f05d9309e5a08b83142e5acc5f5950706b619343178b6f0a13536c71a8b7b2dfe2e5c334966f1b3622d45028a2715262a544fd8a4d1e4a46242e58463008e2c6c5c58aeb2da20b9447c89ed0a122ff440f882112451426284960d184d541e3268beb142e5acc1ad950720663a6ab7fcef3172d35f65c78b85114635f2738c2e711f1285e5f5864d2dfe1d3c5b78b41142e2e0c58d8b7b17222e5c5c58ad1198a4e747388d90adff487c3268beb1c6a221414983b5298e5bfcb8089b10f7e2e0c58d8b9115d62b4466296f2ae0300243448bd5038e08cab7fd21f110a0a4c1da8beb0d3a0d1417b81c7036206bc5ea936924860e4461189b10a825174325807b0a8e15ec24785ef1412290c5c18b911b822e2a50bc8ed142d5bf65a0962516dd2fae442829317d65bee90f92d584b63b8ca4f8829007e042c1c892d524695a1e1f6809f18f93b8e4158259293d38a60bc8ab6942f2d045b7835b2d0e227450b862697d719344428293243e002412d96fb11da3b8c0da8e2917d6082c15982b51cd938a65a0835b1c9e3a646718b6f142f285c3348e28942f285c5bc4ee3910a0a4c326921f2df623b45b7825b036e070c0e38beb0dba4da43df96a30a82301477186510216453c7438395172e5bf4b6288beadfb2a4c51b8b83182a2deab7dc25b00120ed492194c7072204145dc82332af21b72b7cc7fb1cdd5a76016969cadeb1ccc39a854b2bf65a76015880cac47072c278464d910a0a4cb11864d0ee25a74b7a56f78cd2) (q (ReplayFast.packedGroup 6 0x1d6cadf81b3205538463438bd117aa1a245dc82531dad34a644f84e304790e1ea5387f50a32233c1c386509a072e445bd87c1171532d63ac92870ea5285e2dc810d0ebe285c2e08cb5007600f45f88d03243e34240d788312de9340e086875f17ed32d6086875f142e170465a85bf1a0a5964681847f2e2d34163af96092de9340eb2c847f0fe234ccb1c4cb5821a1d7c2df8a0f8976283c6034a17821a1d7c50b803b007a2fc45fb84b1279a15b465a939b08fe487c5e88e94996b07d490f4c278ae615bc3a94bf78b8216fcad68faa97e31d542bb8758942f043450b96330ebe2f0c430810518f61cc44678bcd88fe2f4250bc10d0ebe2f0cb198a16978757fc5ea4a178b8221840828c7b0e661cc4a459519141f56b43ac48618ca238dc29e8a0e863300fc1a79336821b16e406440f9972238445bd40c98526032407c8bc311c60d5c682831881f30a4c06480f910c245143be96eb0d7204348684861852603e447180c90c3a5bc476d83a906ae57a4a0e8d0508760be497a81932d820e42086c61d11c63d5a07cc2930192187407c88df192903e61498861021a03e450b96cd11aa19f4510c3b51199285e1498bcd142e28845f89235102200ac9388cb497e319ec28c957b229e0fd415787bc942f285c51087f32ac64da412c87b12af60fd2510d4f92af259941fa95630b823a8cabd40f9821a218407c82ed076a48d4b668aeb0b8228843df8b8317222c6c5bd8ad10e0e5bcc409821294431704b33921c81f30434430829301f22884b664a738e1e1e8a510ca172cb10436430829301921874a88834517e22884086945d0b3229cc3a78b9717062e4458d8b7b15a22e2c6628d9125862982539c2930d720d142df851d0b823a6c90f957304b621ec17b839105f206bc3228c2301821bf2086c293019218741a2889f1442544418e831f05da48d41d8867b0b3e4afc93f82fb012a030487b86b9007e562c08684730a2a201cb1d486185260324376c61d19191a7635d815526cd043601c803d04b216fc1c9810d215103e633e869c81930a4c06480f917864c1c18c40f98526032446f80f91db60ea41ab82f910c20f849838a73003e5b041c892f50efe1bb2539cd111d021dfc010486187522edc21a81932d811bde46f82d92ac61c04215889a8ddb237c1b086f72359043e957892081f303241499219021e03e437688df184e3b8c5cb8861072a2e0c5a08b2d16f613bc1ae960c90f748d41c2921b0a821942430cb41165a2dec7aa8b8a85db0e341c58105021a4bd411942139e2a4872087c6ed01f2032414988df2696043c613821310b221841fa85c110f619ec33f923505da57ea430c859007629cc41e815525aa591c2df90f7246a003c938956284270a4c06488df01f21bb4613934b021e2fdc2d1859d10c200fc91a810b04260e4433f92f51e112fde46f8bf707ea1704141887b10ee19ec33f9563196b0a24afd4bf791be2fdc0aa90f70e0619ec33f95630c42225c2e095fb038e57b25fbc10b05060e3485b839310ee0eccab18bf72af5309e1498f4514f30d1474d421382161704abd82131d461eda43dc87b0c421bea087c6ed01f20324149921911be2aec08783f50076042c53c96fb107929e6a2085a3246a0e449a8827f2ac64a3c407410f8526032446f95430dda03e490c85c1050629e4539803f0b3a3b24414887b21ae558c03c810e94f326cc43992352cb2203c86b828904650a0e16e827905060e2a539c03b2e5a20f23fec6e907251bb614980c9097f237c71f42cd8b461bb410941c98efe308207cc2930192237c3b880f903921ae435d82cd007e12fc8a782a9055e32d443987fd26d112fe25f81052d82202408780310b46340c65a44bf871a0e4c91a82a519690b3614984bf0191072607c80c90526237c16681c9007a16741fa85c1097e21ec33d867f14e6558a43dc7010dcb05440ca81310719072614980c9059a12fc01f81c911be1704372960b2e211ba62e0825524391b9691a83b30b46473225fc77111be550a166c7710526237c01d803911320b34b93883d0cfe1bb44048870859b50b42df972d2a5e34a4a7640f981920a4c46f8f4501f21ae435d803f07d6478c8cc40f98526032446f97031e8a1dc45f880f9007a1674a2085731ede19fcab1880910f60a0460440f9852603245f888df1e8a542c2e080a72331032614980c901f22f0c35c86bb0dd20b3418cc31916090b361498bc306ae238c07c86bb0d721a8ca4e801f262e5c2491082cd097e1b9415494f90876064486f46e5886a10cc0c882ab054a437c3db44bf87ee20ec53c8432859b30441dd85190fe24e2a064c29301921ae435d84bf11c6309c372867b2ac600fc1669680984f0a4c06484bf11c61a8c9908c2701921a8ca029220a93b34441b181930c42494c3bc8020a80b0a4c25f88e3142e4f3c76d83571d0a57a40e9941d05f200c49f7c12f08754eae0c8813a9d03238c1b1968c897f032435184bf2441309e5a08b9717062d4c5968b9116f6352c92c8e10979b23548a5469d91aa4fbc46644bf8526032435d84bf0b7e17043258649001e30148a78388897f0a4c06486b90b8216fc325940481930a4c4e18c27019253da20bccbf179a1cc2064cc270526105c4718e930042032433d84bf07c24eac1ab93172dc512fe14984bf01930a4c20b88e31d26) (ReplayFast.packedGroup 6 0x1b9eab18645049e57fc1c883f5050e08045b240d7a43e0034004810d04260a0c166803d0076270c5f88c2703ea08040d983f507263a543228d05100e035c2448cd12469035e30e84b10b32227c99786fd01ae0072210cb911b222b42166ce63243d0a0e109810d05061d9446f8421243e0034698803f021616e444c861d059a12ec3ac81b307220e4c0aa87010cf648d2210c8df0eca3dfc2df85b908411b7612987ed0f6d1a76006800900720f9441c8e808843226430e84ba850716e490f800d05060434210876b09761a7436e8d610072042c41c95dd07211b760d781b10dba1d6a34ec5b9243e003408684210ed612ec141821300121ff46b0803910723a0491a86e70cf61a723fec3950b72487c006810d08421dac25d821313860a0c3af88070e9e0024a6d81af050e1d6cab188130dd21ff42be8b97116e2a5453288471721108690f8283021a108443d8d610072042c41c839103661d5243dc1af03621d5436ec6e90715108608682130b72487c00682831e1212ec30e889f001248d41d982ef245219ec2cf8d61292238cc27f4387a4da3d5a141c10d243e002400683870ed616e425d8bc3021a487c1c3875f0eda0a0c12d810b07224f1c3a681b510f60ec436e4387821a487c141825b0d42042c1c8887b1a990e0e26a86fc85075cb47644213821a0a0c3b28213243e34c41c1803b17e208040d78edb07e90e0e210810d05061d9490f8d31001a451c10983cb0d4251741f2810b0b723a8c24784bb070e38dc1c19235076221ec2d082dd1aa21d4443a4d51a9b606d41778a5916822d4c5b78aeb172e2adc33480851b36354271bc009072206c4119802d2a9238da1c3c00906b6070c1c34ea3a9b6067c3b283690ea630043ac8813035e06cc1c88395076630245a08b6f16362bac5c58ad1172e2dec7798669065222dc3848bfb15262a642848909130230342014421a43e4b54141c421021a487c1418e631d461d7c7544ea3821a398c01e803b17e207d40d78ea325ba12c4684856d21524e6a771c36314b13a8e85487349cc714744188c048507487c141848b0c8a3842141c213243e043414185b90012108401e803b07ea08045f8876d0ebe1dac0108e4f1cc604141c2864503322334467889111261efc8fa80e500ba2d045968b8b16f611a438488f29cc738443284e4f8ae615bc6c04e118d0e2f545e887c9849e0e42210c421021a1f243af876b25ba04343e4876b0ebe487c00680090426096c2dc8ea302160e449e3874d036a0a1c43d96648f93084c90f800d08420f2c08686a107ca042c47685b91132226c19387c929b61ba478487550976135c0fa81af03661cd41c8874f172e0e5445b8b9115322fde48489ab96363dac56847c9821a1a84085825b072226aca76921b0f751a8665a8ca317f21d52210c213021a170490f800d0b720a0c37486a10ed612ecadf875b02161082350c213021a487c14186e90eaa328c08586a08dd30adc41c46a1a43e10860d983b507210a0e9ca959104b6233c1c881051771084e2dc8213228e17040868765084200ec01e882d17e234243a984b50ad2003c78a81f503663a541c981050506238443c841f11350a0e3b282831cc620243e444218b8204343b286a111c2487c698803f02160e3461d889b06c610849c446a18b8204343b2921f001a34c476b803f104e042c1c68393036206cc3ac84bb0d4200b409c8e368d43424c1c3835d015206740b24387a066393a109c5b9021a0e1c46385c104261ba43508e11243e2fdc7548bf097ef003469088c71d2a07d49e7854525ba285e258939a8d4300f49a1875f17e2285cb8d87330e6206bc2a4825f0d41285e4188f151ea212d400746e9842604341c388c726861704374971b142e2fdc7548f6f02192fde374810d070e231c2e0821326865c6c50b800f17ee3aa63b592dc97ef3c2425692dc942f1d7c39987311e1211342a4800f279e3aa2374c213021a0e1c46386e9233a3d52374cf550fe24ef2109c387021a170424586e9042616fc0078a17100e2fdc771876b19ca42a622c90a89dc7122c96e4ce597e23a549e7854f0ada15a43a94bf7807a15cc61385110ade36043b693cf24aa1d6a50bc5bf0b8204343af8bf12b5a3a545fb873508fe4f3a374c3870b8204342df8ee3001e33943b58ed710720ac4895448b91ae4c821c3c5b9070e00f401d8a17021a1ba43b584b11a1215b4245921f001a3004690939a89170e1c086803d00761ba43b58d090ada20c42588a170b8216fc0078c0127361164245854b136242a65a08b6f17222e2ca5a8b969c233b1c708919c8dd316fc3748a17021a0e1c10992dc9eaf3e7c59246e98b82285c00783b5298e0bb2109c5c11062084a1c3c3870b82285c08686e9233a3d5c3b58f551e1212b40078f6f9dae19148a488389eaf285c1c386e9233a4b740868f55ae5a576a374c3870b8223b40868ee319ca1dac44d8f09095a003c76b88392b8a1ba4177838a9e131d643a982b51071339667285bf097533962d68387142e3b8c40385c10b7e1ff6086800f09123a0441c87fd0dd25714082864f0716153c6724ee38b820434b9685bf001e3b26a758f149d4712ec5e1d4eb2b7d0e1e5e1810d0b820e1c764876b0b7e003c7518ed78eaa07fc0d9925e9d9304341c385c10b7e12ec0078e811d4720e437492429d03))) (q (q (ReplayFast.packedGroup 6 0x501447c8957124605f440b9135259658e2320cb91172e16cc5bd8641172a2e2c5a08aeb2a6e2c6c582832d1f2519065bd8b950c821aec35c8b8b250206dc6b0921e8c8319045bd8b8b172a1c24a868aeb160a44b4443464191de47cc510864117aa486c13f8390acbb2d04b4a8b7aa6d34da459e5659a5022e52559c32b1565591e09a827c94ef1fb453b8872ac7358e448995192c770b9c4785639a24242cc29b853918c1582e3b190ac87033f6c1c04229865a4a8411451cd8f861f2c8e68ee6ac13073c6044229973629ec66c8bbd1506290c53e8c73065a379411455ff8f9e1f4448b5383957a0cec55153378b1a211a941c2bd123d44d69458e59108d37963ec9134845331cc95889170452480c440849f266d26068518e2085331c3c3a2849f094208c4938829910fe4e0c1ea929a853329244e39203130227b414c479b858e077c3cd840898931d0c6248b9a84532eb438887132a3200d46f24125a1a617244fb89fb177a2a4c1149293116a04949418ad2abfb116470d55fb8eda36229c9d54904652cde59f8b3b166e4e4aaf6cb4515ba2d9c5868aa916c60b8c4558d690e124312af4c9930bdd5726b5c8976947b28f46d7558b8eba1d4aabed0012afa48aa189c2e31d1a1e5ca0288f103d20f5c0458312a6874d0c57b54a7903a529a9a1cb032ab6172c57c888714fa31cc51a95a315fe047c9a1557983660812ab9d3292adb06bc10655278e124792a8cc917122623e4a02808b2109542e0e88738a9f351ac70d4bc79c6a2e145e38cfca9ef074475d8d2e9f574dfc3298bd511823eac6fa54eb84f6097a9e3c1d106b20bda96ac4a1278d416e4438a8314ca20543878a7b19b2290c61987971792242c98f81e917da2ecc2f6896325aa1f0482d928093b327644b354b5858a1f1c42454af9092211c89091eca94f07a4962549d8f8222ac40c82451b2252846014a399e4a28e43e5549183f6519a810c09920413e4e4458a7d18a22a1c484911f115628d453d8709250247fc3e58bad22ae3e4aa45c46305d646eaa31c7c7284b0b0c4245405923e23c404591c4a7d71164ae053c78d5617a29d8c4691b1a339c0db939580ba45a29c4c46919cd4e162328920a6d32ca42348b76a6cf4d841855351914e0b8c88653438e0e58d43348c89253209c445383a4a66f44ec1838746a63f1ab48974b9d865a2e7296ac6ad11fe2ecc4e896e11bea1b441378f7aa5470cb44478a8314f6290c5de879727094a3e99d9462a4e3127c2508bed0bd9498e8f68915072e100a92fc397122949563af8cb4a41f1db466851f58fde5b7c3948736a3c74a4c5784bc795fe22ac5e351cd88c646ec936519d923e0e8448950d395e2434c59f5199910e29ec66c85ed011602346c985e91766248c49889d700ca12948f58ce6966f57f459d4b1d965e2cec58e8edd166d452643382a50f6d451e404948ca283486c9d850f78ef64faa768c35f1da11e9e0bc832b23691e963d287a6a1d705bc7894c0b84d2302c89850d1ac9e43249d850b78a6a14bc36c50a98f0e4892211c4230852494a82dc8151792212413593609f1b074c7c6502186860c7a7e1c2d7039a08fa7d5c1d3263d3dbe01080da9ed731ec01888cf050e1cca7acc88717de3a827abcc112e513d561ac93ae8f4b21f43d24f038b0a3d6276bc7c120b6221a706c1871c193b2625684f49d4754e41d8827b07213a5622987529d0312ec3a94e3783f650a2719c61b2e45384651b8c889aa331cca3a4d4d8c2e3232694cfc3267928f651e915c9a0b2f7c4dc8fde986b1ddc61a4ce58932356a668c833241d2fee0fd834f17874cac73449f991aa22624e1cc2708a632d2463d42514d921ee41987bc8ffb0d7452c46f786b634a2373ca611c411a760d1819889db1c24931448b91c230ea12ac10d042609543b28c30854f00e4153440da042226a176cd31007d095606b82550216058c1768389243d0eae5c78b2b16da172c4fc8dac85db035c12a816302161b0c01c8213021a0a9c01c803b1072003434e90eb1dad095606b810d05da16fc2e085b904aa003c73186ca84ab192c2dc85bf021a1ae412a921e87274bd41c842ed8426035c08682ed118e122c1f083e30c8200fcaf58e110aea450416642ed81ae0434176875f0ed616fc2e085b90c96003c12a86b925b90bb606b810d059a00fc35082832a4d084e06b810d04261d948a382cd243e0034698803f0d86042c0b18eb707260e2476b8395048206cc4098759097648d4b7c8b7b17162fec5cb42cd8aea15e43a9421381ae043410985c1243e00342dc864b04aa00e40b1838910723b5c8758e8084ab00fc12a83930d420adc3b584bb1e050a9eab68392851b0aac153875485070ab415887548427035c0868e8f007a00ec90f864b04024a8a06bc213021a0a0c06b876511be20b42ce8c2710f221c414295630e021bec32886210dee054206bc10d04260a0c16689c3243e003406b828d0ebe13b440382ed10f63b6c0d881c726d10bb633d95630c8a4f3c3e4428d91c600340868bf1113622640d781b30c3a3eac244880705da103420a828d0722558c3fe42ed97e206bc61383ab2ac6339206bd21f001a04341098283059a00f401d89c301ae1db43af84ed100e1b9c43d923505da0fd472783450ca20bdc17c81c7106921ee2888cd08ffb04143278cd10061) (ReplayFast.packedGroup 6 0x2dec5a0965d11e5032658d8b9100ea2d04038805d15a22e2c5b78a39160a460c0648b7b291649449528669172e31ecb3c548b8ffa4c8caf852a586ba2dbc58d8b9100e201d456882930ebe1ff444d88ed2d0231ec22c961ea3072dbc58d8b4115a22e548c183370cce36a251ccb6f163601d45a0805d15a228e45ca88ef066e36a4329866914422e5a51cc07516de2d4c58d8b91168201745688b8b04aa2d8478f865511524a945bd87090f82172c4798a3913ee27f4628846319b226bc5f08a270c6e1c8c8fb8fc523754a9603a82551636017456890f524a32d045b78b610caa3c7c5c88b2d24a236b422c96ab145149465c88b6f16822d8478f86552d1a4882064c07516de2d4c5a0805d0e321c243e088f32cba1ff45c180c91e3e49428c1d50d160a2dbc58d8b9116822b445c58b9511de0cdc4438ce71b52460c32a866b16c24dfc5bd92812916549a8c9ca7d14f62a146288cd9145a17244c786d908b2464a882cb6f172a221c53d8a8519b228b48c591050db53f7e023811f1789386670c8d8486f70dec45d8fdc86f701dc1bd8e3385fa22ee0e586338b6a5a821bdce33156e5ae458d8fdf254a2bac195802d072a432491a8b97160a54dc76f85b10b6a16dc2d982e316a640d4277800f16c22f7c3af81cb1336368c3998c7313521efc1bd863311754a9603b834519820bec17c872d0272178a7efd6b9163638cc55b8b2d00ee00b4309860316de05e4b718aeb2c8a0d1456882f90b660cd400990c9246a2d8478f8b97160a196436d8a291462251448480bd254a3f7ab71c5b30c262dbc2e28d130c065ae458d8e33156e01dc0168f1f233237545cb86532192233444a82f8ad730d5c7884e339c6600849da56a18b6e003a9dac07706ba186c9da80e497eb0ca40f18bf51b5d280e0e583f90d9e5a545c187770ee21cac5968b91140659e45d491c98d9e2d4c78f90f094071dc45c882c70eee2cb42c586cf0e56074c0e5969516c22e0c1078e5f136216c45828b531e3e469424c8a03141a204c66289a3239245446fc909315d55a562d98292ad1b0b1c367875f0e6a1cc40db87bf1ae2298c5348975145a4c3c6d68ab708363c7ab40c2930ebe586439a567996821b3c32a8b6126fe23bc149875f2d4d587e10786cf16822cb4ab48ad10b16587c6d6966514ca278c8ae84cd1026123c7a88b83021a331478f87b52a5e599e9ef8ba8ac3f3d845a0515393fa31444f18a2709a6454c37055dd877e235c4654ead80422b445a08b7b2cba2cb45c8858b2c3e2d84aee865527e617241948b5318a22bac5138ead1b85587e5c88ad12cba2cb436782931d8e16b4b0f96650ca616fc24496b4accb27f4b21c5c91681587e532915d1026587cb2155dd95a22cb45bd8b912cca19542c585c91bea4fcc4fe8b9516a629944f1915d1bee3e2c409848f156e106c3c48ba92bba1edab32cb91058e2dbcb308b95257a57046fa8a83150e245432989e3121225644d888cf160a0e54a32840b07a20f3c0be8bb30b023e2ab30c8d51196232434890c8abd70d948a655b586b6453408654058f0656d298fd70527fe1874305810d16822dbc5a9934716c125065758b1b156e0cac0bc80852d662e4498f8fab160a35a44a08da3133626844ce805d0d561ab451a8949132628b44de80bd0bde53649f3840512462ecc5688395023e24441ad926300320bfc96484c7036e07443938b7a9a030be491b80771a014c7e7d59536a3331b3c2f28b611e3e19646ea509596361b3c2f2825516822d8478f905b8caa37527d5c5b304a934de69b8853119d31363af8bf127ad312686f873703a6072c84a938a85330a645ca45f98d8217e478442999722312414c8c4d13d62e5a626cb970b66312462682989b770d4c9d74c4d95d60efc3518dbb17162dbc5a08b2d110e2a0c5218fab233200045c1870f19021d1482d8ad103ae2d4c62686c30d820b3c01f5199910e29ec66c931e9f572cb45c58813198a205c40c8b830ec23fc45a98fab2332233c0898c7aa63f1a8c3b094050d8e2d4caf585e9091e1d4a7bcd31f16a536ee1df84c3110e2a145168a8314ca2e2c5b78b411206162c7bc86530cd61b7c46787bf100a200c4238851198a205c40c8b8328ae0ae4056816f003e247c48982c315a21d8c6dd5457a3d22ada7c9c141027e0c32624cb9505322e442dc86a3110e29ec66c8aeb17162dec5a992812b6e06dc846950d160a1b8e17195268c8309243d44299972a2e443718641172e3ef435d86b90d6e1b3c3178b8315d62e2c58d8b530e1e33146248b9b0b6629f45418a7b1f2629945218bbd19b20da4a5a82989f7b23bc9bf46e3972a19045c88e350dc61adc5bd86a317062bac58d8b53110e3314624832d14f6523c66c92708dc716cc57586e30bca38d43518b8316822e2c58d8b7b16de53f44438cc52dce312c76b846b08c62a0c542858314ca28b425194b523ee515a371cb8316822e2c5b7905b16a519065c88b970c821b8c7de56398aa61e826afc1ed0116357aa02c6c109663c227decb950b664dfc47786cf0d6e1ae435d8f93aa1a1a8c5a08aeb2a6e2e2c58d8b0516a600fc1968b9b05c6368c5d6828f14fa29ec5438c51177a242488f830d011602347c946e38c823ef447786e32cf147ce8f688509f272224543890914f633645de8a8314ca29f462887170e2a)) (q (ReplayFast.packedGroup 6 0x2cc45a1d24f09f616ac2a18fc300612cc63bd87810f062cc204bc09300360d7c07080691da2061c2118a1b012d164e86e85fe8847031c0498cf11686006c1af809301c201d402e8b471a1e108c149800116d20b540188593266213fa5b4cb430126006c687835f01c201d41498001047a4ca40d7921e96872d1c00d876f096213f42c98031085f073416a9328884700f40498ed1030e0d7c00d8b430f065c1474c8423085e531cb8c4b43812a024c768816700360d7c070806900ea01746878b4316d23d545984b6986be006c16d859b047a4ca427e81af0952003a5a1c77b0f022cc65a18b6f1a42221c53e8a7b16d2314466c8ed3165e2cc42f3898e9a432cf45ae8b4f27823b4c35290ec818f024c00d835f01c201d402e80c71e3215d42b58783266213da5b4ca7d150a31445168ed30db62d5459f46cb99ce2d02063c01b06be024c76881871436343c06386ca9437070c50d803e8d97006c1af8093206e0382063c5bb0d95025604a809300360d7c070806900ea2d1c18d809788aa003a04ac01b06be024c070806900ea2d1c18d800f077e343c04a96750061025623984fb09ee1e042c996db0a8a233a049c0c7012616c404b8b47012a0c6ca234b578a9a1a6a5a3c35f00e2063475f40958126026c04b80c706be006c04a85bb001e070c50d803f095e13dc2c99558812b024c04d809d012e16c45b480950f021dec1af801b168e064c060818d16ae00fc9aa8473001e070c50d4b5788b200f45ab800d08e608348ea803096af003caab83a925b52d1e04985b1012a11643c180c706be3afc02e92e4812702543c1835f012602645a38b5700ba01c40608d951cfe3484998c45925cb2d046738b949cff16642cf803f07ce032a690c01b018e02543c1807b1a4213da6cacb69012a1e0c000807b1b292d5e0498b4716d202543c180010f021dec063807b06be006c75f937902ce064c5a14b4786be2d1a049c35f01262d1e03a93b681272da404a878300021e043bd80c700f60d7c00d809324a6059c0c980c11a162d0e5b78b43165e2cf4598959723152d0e5b78b4316ba2d3c9e086a51ba6462a5a1c88714fa29ec6398cd9168e2d5c73f8b51168622943e992409cff221c5428a2d14f6336453e8c512272462c2478b5f16aa462473f86e09b2b2e545a98f1f03ef221c6ca85ec812702543c180c700f60d7c00d8093030e3afc03881f71a43123cb404cf98b96314453e94be83ef057c065805d0f0601ec0fb952308e613dc2be859f0a8a151c29d86f91a420efc46741f782be032c0b087830ef61e0403d800d063633e40fb84f70afa4cec2a286f91a432dbc690888714fa29ec6288cd91da62cbc8c58b309da75a842e54d21967a2d745a7918b144a4d1a0fbc00d02be01ec69c8d210df20c6c0fb4cf98b3e13dc69086fc8637070c1df94bc83ef239c5ca8435110e0e541d495a2812b2da4063835f0036025401d809b0132061cb6b92e503ee003499841f7818e0d7c04a81871d7e01c402e92e501362da404c801b2dae00ec927815902be548c18d8ed309f6073417a848f08a600c42cf85450a8e1be41c696d3119e38d4a7a8f1f15d62d045a98cdb2b8e556a04acb69018e0d7c00d8cf928d25b9c64681f7007e12bc2549679001202546858ed3041a06dc11e82db2a0d07de063946916d20d7c00d82cf265208f40e181f72772025c86e4cf996d2031c1af801b00ea01a403880c119f2548c18d84fb095212ac01f80ab059e5c4a67cc00d038648cc67c803f2cf212bc997431baa4611cc608803105aa0c6a5b4c0c706be006c3b781f916d200fc258946909fa01a42b68ca9194a02aa5b4c76f06be006c4e480c70126057c0c3800f1d7e12b403884fd09f6150c065cc112a0a00c2063c0c713fe032a0fcc1f9059e08f25b1c4b116b7164c27c44d989b211fc6f84b5796b62da48c58b4c968f2d5c5b1918b168d464e32a86a52325568e53e8a7b18e6336467d8b5116da462c5af4cfb96aa568a065c35f018e186430f862301960bfc1ca83bf075233eab73d6450ef65b5a67dcb4116de2e544438a7d18e62e5c33485da81970d7c31180c7019606dc0e88d0b2a0d032e065835f00360b6c3c09291265206bc18d8cfb18215b8e1af8d0a99f707440db80c70c460d7c00d8d0b2a0e1e042d08cfb2dc5541e5ca888714fa28d4a838b96adc7070c27c84732d57016400756a196aa19545af431bad1a08f4218831b04195a3601e8039059e08f46518430a8d30d7c00d8ebf09fa13ec0c6854326ab3044a34803099f70d7c00d9355012e12bc255809b001e33ec01f535586be006c9aa823d265206bc9dc8349012a07dc01f84a92cf14ee6106803d00724ee29aac48f00f65a3421793552d012f1e5c58b7b172a4a045e3568d80f63624b40cb9522722d4ab3cc00f0156522e0e181f304754ee62609105801602aa4ffc35f1a1627fc5cb4e7382be0fda4ffc35f00361dbc4e489ff001e12b43fe954d08e616d42df8ba909f22d045b08b530b3e197c78f910493ff0d7c3b793af16f6006ca458d0b05f255345cb839507523b7c73981f9007e164c25884fd09f2187c30c845916de2d04a65866913fd39ce5cb876f28f208f45c882b9059e1f4c739803f10264ee2b0fcb9717221f4c7e78c88a917024c952c1871d2d494615d83cf2081460e3b087309473) (ReplayFast.packedGroup 6 0x37c439880210f7e20243fd885300e25a5c9b68205007202ac06d81670b7e164c78f8b6f0db6289c6398b971a472d04a568b049a3f11dc2568df100b533ee3b296ed208e0dec0184aa7954e2d146d88b0a974f01643b28d891576115402d4b199632197c584482f972e2d845758b4116a62adc32f8dff1ab51d46a0b8aeb16a62adca9b968284ef090c13b419b9f523c7202cc765206a2e9c02c8abb1132016c0cd861d09ae3d343a8419ba83612ec0cd820517e11d463b2800f00b22aec6708ba718621704769419b851a347a02dcd232b1501665d38765001e40d4b768c3111a6237c2db805500b2016c40480310e6211fc2a1819b19f620b441784bb2625066e66083450c4e0be47b096870791016e46f88d30eca003c2db85c100b240d4618802d00b6562c3ac8b6f1b2a20bc42982050e625a1c63e8485079643d45cb8b1b16c23b44568405b91be234c3b2800f0b6e17045d3805b00b2015481a8c311d3238343a88f6103360bec1a28ed29ec30d743fe869d1edd066e34c819b02760bbc97b86271a12080c769cb9716362dbc5758b5323322ada74cc8df11a61d9400785b70b822e9c02d805900aa40d438c8c310e7600ec01c84bb21ea3a641028cc12d0e31f426b83cb172e2c6c5b78b61282e3b4655b8b05066a4fa274cc8df21ea234c2c986991e3e1d94b768c310eaa308c41388531f121cc422c84d71a1e413c177813b2c22059c8698e7f9ec21b6a737c03d05b938363aa8bf128853656ac5882d24a92a8646f8aa09afb1d94398882f105a42b4b76844d08ee11e401f8759004200c41028cc1068a068c6ca85bb1af9365604c8d94830302640c08d9580e2036a6bec5b508ee189a690ce3f10a642b2687c89911be2dba67dc75510ea0a341024cf98efe313a24bc1e3092e206c3a44cf1ab3a00c2664c08523153256743863298b71f5495d4bf9940e33925e3d1a516c12e264ee8cd923492da630989f896bb074c0184b559b462baa5a1c1fb185d286e2498497176927fe4708c94932f196c99a495f887e128a426cc1510924b641358211287d164e5aa8b5f16da195459f44e589ca0082239c8cb11920edc72e442f8e2e271a212d21b27e9108e3b6889a8637017453642d5a1b601d446290c908fa178a167c76d17f50abe2348a3518a23e7c106d4b30b9907e65828997163503466138522819717345a040c799522e8c1f48bf8812f12b423b84f8812b00c463d8e6e81270d7c00d80931686032c3b781f913920834018809505b651e49948097007e061c06d8069018e12b4ad640978b422d8c416854b10e90256065809500d227fa04acb43041a00c4065835f00361dbc4e4809724122d0c106803101960d7c00d876f139207e4049800f14364a9404a80d100ba2d0c10680310036032c3b784f90a8e15f430c861f1be24a3c157835f0c4616fc3a9875910260b3c17a82212aa10b3e04a8619055e187c5b7820d01960d7c00d876f13924ca466482f705724e2c1ca874f1afa21345318a6113f631cc7698cfb167d0abe5a1820d0062032c1af801b0ede27242c996e300d2003c256847309f10836065876f085d032e5a180950c32188c049835f0036108c1df8425041a1dec1579355006201a406881cd23aa0c6c0658d2f2d510abe1af8d0b077e0d7c06882d5059e427421882b3056e0abc1f18235036e4e5c5e342d580d20c6c00780d100020efc1af82d512be0bdc01d883b036e08b421883e5178e2ee45a7c5170f69257e034831b01a200bc1df835f02222e24116843100ba0efc1fb8b412c2241dc3298cf885ab557c1118c5a841b108c5a180950c32006c10682d500625b8c034831b001e164c239845509f10836211835f1a162d0c99481cd0062070c1af801b047a108c1df809500d20344ad6968d041a286a2c9c3bf0a8a151c4674425877e2d0c04a86190c3e0d7c16d87811a3a32cc435920d0a8a1a6a211c0950c46183430c861f01260d7c00d859300ba5b9c74b816716ba109416d929108460be2212cb97084a170400d835f0b260174b7380950c46187c04986190c1a3a5c0b38b6f12be221c5428a2d169d1096049835f0b26017474b816700365b9c04a86190c46183430f842516bb1e040008b6f12be221c5428a2d169e2cfc5a88b5f0caa33a25a7cb551e3e1b6a4afcb6f171a2cf45ae8b9316ee2d3c3e993c10d4a3f44748442581260d7c2c9805d1d2e061c5a19355003610940e1895f047a0b3c50d800e96b71c1c6c24a1b88e6286c01f495f81260d7c2c9805d1d2e061c5a193550036003c239895f1946286e2548b5a92bf003c04a86230c3e0d7c2c9805d084a08842118b430866239c22a80c68847164c02e8425044206dc049835f1d2e2d0c9aa801b2dce025430c86230c3e0fe41ca83a9082210a46338423056a26cc5a08b95110e29f46288c7312be4d0c7e3961f16f51096049835f1d2e0bfc2129328841b088450d820c968f1dec7aa4b4381260d7c038818d1d2d2cc63bd93ae8b27025430c861f0c46164a50dc3e91c19164e5a08b9516de221c53e8c512c4a172a211c35f003655cc11e40c786be006c7e180310036168427c809788e6003a04ac09306be006c0708d0f168e3b4402e807500d2059c0c38095018e108c50d8593012e2da4598829300022d0a5b4c42301263b440c3801b06be1dbc0fc803e9663)))) (q (q (q (ReplayFast.packedGroup 6 0x2b544bb482f8b7220ba586c39924bd20be2fa899901522e5c3b28c3100b2215456e8b0d0ffa20ba586c999172e1d9461888550bea2d4c58d8b0512ee31cc4cd876518622b742fa8b1b156e2c146b48e9b15d517d65698add1332413c42a80a900b2095478f85e50c1617d49c396ff172e22d454989fb1a2659742e44ad380b2266456e8765209e21540548c31161a34945998b09167e2cbc20d8aa502f21b6c5138c730bea2b4a692c0a916de1d94618805910aa413c56e8b0d16362d4c20d860b156e59740bc8e7e9a432c1468fc25516c117d63b285f51efd2fee7bf882726f61ed2586c999172e2c343fe805913322b743b28855015230c45a0965d105e172412a89f713f64e1c5b089af152618d445a85010f7e561cb7f4b0d81522dbc3b28c3116361d9461880a913322b745868aeb10aa26645cb8bfb1c521b6a687d3bb007d2fee05485e5209e2b7431380590eca21545148a2713f631cc4bb8b7b16822c1471185cb1716017441392070dba0bec5fd8ff4961b2e5c5b78b1b156e5bdc5a04adda59e299c00f8765160202a456e8b6e95ef0f2c1c64add8eca30c458d8765186202a442a904f13324b3c53386030b663b4c78f8ad1156e2cb419a817900261b6c5148945262a52cc05f4aa9961a2b745548d6915ed3416a9b8b6f16362bac5cb8b53156e2c145488d0498bb3a546138e8090ab31742d98855068a26640548cfb9e162e5a62ec855068a26643b28cc10152164c62e860f0ffa32c62df921f04023d4a62ec0a910aa0d144cc8e9b0b252bce5368051118d2156054876510aa0d6c627899915e6180c2dc859295e721541ad899915e62e5a5d3c5bf0b82003c0fa8f5295e702a45b788550eca313c579861b2d892bce5758765015221541ad899915e62e9c12a8592974f0d6c6a6801f160327243194af3815221545b7876506b626646188b1b172e2d4c55b8d29160921563298b01172e2bcc42a86591ff52d460068f529603234c9f14af390aa2a84b598aed9682280632a8b60824b57b457b40d781ae2a848b1860b13320c9c02c81250eca106c0548c3116362dbc55b8b412a6e2b445828b2d2cba004c2e489fd1402314448289e3129624245138f8b1f7e4944a2694851e052a863b280d7083600740548059186221545508593270e2e5c58d8ab702f22b544bb88b5160a1efcb7f882715d31edc56bc25b17512b565a08a93152e27ec51685c90dc259742be8db4954321543b28c3101ae106c12a8aa1172e2c1458d8aeb2b922ada550d6c710a9035e0548b6f16a6016406b825501523c7c0928aa10b261d9402c8b9716822adc3fe965d2312560c4fb8da51efd2b4e59a8e2316712a8606b825500b2049405485930eca30c478f885516362d4c1c9cdd515d504964699217076a232c6599549025a0e4a06bc0a90eca30c406b87fd024a5acc78f8ab715422d145868add1b462bda550cab71e3e2a845798af115a62bb482d8af495432c6c78f8b5516a504963b28c3100b202a406b87fd10aa049455b485581522dba092d0d316f62e5c58d8aeb160a3b7c334933d05c644344dd40d7815201643b28c3101ae0d744cc8b6f172e21545a040d7815201643b28c310c4e458c6878125091e3dfc06b4125a1a6049442ac669105f597458d8b05299632c44bb40a98eca237c55d8d890152003422a8d24824b2cac55a8acf15d22cfc5a883c90026356c80a84ce81af035c092818195aa492457440a98eca237c44c861d1b122a84618818101524c343b288df157636246188aa1113218740c08d248de30e441c5815b229d084e1e5838b2a6d060625d941b007a0602054c76511be362455d80a91a49035e06b8125aa1a59745c58b0516f65bfc171949481af2b6456f8ae315ae2ba462e84691c8902a63b28f7f11be226c19388990c26362455d8aa12a860164618800901521d4c3ac882d250e075c0928213105e1aec06b83ef10aa0bf41ca950301a21bc4073953715d6536c5d3899b18e626a45808af91606359457e46f18d761944378816498bb3c3c5744ba79e3a31741884855ad8201e40978164905f1d9446f88990c26002455085c28ea345842e683c9965611a45bc421384260bf41e290c90b465c3a109c2f100f204dc46841258eca237c44c861315762a84aa1805918622154092921919661a4c0c287010d46080e58d8aeb16a62adc6d18b04824b002486b823305160f2410985c280b7197cac140598eca016400681cb1f120494ac588531132016c30e8613180d016e092958b0eca01649198345001a072c7c4885304061fe460487bf06ba0c9c39a8c3106f6016a101cf751c76301a092c20311be0492101c76500b2072c39a90351a620034618889909ae301c7ba941b097606064169440824b01640e58f890ff21efc3b2923306ba0d141938c091862214c09285b11dd504961bd873500b711645cb8b1b16de2bac5a08b53156e4254a9b8669024901663b2805900162e9c46f8cfb00b633041a28bfb0ea23d449b69205096e113425a82030c4e0084398803f030220223a8cba711be01644298d7c80b7016402d84b700b2016c2268df1174e1d94398885326da08140eb87bf11a650b4a6d848f19f6237c38c8c310e76347c827835d0d8e20bc06b875080b71d94ac58d2100b5347e5d388df0eca016468f8cfb0c4e2254469800b1862) (ReplayFast.packedGroup 6 0xe486e825ca1db487c9bd50dda79e0f9421b50c783f6427e3b490809d171dfc30d9245003e3a2c11e4e3b9c7642762d88b409c772bac1718b8316de23842e2829316c23cb432a8e3b260e2cb4b5d8b7a957f1d9455f50959682197c5b0505b8e021bfc2d2862a9df712c477d45318a62388257dcafb16222b846b48aaca0af0d0c7b44e9f85c6211c42485811d3e522489e8bb29f2f187c00d8f96840b06bc1024c8591ea10fc2e6435f86be321275ec77b196d11ce2398c7b0d260ee44664e1f920a278c6cc8ebd099d1bce3bb8a2f090230d491484ff0de6387c2f14dd58fde307e46487310a92431a538c84308151b1630389f88baf23343498f828b87397c2eb93da8b5f0d5c62b4233807a0fd2064c2330b7a03245a94319868a0be2120c34515d5032684a88d51f563c7c11980c9076a42745b78b61156e05e42db8b410caa375436d8aeb14520d144fd96bc8467425446988d501920ed486e89b114e20954120909d04660bdc17c805d00f25b0401683f107220e343d7825b0f624bd400785c307da0c642dd8455213e1b142bd81fb0afa16bc5a08b6f16c24c7c32a91fa8b8709542dd8b531e3e2dbc5758b4116c2416c55b4233a12a0904538825521ba26c446988d701920ed41ad83452452224c44a85c305fa08ccb6083f107225a243d7825b040a1d5400785bb08a2433427745c3876a0a2497a81d524860e443788a03001a056c01683f107ea1ef401e8520848342541da824105f2225482b4241a1ba26c440287ef076a193453882550f7e425446988d701925b041c896110482003498b81cb0366224c60385c3183e2e0c5b08b1b17222e2c56888a9198a29cca5095e2a0af03241da864d003a43744d887ef14e2095484a88d311aa0be48b483451126072c397800f0b76115478f8d7d09f64882538d0dd136242541da8a7118f6200c03b8d0122d222547a9c72f0bc529c687690dd1362425446983b5229e456c8b18f5314e200c4405807704b6473a538d0950192152c2a385b320ae0074538889309fd3d4e84a89b111a623548c485b10b66415c78f85b514e2224c7a99220a3132ee43fa807725a5458e1da82ad03663abc8e780771771456e84a88d311ae26dc06483b5112a224430b82f71a02007c0d892f50fea097c156823ca29f425486e89b111a6235c46a83b524860e440ad914f05f216cc8fe514f8722056c1a292291126225437883f5293600f4b6d85b50b6216cc3aa924f23fa479c2f150eda1ba26c4015827f0b66280a86ed09501920ed4460914f23a2437472f827b0bae0bf286ed393036209ec00790ed026e437417c889308a21cc2876c07900620be48e7854911261cc284ac3b5119a43b484a914f8d060952876c3b5119623342a6904b001243747c18031215e014c9d950dd805604dc8e75095876a232c466854d2096474413f8e5f00624e4c09b81b1239d03261da835d21b20bdc17c825500e201a4501827b00620324465854d119903261da835d05ee436412a82f900e201a450181b117520322501c3b52129032646a8b6f06ba0ed486c825516c22d044698b9116a6437446b8b1b11aa2dbc46983b506ba0be4034807121b2095417b80c915a22ee44d891d10d36152497a87310ebe280a86ec64d23c22dec59690d38b164fca84ec8d7163529c61da82f705f229c497a8077212b4f4c9215057876a0d6ca63959d05f2340403780770fea42bc088803902b6097c921504f9e3216aa825c3b51196233461b8c7b100a04b4aa481cb2c2140567a984550eb1404663d872b1fd13fd63e98e909f434c3c7d08f8a89cb05e4370422b8836183c34e930b013a08ac27285fe9fa3012c64b4fc7a16e172268ac013024129be4548a6e86d729ec5de81e306622a0c521874511020c3c18581490e221d2481f8cd9120a3454042808b219623c482b836a9f4731447d14dfd9bfa378a7cbc5a50f0213f25f6cc291a9612646f186b117d93e0616d87811ce93d863b491ca9c5738ac3a44f4d91f257fa631c77f18c527fe30b89fe9e1f01cc0c780dc9a5b167c6964f038ec21d5a768c02b04a64e5a765c8db1d952a865508e9986b617d2745d56d047d3a0630284b30bfd2fb60458bed0e921d1c40e8f809cff150c2a487009c8b1a2c7454e0d896611449974dff8b5615b427e4dd98f8e412a6e1c0630b9521562fa8855068a035a64dc4690b16326c9084da5a83a10c234ec35d1b863da40aa869c9b4712cc6da90110ada3c226cad3a31e2d35f67a88d29a7221d62692c01d09fd2e8e5d184b703f61d8c5f8949126ea003c73393731a4d34161df87f911b6232a5c4c54905fa55242f0869a95bb36cc9148f9695ab0ceca2b4a539bb2221a3f0c05d00ea58123cccc7318a222948b288b50b9209d408f853711fa00a449a89d114a61e640328003008e4434237479998a2172429b88a5138a11a43f08065008e01144e3879928112b4e4528003008a502431b855d8aba142a4cccb891dc90e4e163858b002605e43708a29145625d44f08a651b3213443a0915a815302a45b788af0bea0d6c1a280a90726406c550482f95d62c141718d04872722bc2fa835b068a0e4c8138aa0872717d41ae8ab70eca30c458d85f5068a21541c945f590aa02a402c87651862413c4cc8add15a617d45b7882f1e3e2e5c20d860b003e2c6c55b8b0502f2)) (q (ReplayFast.packedGroup 6 0xf261e480510f620d4c3df83bd21be18b42e096af243d18b63b68c6b082650f41d4839506a6227c47185930c5a1794305801f1d2e06dc5bd8b2d1a2611a42e489fd17c23e7a316cf1f172e2cf45498a072b710f2602887b10f7e024c43590df00d20e541d483c90eda5c2c6888a8f1652204c3a9848f0c592ca69c38593166e2d4c5948b8f16562de45af90d316d92ca659e8a9313f62bda547c76d174d0f2603483a9072a1ec4049805110d6437c3df8a8f16520f2476f88b7152627ec64885cd110e4da2594c7bf151e01745948b9316562de44438a7d146a2e1a594c7bf151e3b7c45b8a93146e32444438b7716522e1e7cf81b72b612a3e59f8af1114e2a3a59eca81116d2a3e59e8b3f151e221a1d5d1610cbe35ea034c3531fce01a41d593e5001d0eae22a8fe700d201743d8809300a221ac86f83ab0ea61d6c3b681f5001e16fc5c383c997262cfc1e48ce687573f9c3d8805110d6437c3df881306a60eac17b4b8d83ea06d21d5c06900ba024c0db81c3001e16fc9c685bb226e2e346888f1f0b262cdc1d58d490b9544de0db876d171943b61f2838a971b2e1c5c98b2b16f22cfc4438bef1f3d2e1e5ca8b6111b32d04b2e919a90d700b401583bd00e2521c408405180a221ac46c87f50fee47a2435c3bf06a60b6c46d8cb318ca04cc43548d986a60efc17c835300a2024c46c83bf0f6201c463d82f7036e16f44438b8d16ee59645c350bdab4e328a116c22d0875427e3aa8bf11071014684f8051077e1ec41a98cbd285e0be284fc051077e0d4c68582f700d60a24018854d19793eee55b833315d516f6b2e95d680a301442de83bf06a6427a028cfbb286e50f49bc8051232d3eee46c88dd1f760efc1a982f70386487a84fc2f70386511a7f3c35305f13eee78f8b951ec32adc5758b530666021483a48d98eda39023d8c3530b6e1ec41df88d905ed390646b8c6a8f63114c2a585b71be20d4c3df8df3072a1ec40fa81c3036a3c5c40387af26ee16cc7204f178ed20b6c11b4e9786a61db4b6c8c6a9cf33ec4a1e4e41a70e58ac5ca4df386a601be17c82f700de23660e187b18b6a003a316cf1f17222cb45b78cfb1be62d4a2b3c95702fd114e1a98f11182233c216bc8b5172d089e0e186328443178c2d8862c80db2e54863806d16de089c11087bf0fd21fac75a8b9705ae2c1476f845305a229f46399293116a2c6cb6383531e21114e5758333065a2adc58d818d1822319216bc22100da2e5444388270fd22e5c3df8b6f14fa31cc7488b6105ae2e5c7488b61180a114c29dc5b32d8d114e5cb938d11690b5e3d8949e85a3222c5ca4221844e431c5758769104e2e54923887110e62c6c15c832d08a62e5c16b822105a10b5e58d8aeb160a54dc1718f171fce26ea168c8270ed2089c43982d70062431c5758b95248e2c6c19682d1057221c40368b6f0f6a159c7f0803f01fa2e6c54389090a760ecc1c6453b8796057c0aa840902f22adc1ac80711d2d114e4138769044e21cc16b88710f6e1ed429d803121021d4c7d9967d26f5089e03690c715d61da44138b9511b2236c3f48b1b0f6a0cb48408753184e07d42298f611c8200bc4378227175239e425d4e418ed223643f488270f6a42043a981f51ec2075c8638aeb172a236c58d832d00623b4458282e31c82268c89b4f61805a43b273ccb530fd21ed45ca80311dfe14f429d8f1f1eba13e246ccb9700da23ac46c87bf0ed22dbc5ca908103ea221c53e8c731d222fee90f8b6095ef5974a6548d98ed20b6c437806d218e2bac4138b9510ea1d4c24785690b4e024c7dd8ab716a60ccc042913a90df209c3f58875044314ec3da406d8ed2209c5ca806d044221bc3f585a310e921be5ca806d11b2431c57588e516360cb43b4908103ea21bc3df8b97243e4e343198b611682197c6e449b98336407c949486fa43e2fea110c8e511b221bc43382d105ae209c110803113723ac401f49b9904e1da43aa82d7104e088401890c715d62c6c196876903ea089c3da853d0a2e1d4c01d8ba9091e2d4c25d84ff0c3e42f489d46e5a2c22d02110d0c715d62c6c1968b970ed2209c01682210f6e1ed412d8af6844b197c5a0422185722c6c8638aeb160a26e40eb909e80db431c5758769104e2e5403682b905b60b5c1688b1b065a444c0188e79007e0fd42ce88710f7e1fa45cb8d95160a44f437287010aea3d841128221246d1b960c786e4a27b2e5c649913c9cf3209c3b48e790ea944f63299563270e22d2889c7eb0b4621c273cd0c700da0b6c16b8769104e07d411282211cf21fa472e87b70f6a21c44688fb30a762f4273ccb9505722bac58d832d03ae2e5c4dc8b051cf21fac75a8869030a0eccb318eb70e0139e641387b510e214ec57b49b99e2e26e40cd406d8ed2209c5ca89b300da427c0fa88270f7a2bde8768f7e80db1da441388790b3a21cc3df8eb50b4a1f9c5bd87e9222600fc59687ed1366431c57587b1229e1d540c28b9703ae07d47d9913d001e03f458d8b9b065a29f453d8a3518e62ef457b8d4f16824e3c036957b02764e1c73c514f904e1da44398eb510f216743df85a50fce2dec3f48b97222600fc0c28b2d0fda26cc8638aeb001a44f412e8b1b01fa2e6c1968a7d14f628d46398bbd229e075c57b8d4f0c662d0257bc87d110222dc185839515ed453e22a8f60a27b) (ReplayFast.packedGroup 6 0x22b45ac488390aa220caec8b04910738d4a86888313463f9a60fc35b05f1107e46988c911964324469889b005e586c2a2841f1c7e5c3a501c7f90ee2234c60f4053876a45a41c880530252280a9d9c19311ca10ea643c7732df1109e18f8c8702a6344216fc875084e21c213cc43105be09e41c542df85be0a941c553a985a651ea9d1c1930c3e1c129cbc713138e06a43a353918d1a55da8fac3cf07a20e5ca194b898fde3fac8fa8b889a5334a43a94907920e1392875c6db21d61b629bbc3bf11ba2342989c813179d2d5e4668b571195434e1e390d28787235c1df83c326263e0a2ebd2150bae486cb3050fdabf6007c31388e306b60744b05823f050a43f29b9c89f1136181c4765369a6862ea29a3c60f06ba1de43af809d2616415c811923f0366569c9228ca2a1fb074487e504fa09e16ac2ff803b275136d630587771b6a12cc7f8856d0b554d0e00696d49fd30744b058c7b11863fa299ecdff156d488678f9220a6771de46c44c4986ae4fc2431c3bf1966218c9f782f8986f01c41a182f897132e244674139a0961fbc90a8c37183204e4624533580d6003a998c8052c2934ce699970ea6531354a51531f86ba188497b4e9391ae3a4a98dcb5d05ed4c5621a843b05520b7a989c137090d115e006845727154c363bb80948d331a642a785ad007a15b48eb87b8882f1d7c20b52e5abd2262a5e1c1fb0ed22f0a96dc1fb0ed24b4e1a08bc2a59f07143195039a0722e5a95dcb9716de2d8467d8e911b8e4452952c8df11c62e4466b8b1a90b335a458d4857913e22743be88ec80cf02f405f804300cd055e42c88570e0a055c37d5137801a0024ad6874d0e6540960eb81e315d60d4404e832099b72dbc2e2810d16c219541a88b8316a63c7c66d8b7b1b3e2cb431191e11a36227a66dc65506a20c0405694cf0932469466d8a05140e28a488a8b910ee2226c4698799172d346e5b78b41021a2d8432a8b05170632ec5a98f1f1a3646946cf8a0716f628a43b891151721346e5b78b41021a2d8432a835106022b440568b1b165a533c3be902516f62e4468d87e11bde29b265dc3511ed24c2c65d822a9a37314451389fd17c227dc4d78cd916de2d8432a8f2d17062d4c78f96d1131e4b549a389871e5e127c2c482eb226e1f5c8dc4c6b91aa3d12206c40d13d62dba206c3bf1a362d8435286cf0bca171446b8c37171631ac5968e9315a210345c1870f234a1264504922114863f2c6b38aea881b1d7c2068c3898d7235c3bb8c6aa40b00246bf92050aee20e2948c8d511914a3e0aa8153064941b683688b4a5131dbc1a7889b113e497e30e88eca4ab206cb2a8846a4931c1c38681eca18b20fc2108ad10ab23882119c03b04653c7617190c51e3949163db85730f753b364188ecc95af2b5c01e825907160adc90bc5bb0b721edc3de85410a412b5e56b921705ed2b5e922834515ae44f2922cedb07520d5c90bd2f505f20e442d896c0994f322465390faa04b1ddc3b5902516f545561f59154a41b186c1ae807501c1482630d8363113d481e1b18c56a3fb457458d51fb8caa2d842e285b905c329e417051cf8dee189a8e4cad101922c1455b85c5051a0b841a28e9b1bfd3ab601d803d07e537fe58d82c702f21b3c5b08f1f1e5a1b6c5138a31138a242431b8a1106de4f9a170cb5301921b3c8e4428d907e1b3c1468b2d0dee1dac3fe860b096600746ff8752851b171441f8b1b0986162c146841b0eda1d7c5688b7b2cba59945f08a65242238845c587bf0fae1f54756428d8b16130c2e28b1b003e2adc2728a29144e28ac4ba89e114ca0a34b2e92e8851b2c6c41f875f1f422b44b05835b03a2201411f828d05c13e861638e210f7e3e828e4c20312823c7a8cbc10d140328048e446f78f060d6c44d86f71a9a2d0237bc8d516de235c1ad90e916a603242e291971e3e0a4c52c86f71281465e1ad90e911aa2dbc2e288d7163603243c191cf021a2e0c5b0865523c22adc101817929ee1b6c5bd8a2913f6465c2e451d191aa46ca8e7ca5921d2032410186f78bea1ff43c19437287a07ec93f815f039a0fcc8c082b70dee1d5a8cbc46911a62e443838b2d06b627ec2e584630c5e465c8e78f2d2395473e4c4804711f20ba48e5c0c91609465e4fd85cb00ba11ac22c8a07146e43a45a985e9091e465c3118ab705f6018c0db8e27122d465e3c1970509f6006cadb518983521c1c32e8661109a439ca1f8724909b1f5c4264a3997222dec5c587c1147145b60eb807b1845458e5148a2713f631cc3a8915ba63645928a9d0e9003d453e3ea9152a27b0e441c5815b07e944de48a96e51276291404789932315434e1f888caa1332dbc58d8b9109cb162c2724fe797062c6c5758ad11bf22c1274bc345246607446bd923f198217dc0534d7b868a48fc01c815f040e424a44bc60f112e180c98b875f0bee48fa688c1a3032d31fe8b085c9255e018c02f916c9727096c1c84b8f8cb241b4748478591ca1e1223ac4ad08ea13d25c3c1ff1e0a1d525bbc1530df92cde399873103a631fa595d4450f6a443c289803e951f1d845474b2985120752547c2cd196921ae3b193ae8c5b00f4418928887930f24a63921f0eda31ac47180510f6221ac3f8802f298e1efc8e7805d16824e1c2c9862d0b9521ae1e4805106a60bdc84c8289102118b64fd8a9305ad))) (q (q (ReplayFast.packedGroup 6 0x3b8c47645a999a23e6a1c1c5b307062e542d4838309aa00043f7962d0fe61fc43df8327160a2e5c4438a7d18e64a4c58d8ad5267116a62dc8b4116a61efc3f387ef21be044cb16838309aa16a45c886cf0c5e2e54a7a888b14fa2a0c53d8c7314ca33645828b9717063794800957d122a28744f98c4d25161acc0a585ef1bc62fc2626c5e91a9612845f8c741266d16a63f38b910b5213545c145a9968258b458287bf0fde58b41c185a90fe61fc45cb8b95111229f4639929316360cfc8f48e9a90f748cc99a82f88b532c145cb8b9515d622241718a7d150616a46398a4307b20f5cabe891f103642cc2aa87488b530c2c4d18a8705a1135690f887b0a3a1eb426a85b9007e07fc62644d590f61eb428e85b3243e00341c187f32ac6437c3f887ef0fce061435d85b927ae06bc2d48c070e6a1d4c26a84d70df916a63b085a90e021bf447491e90c5521ee90f80090fe6558cb1685b910f62fc43de91d71f66313401d86b923ba1942626c00d27ad2fc641895bb007d21ee12b887a8b833d7c44543838b8248741c1962d21be03fc2d9810d0ebe193c9068831280e2fc21c1c7f32ac6437c2d985b9021a1d7c94886510a3a1eb462e8e011ea2313430e81af007e1cd40c28382a5231aec35c8649241b00fc9ee887a989b00340ff8c4ca40b487c1c493651809474e3f78b96a35b0d54b484ec988ee3b227e7c1930c3e1bf27cdc03f10623422679c60519e53d961f083af2642232c2a68435086604cc142803085530aa4a0e4f4f86622a0c53d836b14862ef466c93ad1ace023444085f11f823bde75589229d2b046c09186da9c971ec4b054307910212645028a3f1a9630a42f78ccd0e8e1ac40258307053e38c234ec0210d39392601085b7a41a0d7430d8dcb02a616dc2d880aa9b9b01d4aa94d578c6e18d408a844117892f4e6ab81b4876f363c1db8bd31ec9363e46686971f0533863af8ce099d70d4404e8ceb175134fe1de84308d43058c3504d178caa34fa606c9cd13a225f448f8029181a1aa47974cbd80ea43ca64dc61710ad2ebe3bf8361235a238416d86171d1600f47244ba1971637345c84b8786c223b241cc125172d17e67e787268b5b2e2c5bd8b97175e359228acbff0ead01e62d9807889c7186caf5407980f2138c31195b489c7043474c807909c61884ada44e3824a4b7203cc10d0eda3a64916835b0b822e1c03c82cd0bf23c2431384e3095a272400740798b8201e464d8651285e16b203cc10d1d321db441c8515005a01e45d04c9b8b825b042d64ba194f2003a5c3c10d245a1db430e8607174d145628a883890c347245b746c7887610cc0aa91d2824b04945ea83c50b6616fc2e0954b272507f63108ce2824b16cc09286c710c216e41a880a1021a09542df85c1001e0804190831d01322e1c7278ead1d1e235c7cd81fc970f12ec37495be941f2c6c5b78f4f15a1270e5c58b0515d60b8c4e18b9090c3049436385b304aa028495c8b8b17222c1457582e310c2270e5bd965d292d2186086875f2686487a363c5b30ffa0432170cb6f23f60a32101c34f229904ae5c88b4117162dbc55b8b2d16f6326c56841258b82049446b8cbc824b16cc08681250ebe04ac63d96a6825716cc08681250ebe0b8490f800d04060b345f886512b5a04a409582fc840716e42d98125021a487c3af820310c203fc01f81cb170d080e05085b3021a049490f800d13861d7c50782550d461b1c9028202938704343af85b911aa46c450745ad94f24872092c5b305c209542dc95cb024a392c35186b90d765c1c10141258b66095409244178b5a3bdc01d8d8e85c302842d9810d05c220e4016853d082e270a53cc35b1741270e2d989c32522095468b81258b7229e409242e19386232444985b3021a1d7c9488d1704aa16e474d812585c204924e1c0a10b6604342a088390ebe202c14588cd11265ac241cc8391d2a034241cc573107259ac01c89c29b9b2cb46e68b82a5734ae47d5950ca70b0d9421153758dbe28946c952b9971622a45b0521791aa11ca8a9c2b30415426e5c893a5172d3fde04d86bf0bfd3c763af8b829d6f08cc90b4ddd857a4e147c54bd99f7e19845ec89429b431c1c84d4d9f97524f7490b4cdb8b62300409c8893185f4c5c5d44c018b622d660648260918f16ec4638b59180207cc5d44c01918e3a4c3bc8b592e1602841a790e9003e08f4a1482a91fee4dd40074b598ef25c2cb84835b22a5280e07e8eb7071a057c2ff48d383ea30ba463c8c718022ea2463c4b30b6251bc5d448638a0a4f2220fc0a10c26419c44e40a191a64fdc5a0841f0142234c1ab83bf10c6232a1e6c3cd1e39028620f877d165a171420f87650efe280c4698b5919b6367c1a28c9f2612028446381af0bee308a6cfc0c92a6e2d646cf8469083e1d943bf88d316362b445c18b05156e2bac5488ddc99b72d646cf841f0efa1d943bf85c516a62b445c18ab709de467c383834513be4c2451a96c296b3367c06496b3083e1d944698dbd19b6567c78f8b5315d62e0c58282e316b1336e20f876511a636f40648f4519b5367e5018b7a96b31c1c24c8d9f1b42194c95c8b589c7f16cc0864b55960a2adc5aa8b1a9bbb004c6ee48838e122e2a20fc8d3083e4f8a04fc09f001d107e469889b083e200472f8a030fd230c41a280c91c7e220a5acd3fb15fa) (ReplayFast.packedGroup 6 0x27463e83ed26164d1c91f800903660e441ca8b9716362b449888b828e975b34109cba90396096c1098f051da620ea02dc60719c62354a348da104aa51e43a58b971682597402d8b608e9733ac20d86071d6e20cc418874b1fee00fa75bcba904b63adc78a54799b4209543038ce311aa2e445a08e95a70e2e5c5bd8b832cba2d84383865f1a81368620d860719c623541ae8b91160a53d4a3c878916823a5457582e3172e2dec5968b830fa63682a3ccb050c0e338c46a841b28d22e443b68ceb22f72e5c58d8b7b15d62b44a2b917b260951b62dc9386a8d3238c7be508fa11e3b72794c81d1e51518615b956e9cfb262482e8a6308b239f442554578fa64a4aa11c3271139015653691ef00aa508c91d4b1d963a2ce263fc65f18fd5136afd93431a514fc6303906ea0671db465447658cb22e3c3ce934489172dec5c58aeb09161d9481989ff18ee0d2ca90860317062cb45a984991c6a43cc1f4907f27e20beca2681d718464e94053951ea89b1264a588caca1e72d4c5c1909318fa075c03d90d4a0672bac30d83512a42227c819877f004243caa23c65f0f31510e3378d529d8b006ca4585a50c3e3b1427f844d288340dc84b80e0907b15dc41e54338e8e0a7c3a1542f868643628c6d06b0b920b9417389fd11e2278c8c6542d866602fa74accf717510dce352865914fa29ec5428c7319b228b445c8275138a17b474a86db138e18dc09f804b12260dcca30535991ca0b6c2d293589fb302147ec42a787da0a9a9fdc3450be946464728bff23222ffc01f82d310e510be172842e9e2f070c78b4ba5974a2ea2207cc11081e589a9fbc61f24154fd66288306a1e701d430d8f47276a237c87953f183aa4afc61185f7014d41fe47085f5005e0eec16c94e71ada071c688923f20fe2bca9f7c8e5182210d4219819105b200c29f4c2e306624d5a9e9c7670b3621c294bc6d90db614cc6ae41179036210494b8116a6574cac18e53c98ec600029e0c76905b6491c43a88e51fc10d7e0c988e506bd3ce646a91b094b30d4452c4dc58ed6371479c53b99d564b5a9dbc62113f14eb6309915e89cb13947eece1f1455372e0db8fdc8e5f184c17981d30e5e4e3c2f1442987aa05b42044199868a299c271861b1e8e01d46e690db0042038414393b51b960264018842903322354a8153a5868a0c74611815f26e14d961a2820126c94e4e1a285b10c663d7c9b2c31d18464ce60af80a6a66f1d7c1304f5b8e1232e270fc3350026241470f8f5b19ad4c9610e84cf03ae123c3ad52cd80fe017c2e6932501754a960db8cd6a523172c02e835d282643cc09896bca4ab1ddc65b4c218ee230826e9d6db196d363e32c86a51ba64692212cd8f084a4852076c0ed11fd3d2e352865f1e963fd2903c623240d142619a89fb12ea142479285cb2342018c48b52318c36227a39fc8810e7e0c3a90eca651486213c2628dc0a3bb21f48a4d629259944be2c58d7310a24a2c14b891ea22311a43eb82c525d229846b84417ac9e5ad40168519082d43ee3eb81bd1f3d38363058c8d003a1dac25984fb0b62383207bc8a50c6e18d456980f7006a142a5f7c88717de3b9a783c8bb1e0d419e35f809b1d0140d633992e0a047080404f40c78ec6031c94f479998a21e648b0501f80f6462a6acc7d70faa210c6ac912512411e9686f8b3689cf1e943d48819102e139a7cdc7b121593e660e9847f23d13d7e10086328f370ca43cd484d804e21325ecc06317b125ae457896a8be322042f84e9b8e0e495274cc7072de5294e3348a5283370c040cd40d79d32035a658c00d28d90f2674c83c8974f16e46584b238b722e9a588c2ab22910a9e08382a6958f028483348559d322152088c5b31d350406ac8921e801f040400740fb81f6003a02ac055001d0106020800e8017002c088400980120442052c0090149029e00480a6815700240554aad958e2ab45918b7f19ae2c427a9c33521f50e4e19a83929dc712bc30685fe9da7437c9224d9f9d5a0fcc15b8d9e9d2f1954888465d8cba11946fa4d3f86a634fa347c0730d1e12042f14a918d6244ba395c131024e2e4a29dc5c51722184c95d8d128427072cb118f1529de082a0d1c1cb036901ae86f87f10a7648d4b4b81a3068a35d481182f900d63a5a0d1c1a30a7640d43f89697003a48d41c187f321be1fbc3df8b3d17523b4c7718a910796084c1c68259106a03f401f95390e5e1cac277861d0b3213fa548d387172e2e0c5758b4116362d845688ab716a602140f18a910cbe0c4480f88b49dc701dc34786131ea654e2769c53b0fe248d40d18b3d17525a5c1c187ef1da52cf612d81cb1d0e53bc89e41a38a7640d43f89697246a1fbc1c190df0fce1efcb5c83571db659040d182a911c6164c98b938717523c7c57582d7156e35445a9453ba1be0dec3f78383270e437c3f887e70f7e40d429d90232462226c59e8c1111c60be42c9805d172e22d454989fb2c092cf65cb90350a76226c47690bf113e18840db956b1d2e01ac17c8395167a2a4c4ba8ad1156e4a945964e01a54a2ada29dc357068a55aa154c43b055210d21c1c3830a765a5429d875f2d9258b429d875f0b721fbc3f3838311da4cec6708abb105d31768f4956a8a77474c5ca87ef2c5a53d43df8d4307062dbc3f7853a989b075c3ad4b87a29a2e1c61c4bf19f32)) (q (ReplayFast.packedGroup 6 0x52c44098b41170e04945b08f1f15da44549f98a2916f6281c6fd8f50970f3294615812b29624b745c388ed19c2189a652cb6f165a30ac5c5812b29622e4403392b915a2371c0928ca525b9371e5968b5316c23c7c5769115144e28ac4e28a650c6a1e545074ca596365b1c47684e519c22ada615c12b29622e44033881325720fe46158ca517162dbc5a08ad116a6206440b8dc7165a162c2068f512d8e2e5c7d7848f1bb6277c5138a9309a236b437089fb00261ab488e8ffc9b8f019c61592dd187a2052652d4b100ce0d848c38c2b17222e2c96e96fd168253e45cb4c2b80ce30ac1b08b2d230e31be5cb9529172204ac5a98c6d8b664aea615c35700ce52c4409920918563d442478b91230e2e5c5c58b2d16de2adc5688819102e162c00984d113c627845158a631bb2406c8074c2b956e2cb456894b11722019c409801316f62e2c5b7858b1c820d5c5cb8753091e134496189de85c32d4cb388aea825704ac1ab812b2962019c4098ca505c2238c30388a085c3019c636812b230e4b74095806705c20d8ca4942e180ce04ac170835718d90b864098067296204ac7208c6f1fe21c6439d8b9117162cb45b78b972dfa2adc5a08819102e162c6ed8a93152a2a5c4fd8a65145a36b4370814302ea247c70d92af08b2244c18d9416825752c45c88067102604ac63682e11fe24bdca498607185604944638b6116362d045968b6f156e2b4432a84e4985752c409582e125ee181c47692a685c304ac033889f0c16183c3038067296204ac6368b9116820b8496e412b8b62019ca588813194a019ca58881302563bac3aa8979835e2ea2095cb9100ce52c45c5812b06ba2adc4bc835b15a22cb495c8b41172e2c6c40b881916f64ed432f94a3292e2d824bccb9711da3e747ba96fd1bb6371ca3d412b86ba0c9ca588b9100ce204c3628ca506b62c6c55b8b6f12f216c40954979918e3fc47a88ad10eaa2cb424781d70026162c26889791b312b1e5d487530eaa12e461545ad9956469ca2a431b85861f6c6b8420d946a3144106872481e7020c079406780ce2e445c5949f0eda1d7c3b58b7b0f821c242d68ac711aa31ac70b8b412cba0d1464f88f30c0e0c6a70bcc6b185b235420f4ac78b5a2e2c5c8949f0ebe2dec38487c10ed62cb43b6802100ce04945b08b6f1a2e2d045638ab7204e195e3528656958f186caa38cbc8caf2e4456880ad25a22c6c46b834b084f109c7fb83e91a2116b65c8949f0ebe1dac03385ad0cae205695c80c91385195e03388d51722527c3b5876d0c2622747248ac68b5b2e2c5c8949f0ebe2dec38487c10ed62cb43b68ad11032205c033812516c22dbc2c58d17168216c478f8b531c922adcadb8a09140e29945148dd9094d019ea58875f00ce16b4a4d45b7836e3b6a033cb8b00ce2e5a253c6a5200a195a033d4b10ebe2dec38480670e9e20543b680210e764ae45c885ad15a22cb440b881921b63c2c96e8b6f2576388c70b858b15262a5454b894513c229945168d710b6e085c10a8ab7094e521461650db96c22cb45bd90db147631644e094b39682597432f85c8a1b72e449088b411383184c8804067972e2c6c5c894b10ebe2dec40a876d17161d3c0108817103216b45688b6115d60b1c4e08e231aca198c1d0806693832bac5968a93152a28dc5038a6524223b9c7108b41098a16c42db8b53126b356c55b406786522cb47118d650cca197c1ca88fd122a2d0486d893517662adc0b680130852270403353b580260cd416387091a82388c233846915262a6451b8945121249b485381bd11fa245449a8bb302da019a65ec35d0c364ed465e54b19722527e6628b82902b2e445c5876b102a2e0a2d6c5ad17162e446628b830ebe1dac5968b970f864b742d992bb204d16b65c88cc517061d7c5bd876b0eda2e5c95c949f294652841a894ad285e37341ca81b70b5952b65c58709165a2e445a0921119722f841ca8a951515528e5968b9717162e449f885b11682484432f8be116c22a5412a89aca9432e2c5bd8709172233145c194a114720d1418dd365063552865c88cc527262e0aa4fcb8b172233145c1875f16f61c243b58b970f86388cac18a932cba28dc2d88723036e37349b28632a9372e446628b830ed616cca4bd2b904aa270a9b3cb97111229f46398a35160a53d4a2b87d326ce22dc57583951706322458d944b836e53829b3c88914f62ef453e8c73146a374480087d3116e0e7c5c182e31912206c3839629122a245ca44896526cd4e665828aeb29ea2dec5c88889150629945218a7d18e628d45cb8b832732374480087d30e0e529cb148849116e36bca2554958ebe1cc2a45c05d28d9402e5a085c913fa278c55b8ad120162e42a3dd099165951e67d895af007d51b61ca8318a8d3209c3db5311915e11ac4438a7d25023144138911b074d433e3b78d34a17b29bc62f4ff7877e0aa417b4a7586aa29d247bc84710a209ac14b88f69ba71abc35889228ad312043bb861709fe13ec2b48dd299531dbc6544f05836e3f5266ec283269e21d22f0ce5f078a178234bcc9719ba50822f0ce5f03a60bf472f81d30d2e31ec2f087369b43073c11c474ba2f62e4202dc5b10c0e338c46a946900b65c8c98f90cf004251b43a5956b06ba027463e930b1d5a42f23a5d31f021a181cb91841b19c623541ae8b910e96) (ReplayFast.packedGroup 6 0x4ae48fe8a6114d2292451680c9197a300c83e8b05156e090c12285050b62129c5a942ab824a390458d8b6f1722195c37b85b109c62cb400f8b531e3e2adc2c5817926ea2bac1a790331a6a0aac71b46578cae371c9c946578b622d4c78f80c916aa1ff4724412b971604ac32b86c509da1e722f9caeb17162e4495c876515a113b62e284ed0be61bdc4308b7b1c822e2c0338815019208ac58248618be61bdc56884ed0b8a2dbc5768b9110c22d4c206881526462adc6ff91ca90c31bdc3058e411982205606495f28be72e2c2768b830e1e17145b78b9100ce2cb4a548a01118e2b447208b1b0be628f457544ed8b8a2dbc5768b8b1722019c2768b7b102a2cb443088c708362b4455b84e51c822c6a430cb6f0b8a2bb45b08b53222a28a451589fb14ca172422c94950f7e35ca40acb910b8a2dbc576881489db2dbc2768b2d102b1bdc72087fd10c11e765b78b9124ca2e5a362c12b16de2e2c5c892651071195e09585c50a56195c0928ea90219195e5c5812b0a562dec3848b910f822dbc2e2806725722d849208b970d8a2b4432b8d1715d62cb43b58b830ecb31a48e546c58b8a14ac3b697008caf17145b78b6116f61c245c887c11a2e2cb43b580c9068a2c1411588d7240e109a115c34515a22dbc5768b610e122e443e08b1b1b22298c52f8a371e621c8c3518f1f036e08ac984452b8b8a14aa2f9cb6f15da2cb45688b9116361a742f9452b8ebe1ddc086922116de2bb4596877915a254c45c18b8b17224ae40648b0518d22bac2958b1b1a3617ce1c98ab68a571de444b85ae825717145c58b9100ce04ac41c8b9716c2235426c8b1b09ba14ac90b875f0ef21ddc5c18ad12be62cb41638c6b0be62ada295c4d91722019c5bd8b8b257203242958b2d0ed61e0ca8895f08a5703245828709242211a45198a3b148e3164601907d0b92090c123852b0a0e1984a7445f3868a327c9848607036e2d4c9878bf3199d13768e886c509ba485c58285c509b247443628b53163623545c592b911364edc1938ab704822aec57595371ad2021492b89a10e1e264c5c184e78bde123ca264241960a0b8c12044dd96a62e2c5bd8b9111aa17145b0806725722cb4b2e9211146628ec5238cd918b241f42e493b70c622aecadb44d98b8a136426e8dd7102913765c58b7b0e1241bc30e8a3900ba4de226cc40d22062d4a214c70f199e36bc5a993f115d504ae5c58b910f8622bc2e292b9116a197c5b0810d04aa26b447196cb06ae46c43af94ad16f5019e95c8b911716137445787c30eca10a45a0806709ce0b5a033c4d908522d040338b91296204ac5c58a93146e17cc568922d0c42187459690fd24222dea2f9ca9912122a4c50384d908522d0409592b91026019c5c894b11716137432b876516362d4c1949305160a09545b0865f0ea61d5424781d70be62dec98f89348be70b1c54a8a65152625d43e18e1d0e12350459688511b32116430e857d002213fa214d4b109b24ae44098067172204ac5c58819102e137432b876516363fec5a98613113e0d7455b8c4f15a20b1c1938753091e10a45498a071ab510a604287c31bb622dc3328663074210a448a8a0717661ac42f9476589b2019cb65465789b2019c57586570696238c44d465789b22bac26e88af171604aca588b9100ce204c58d92ad19822adc309861d16822cb48198ad12942387c54a8ddb09cf26b432f8d1e89bb13640338b9711aa390426e8abb15d5137618084d9172e52c479c8b2d00ce235444d93b7156e2da40958b5317224ae458d80c906b62c144e18ad11ad2387c4cf44d982562d4c0338947115e137426c88ed1b11136640980672962195c4a388af09ba139c575952917162dbc261873b25720d8453396fd05ae2d04549876513f62d842e5807900ba1362273d28903f64a7c3ab84b11f6113764a3952916de019c5c894b10256195c4a38a592572139c5c588af1026206440b879d16365bf416b8b4115262a5c70d89fb140e28b422c85cb00ba17ac356891912ba1e7c2be86e1023205ec05693651982580c26e8f508f3f0d2c9cd8a17095a3ec4ad7831d063e408c01f45eb86961b642be939b142e123c7d88f430bd51e7645786171b89139e5c88947115e195c09594b125722e1c5c58aeb0b665bf412a82d716822c145498a9505c61ff44fd8a07149a262455b85cb1ef21c5c3ce879f00be139a5c3c9470cae52c495c8b6115d62e2c261873b0ec9296652c8b86885326f45498429233a22da5c3c94707f222bc32b84c3025652c439d806725722e2c5b78aeb2a5223b479d88990c461d9468f882e94b3251c1fc88af00ce23b455d49479072251c32b94b11722019c5b78b970dee30f452c8b8716822bb48e44b87a962195c1a28a66928f2e5c32b812b2962019c78f8e410ffa03245aa47658d4a3a443b28b8f15260b9c1728a071e4e17a232bcc2b025652c45c8806716362cb45b78b530b162e1c6378ad1128e371c55b8179157623b40928b611e3e195c36f8fdd16f5371e1a89230928f2cb46378ad100422e1c6158b1b15d6251c65e8ab6928f0ca45c882c716de04ac5a9858b02f2004c0428ca5017a04944a38b9714ca54a46b84c6f970e2cb45b7812b1722162c6158b1b2962204c2718ab702f240cc5758ca5024a31ba652cb531e3e4dd25c3cb2d16de04ac5a98b910b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39da1a7cb61270e2bac5a98085172e2d046f7865f1a520b5c24790731525091e56882411722238c58d82c700ce18743b589f9172e4bdc1938cc10de62bac12387bf0fe236545829235167a065c3d782832285091e5a08aeb21ea2adc3b591830e6611640e58d7d091e12cc5a980850bde28145068c51134617246b4865f1a41090630e915e84571edc3dd85730a41085e7969387160a23541db41fd8eb206cc694419787161bc489e82b30ea904aea2e838a824b09549c34079986a0d3c5f588ec80cf04ac54b8a2d151a26bc54a8a4d14ca2a4c4a28a3717162e4403392b900f22b441208b7b0f82300c83e8125172e108c9368eed06ae06dc0dc81bd0a523b6c5828245032e2dbc213952d108e2cb410b82150b0607f42e28c0b181a09a20fecb6f172e1c243e08b412dfa1b540fe889f0ed604345b086a91e6107f63119485156d065e4e091010c3a5972092cb8b04822dec5c8812b1526267451b80c9160a049446a81fd156e065c5969211168216c470b89c116a621645754197824a032403c95110c3a3ce420f412581922c1495c8067171604ac54a8a4d172209045bd8c03048604945b0907d0a0e140c1238f4100f21c243e08a8d135e2dbc0cb8d170caa171459686371e3e182c2d7828d04562052120c07915a204ac54a8a65152629045c58b9100ce090459684a7085213645b7852b1c8247f226cc4a70b8a019c5c5812b1526290454a8a6500f22b441208b2d085204944ba8b9111aa137426c81fd0ebe2c6c40a8ab7068a4a94984442997222e5c3e18423084e5b2c2148f1c884f109c5c844a7972201e45688241165a04ac54a8a651716019c5a082ab172e1f0c21189c1084f35cc5b744239722364458d42ab9e0e2d02120d0f50482171430b86f3032e0d3a120d0f5156e1ddc03c8ad102562a5c5168a9314822e2c5c88b4104822e0c086951315d63304305861d16a62dbc27696fd1e3e3892120cb4100f243d400e8ab70eee04ac54b8a2d1526281c4fd82411b462d4c1558c492d962e5c67d8b6f1e3e532cadb84590bd50aae0958a93140e2e2c1558cc11576187427688ec85572bac5b08b9116a6364c0428f1f0bde18744fc848f172e13ec32f95fc848343d455b812b1526267412a85b916a60aac1938357068a0904a9b8bdf15d50aae87a8ab70b722d4c41c812500f200743bb812b1526281c4fd90bf1136532c4768459292a32fc40685470f3e13e4575848f1ab501e603c940506b601e432b877924660aac0928b8b02562a4c520842317522d4c5c888390f862dbc4fd84a7174251aca6542ab971604ac5498a4100f2195c211877909da0aaa211c7791722184c30e86210c0e43f45968b531dba2e0a155cb9116c20d6c03c8779246604ac54b8a2d16de33ec5d48b53222a5014596407986b604ac5498a3717162e445bd807921d22cb4908909c80f301e45b092b900ce2e2c0958a95149a2e445bd8c0306b62a344d78a931482281c51b82ab0eda108c2138b9711aa13b62768196884f48b45c887c1115e109c59692110a762d02213d22d06b6108c5a98b611a9a478430e96fd1e3e23b469e95b7236e2c12155cb5317063b745968c8d1a9a1bdc8f0861d16822e5c55b8f4b16dd04ae15585f3172e2e2c5bd870902562d04213861300ce44043628d4d06b648b459685b125862e0c5a98a3f19991b162f98b9716362e441558b8b1d4a0e8495c8b7b0f8222d40918709084e1b3c095806715a210845318a61146e2924961926d2c522ff41a281b9122619d42838aeb11e20b9c4c445f3884e23540958b410c26338c0958b41185a109a20fd1012be50aae0958b41084e17cc46a82ab18d6107a155c12b1682109c30985f311aa22643bc8ad1242e30e45c18c35165a2e2c5c88aeb2be6544c522907113262adc67282aa8be72e2c5c88b970f8604ac5a084270c26019c1bd86f3165a440458d865715a217cc6c8875f25ee4c7c5318a6b166e33041938ab712ea24243978aeb00264c1439a8d99160a11ec24181d7101a54e45b2951e8caf0d6c76c45f3884e04ac5a086130de62cb45c88b83172e440458d8b8b15a2423c813456991761cd2253cb8b17222e5c3e18b6f0ef216c41ad8b5311362e847cd88ec884f04ac5a0819717162e445cb87c3257240e445a434f986a28bc4768361003a15a20cbcb411716019c092819717061c3c213834f094e2b421a7cb8b17061c3c09280670b622d4c78f834f1c122cb21a7c20f0c362e2c033834f09862e443878b1b058e17cc5bd94cf1b962fd22f9c61b0f823a6457582d5193d109e5c5819717061c3c0928b4100ce129c5688427204e019c5c8812517161c3c55b84a7003a2b445b08b6f13321a945968617019216bc5828067156e2dbc5c88b8b0e1e381c24792b916362d5419a817919821ddc5bd87c1109226fc73e8a6106e24e7a253c6f70b622cb45a98f1f1c11109e55b8197170604945b08b6f16822e4410782c716360aac4cc8b2d0c2e0d3eaa385f28557409c5a04197824a2d845b78b4117162e4403382ab0eda1dac3af8b2d16f6162c3e0834f11ae3cf42138a6310960ae40cb441d810601fc5da419791ae0d5c1df84330876055420e8196884f2d0446b8f3d156e2dbc50383570b5e109c6898cc915d50d3e5b78b9105561dac596858b0ebe2dec3b6802115a204945b08b8b00ce) (q (ReplayFast.packedGroup 6 0x298c87d8fbf01d602fc0a28d9919ae4f9c8fe8043053a06e42b28fb487270b1c5b78b972dfa0e4c4838b830fa62dec3af84e481230cd40bc8013128625cc4dd89df144e3efc07580bf290a133c7c586db008602442b08585127624fc48a891923420a74946419981422e5c5a08c5118e625dc582825516c24594a45916082d32dbc6638b9081d705e419a80bc80b72b440758b2d00b62e4446f8169275a184c5c18c9f1c922adc2d882e082d3016c5c888df02d232845a0805b172202845cb810d16c2197c9c38b8302d2237c0758b2d15a2327c57581991b7a440c6109423156e2c6c5bd965d00261c1c7238bd906fb46343ee90128333016c5c888df02d2327c5a080a1172e04345b0865f01d62cb45688b8316a60b8424c8ab72a861dc4b2e8db71b9d05a65a0805b172202845cb88df01d62cb456886070c422adc0b48b83021a0b845b0865f15760d143b8930916f659740db87071c5d05a602d88551721016e0758b2d15a220fc033816916f606645cb841f11c62c6c02d86070c26188444a889116822adc1be8e1f13fa135498b873108b2172432f8bfa88532b0ca4a405b80b6107c471883f00ce05a45bd819901d613540e587330e6e224ca0c82f70bb21cdc006901d2a5e48e4a81405b8c66487c5b0883f00ce05a45bd8199270e107c4718b9701d62d0432f84290ebe224c02d8ba906fb2c6c25384ee80b72e0c20f88e3107e019c0b48b7b03322e5c0758b2d00b60df45a98499247e01ec2f78a0518a231cc3f0946d117110a65a084d5083e238c41f806702d22dec0cc80eb165a2b4466087310e6611640db842900b64c7c1be44298852380226ac41f11c62c6c41f806702d22dec0cc8b9701d62cb456887bf00d6437c26a875f263e0dec9c38b61156e2d0432f8e1f24b513668168b52883f107c3098c9f01d62cb40b48b7b083e184c61c8b8309b22b441708e49156d13764ad817c89b316c420fc41f0c0e327c0b48b7b083e181c41f80670332440c211cc39107e019cab58ba904260ecc59e441f81d62cb420f8ab702d22dec5688b5308462c6c26c8aeb09de02143af8e1f1412139a26cc4a70ebe2aea253cab715a22d4c5968b8309320d1498b9309247e06dc03d8cd712e217ba211cb5301d62cb45a0841f107e019c0b48b7b03322e5c2118c3b06961d7c5c1810d09324e1c5b0865f262e35ec91f937100f6548c2f7831918e22812211c0eb165a107c55b816916f62b441708b830ebe5b2a170cb5315d6021424c81e31ab64354506888113460b8220fc83f00ce05a45bd819901d6188402d8f4518723ccc1becb41172e04345b0865f270e2cb45a98b8309322bac5688b1b06ba0df420f899b18a231cc3f094391171107e440832903c617c45ed83d507a6248c6e9881b1c550df66b38d9b147d066646a813882d320fc0338169172e23542eb416981d62cb456887d302d21c641be8b0503322d04b2e841f16a63874339865f0ce22d840868423156e004c02a8aeb05c60cbc82e92cd0e161c3447891bb12260e742fc4055868a4d9402a4423907e1c6445780eb15a21f4c0b4837d0332019cb2e8b052b422c6c3a5839b1df217e440981b71aea591caa9441f907e03ac02d860701d6597458288af107e2cb45688ab70026440c58d874b058e4a4c77c833519822a4c409878912ea278499241998c260df458280eb107e22bc38c89c10e9633043c4819927250df6075883f165a05a4123837d00ce22bc38c85b3094e18cc2da802d0056096c408822a86fb03ac41f8b2d15a21f4c457871910260df45c1841f0b622d4cafc8a3f148228d45318c890b6e108a20fcb4104aa3a521bec0eb107e2cb40b480671062091c409883f00ce2b440b48613220218cc58d825b058e39dc1ca812b0de1091e5a0825516c2197c70e4241831643720b4c8af083d03ae12084d911aa03ac71f938681d7136446f8b91048e2dec46a8b970fa6238c58d8ad109861b3c0758be1146a2a5453090c5130103ae1208b83048e136446f88d511c62b4436784c316f62e5c58d8b9100ce1e4407587d30e0e18746448fe50e4206dc22c8169116e0e5417b889306ba48a456b90cc82d32b445c88b1b058e2e5c3e9806717062a5454c8a651212108c42890c510262074297858d13e227cc48f8915027a044c0b483a30816101c193833506520f2c17d8ab715d6424c78a8075206e081c086800b22a903ae16387d30e0e2c14a7a839b25263be4b368a93152a2a3440d8a3714ca269c6448fe50e4221440dc852f0b1a27c44f9897d123e245412583d101d60df226cc61d193a46cc3be824700ce175c120861d172e2b445c18c9f15d6078c5bd8b9116360ca465381b70fa63a64409956b00ce500c55b84d9021a2d0419482c7172e1f4c383938716c2197c16b8d41268a2a4c54c846b08c60b9c51b8909214e46e226cc63304b63c548a981b4894f18cc78a84a702b60022253c63304b62f3c5c942478eee46cc3bb82411706187456888d511c6237c5cb8b1b1722019c163806b0e6249543998459021a2d040db8b610cbe091c575832903c60864214d2e912e5091e3bb8cc08483187412082471871107e76f8fab270d0d3e8e2929a848309045c88ad116f618743b589f9172e1f4c03387fd2d9638346608ab7163645ec1638b051f564e1c1a7863304b6065c1ca83b32626) (ReplayFast.packedGroup 6 0x2e5c2d98b5316de2d8478f8d511fe902a65a9808516de0d5c5a0810d15da3c7ca3a8e3d18a25a64b5e83a91609029e5a9805b16de0d5c5bd8091014e424c63e807b1c7e2d848c58a0518e602a496f8af281532d845b7861713fe16bc5c88ff5172d029e1ab83e901524dc405340a986ae0c8491f92df035e185c6ba84131939024602d8ad1165a02440dd8ab701520d5c1be8b7b07262e0c38382e106c6277460d8d6f03ae308c84993a507d2029e053969e86c72b44596805b012206ec054837d156e0e4c5c182e116de0d5c20b96b906022dec3838b530932004c77284d1099e2e442be8459014223841b18b9721e6122c7d883e91d6a20a4207907f063200c42ee85130a9d105e5bd8b830e0e2cb45a98b412cba0d2c1068a0487270d5c2fa835106ae17d40338b2d17222dec5a98f3704262e5a1bec357156e2cb45b7839300b21d7c97b806706fa189a1c9cb5317060b847e58b911332106a054c1bb156e016c5b78b2d01222d4c5688b1b02f2105c5cb80a907262e0c6c7841b9c7e2d821c9c0590ebe2e44033839306fb0dec3d240a980b6105c5cb8b1b03762adc0488b2d16de2b445bd841b091202a41be8b908913016c048841708362e5c0dd8ab716362dbc0bc8b2d16a62e0c214cd8f1ff5107e5968b531706126460d8cd91ade45b42f7441b972e2d4c5968b6f16822bdcb7e812513ee426c66c88550695105e58d81bb156e016c5b78b2d01222d4c56880a11722105c5bd92d11e3e106c15780551281106e5968ad116de2e4458d837d16f5105e02d80c901222dbc78380a100ce2e445969337055d0df680d92d086c73854a9082e1170506ee0dd8e49168202440dd8aeb015a016c5b78b2d16a62b441b18b1b06520df45c880670b160abc206841b16f659749f98b6104aa2c14a9b84170ca6199c335841f146a314487d80cb122e24cc03280431aee267c4ce8a65137a283c93c915c883f2cb45688b1b06522dbc4cd89bb13be29840cd8df7141e45740ef84951ab1105e2e489f713fa31445de89e3144e35dc6fb85e71b5910365b78b2d17220abc5a08b972dfa23b40928ce121350df60488b2d00b62dbc18dc85506350d8e0568091165a016c5b7835111c22afc18d435196822d4c5968b6f1722019c2c5837d172e5bf4092909b055e1d7c7d78a271b5a3c7c12a838308510abe1a88b4083770244596805b16de06ec5a082af06c62e44206835086c723841b1440d96822d4c5968b6f1722162c1be8b972dfa049484d875f1f5e289c6d68ba71e3d04960928ede86fb1034b5b8b7b27e62d821b1cb53165a2dbc0508fcb172e2bdc4fb8cd9157e0d2e5c1810d178d0abe0dd8b41015a0244596805b16de0d2c5c882af06a3465c5c142af80b62dbc59680ad03762c6c1a58b910b16019c1a88ad106c62e5c20d837d0ca62bb412a82af0f7e16fc2448416855f2dec5a08e21055e298220dc75f16b10df605681bb16360d2c568805b16de2cb40488b5306a22e442c58b4116f659749f985c916c227f453289e322ba37dc409848f1b0229b42df903686c72dbc5968b910b162c6c5a088af0cd223b49538b7b2cba1f4c97486e686970244596805b16de4fec18dc0a1172e20fc5a08b53170604345b091a5288e28120ddc02100b632f47a38dc70c3602445a98b2d00b62384aa38b91172e06ec3af8b7b04271f4c63641bb9e8e23845c8861b2a8e016c5b78b2d01222d4c5c185b3203633ec8784091a13a024402d834b06fa06ec6de841b0ee223b20ddc05b01220d2c1be8b970b8a183c596802116de2b441b18f7d29264bdc4708b83021a2e440338b61270e01ac9a38aeb04262c140dd82e313ee0c6c4c341bb8b8a2e5cb7e83630c1e4bdc086841f1efa238403385c90fc21164a0980e11fda1cdc0c681bb0062145c34c431b8e261c4472989f713fa27ec60d89af14ca2a4c24b831b2afa37947a089e90a16502220fc1cb28320bdc3f0839513f62a4c2ed42139efa2384307836325ee46b4016821286fb2dec2e2805b06965bf45cb8b2d01220df45c1810d0e0e4e1c5ee89fb06ba2a4c45c839519710df62e2805b06965bf40488ceb0b724e1c550909a8697171402d8b6f069616e4576434b8122551402d869d0142019c3078021069630043af80c9252237b47f3434b8b8a59742e480a11722016c5b780912a8a2c6c5968b7b22222b444fe8c5114ca289c8fe8a0f0faa045c1468b8281232cb402d8b6f15a22adc2d88b4101220d2c05096b711ae2e440338aed0272162c5bd965d17ba314c7c5434b869602442d88b4100b60df41ab8b2d260e23847a48b7b170638ec3838b05075232e21bec5b10b724e1c048835700b65bf45a08c2f21350d2e2d8809106960df4617965c86fb02441a585b100b65bf45a08b6f165a402c2e48fcb11c23d244fe8b7b17064c245f08f04812316c45a0805b16de2cb455b85e515a22c6c20f80a1172e5bf41be8301094e2decb2e81990121129e02d80a12dfa2b445b78b2d00261dc40cc894301d601ec9fd8345268648fa1bec5b100b62b4420f80a12dfa2e5c55b8b1b066a2dbc5a08b2d00262bac42a8b83021a2d849c38bd906fa1dc49b4437d96822cb45bd965d24ba1c1c1be441f956e2c6c19a8b6f02f22d0459680131722019c2c5839319b62decb2e92d11f16277c4f389e1146a31444a5897b1212))) (q (q (ReplayFast.packedGroup 6 0xba417585cb000e19ac4f790e704ce52d43d4881722610d162318a8712122a0c53287c10e1236140db8b1b00ba549c17182e905d60bf417d8aeb11ea0e54193834113560d14862965e868b2a1c4848c91057e45cc1e78819048a0a8a029c053171623bc9be88ef00a62e2c8a583b716822dbc1ab8b9506ba2e445bd888714fa31442e5837700ba0d8c53d8bbd150629944e28b6116360d14023805f008a261c8848ab70c6e1c1c1da82f906860d6435486a715d6108488b92d686ef044c1da8f8286c72c6c1938339076a0be455b807116ad0d168a583b716f62d045b78345111229f45438c5112123c946d4805d06c60e544658b57025a2e4c1ca8369115e0e9c8b48c8304da2ca41e584092a2e38a21b1cb411b5201744448a87121229f451a8df5076a45a44658b57036e1efc096872319061c341e5935f21cd0d760298b8b11de04e2029c8ef172a014c8258b7a80a71e445c88719076a434c46588cd0a9a00c4144914104fe48dc029924307220c9c2d983cb111247fcb608a8706ba0d645fb435d86d20e549888b410d0623321abc65314410d16a2f88c8863323f448b894f11f2110489f42e18db2160c7b1863485ab4e1c67d9560845756bc1bb831e8377046c08f80be82df1a0c4674125a70e0954a7a40c995622c545728d691699024623f84fe80f32aec92f8cc080b75b7c3f796d30e62113c23f8477007a475c115404d95a2016c5b78091009a1ddc0b78b9100ce01e40dd87310e6611fc23b81251baa235c87a80c903a6072c84390c9003a2adc58296d3261a4cd45768dff26f60c64305904e824b0244026816f0eee06ec398847f0e66074c0e5921f024a4c8c3fe969718b9049602d8091009a05bc033807916821ddc0dd873108ee11fc39981d30062072c99a8b97024a5bf422c8b910b9227ec54988b9072a121c18c88ed0152182c21141bb80b60244026816f00ce01e43bb8b6f0f7e01ac3f7838317e22e5cb7e9387003a49046da8a93152e2d4c78f89fb140e28b4a6595b708b22aec2f588ec80f31ddc03c87ef196d05be048804d0eee05bc30b8481145e0dec914880909fe38e42d08b5c82df016c048804d02de2c6c02c80a116de5bf408681bb26460d1455b8db302f23c7c0cc8cfe8377013404890f500b60244026816f16362b44575832900b204345b080a1172e0494b7e8b41170620fc3bb84c316de007455b80a92d36182c0dd85cb0b92017422c900d15ba13ec2d084ab246a54e40e981cb0062003cb0841bb968205e45cb8c5113f6289c54986db0dc24ac445c82d70d4e0e84964905282df1ddc61840eda5e218ca053c0ed1fe901567a58b60809b2dec048805b15a201343b587fd156e029c02a8c4906ae30c45cb8a67172204943e98b412dfa22d45498a9513f629942e594cb00ba018c02f9603033e4b7c87387551026405a053c7fd1c190156048804d0ffa029c1a28a6700a9029e026805b01221ff40548b6f16a63eac4a0882e809b01342d8816e809b016c0488b7b17061c1c02680a715d62b440f18b1b065205bc0dd8ab716de2d040868aed16c20b5458280c9172e4e1c2848a93273a45945c5839515ad06ee3058b1b06ba38fc170885682df013458d8ad1014e2bac1948b8303c62dec383809100b605bc71f81bb05c3032458282d59e5a0f320ddc35d0c46215a0b7c04d014e016c71f80a9956e2d4c5758b1b16de3c7c8cc8b5501922e5a053c04d1636024402d8b6f068a029c0548b971936215c5a0810d15da04943118d9b1e3e2adc5138db08153029c0268b7b0122016c5b78ad1014203245c88b050152185c311810d15da4cf2054cad1163602845c882c701922c1402d8b53068a2e0c0488b6f113a227c05482d50b66406c3198ab716c2067c0bc833502de265c36f8ff90b0606ec4de93e723ea28420ddc70712ea281c520898f2316127c03f841d237647020b7ca291462281c484898f029e462c92894d28153032458280a11722016c5b78ad1021a2bb468d933c814f0d14026809100b6182c42b80a10192019c65d85b117524b7c61190930146367a026c04d00b602445bd80a70c1616bca008b91170616e45cb87d30e0e4e1c67d9344809b2b4402d8b6f01222dec053860b0b5e50040548ab717222e5c3e983f91706130c43f816f009a28fc63985b1116a0434576416f8122029c30585af172e50045c88c9d17062dec02d8b6f15a2075c0f18aeb1c7e395c5b08d751fea06dc076ce11152501362f28b7b0e0e2b443a392c50ac620742dc887f172e1c1c5b78b6119f63fd46a08a93152e10fc51b84a3191227544ed81b911ea26d447f82eb009a012c17383db02de1aa449240a9a8022e4430585af172e1f4c2f28b830e0e130c81285b11c7e06ec0548b4115da490460d89871a822a4c3a392c508c628dc2b18c89094606dc0dc89d51db623d41758b04814f2dec5c1809100b62dbc5688b53014e45145c8806707862e5c0548cd901da075c0f18aeb1c7e308c80f8b6081db016c5b7809116f62e0c38380a7228a019c1e18b9717221f4c05481bb130e26bc60d879116a62b443a392c50942127c40e8e3f16c23c7c67d8ff5171e18dc6a08a930a52013451b850b237203b44f741bb9dbe042409240a98fa62a34748841a814f024402d8b7b15a22e0c3838ab7014e2bac19781e30152185c4ff85af1722) (ReplayFast.packedGroup 6 0x3144003810f022e5bf45bd87bf11ce024c1aa964308b21cc439b8267055208b61ca82d482f70f8cad585192779046e220850a822f2e545b78b2d1722221c54189e30b16001c473810f172e045c22c84d3150a28b453e8c510fb61f641fc822d1166240c3708143023623f44ae817b016e174480d8b40845b2e4400388e7021e2e5c08b8459172a221c53e8c73045a2d04b7e88b1117108b65cb810f2a522dbc5c88b95165a221c53e8c7305aa2dec00388e7022e1ca454189e30b16116426987bf045a004c8568ad0845b001c55b83550f4a0ef486c4117972e1f6c3ec87bf04ee2dbc5ca8b2d110e2a145168a8313c6241453e8c7318a2162c5bd8b9707f2240c37081670286045c45c83950236245c47e89cf12ba05ec11f8b410e621cdc0db822d15a2004c78684d10ac2377211fcb7b0b8a11c4398873700262b44116c22f0459045e5cb8edf270e3e140a183f90b96017408c88fd12ba05ec05b84d10752521c17e856115a206dc6ee8f0c821f2dec5cb8b9517222dbc11f8277022e2d041558b2d0b16240c4438a53078629f45418a8504da31445328a2d084e4a2c37082970286046c08742ab972e2e544438a7d18e60aaa1e6c9011d210f0e4438c4510a10ede3988cbf101908fe11f827784ee33ea11fc459172a55d408bcb9700a72e5467a8a9316de3a447fd4007972a001c0298b2d022e08fc5bd83c3076e1204a6643b796f62e5c5ca83b716dd0f0e5968b7b16de2e5c5ca8459076f221c53e8c731d222d8413b82ab9d2222d45b094ab04ce0e0c398423f800e045c5cb8b9516de221c53e8c5118e63a445b082771c3222fc0db83950b662d04ac785ca822f014c0038b91172e1f4c5bd87db0fb21efc5968b1b172a045c11f961901b1099e3b08000847f5bf45a08b9716362d849c38887097a37d453e839b074631444e28913122e45844a689cf227e11042374117972e1f4c5bd87db0fb21efc5ca8b6f090240ec75e8cb70e6e2e0c5688001036e221c19b82c716c233ec9c38a83150a354c5328905145a0e8c10c811703c242ac2c18f130d524a5a029c007172a2e445b7805316f608fc3df82ab01b21cdc5b08cfb08b2240c133909d1e3d0aae5cb87db0f861f645b78887150a28b4541890514ca162c58d81b703a22b4419b82c723fa086414f82ab0b665bf448186e1022e050c2b292d685572e5c3ed87c30fb22dbc4438a85145a2d8467d8903022e1aa435392d684ef16ccb7e423f80a62dec5ca8b6f000e2e444438a8314ca130c5078a7d18e62e5c7488b6127923d540298b7b172a2dbc0038b91110e2a0c53284c3141e074453e8c73172e3a445b093c91ae20ae45428a2d14f62ef458d801f156e08e411f817928f6075c1a081690cde19b4575928b23da052c0a692aa80a72dbc5ca80071722221c53e8c73172e3fd45b084c30e322c6c2c58a8314ca1f4c21390b11ae20afc16280530b665972029c7d3110e2a0c4f18a7d146a358c26687211d421c9c2b1870d104a06fc4b48a5c800f23bc5ca8b9116de014c0038b2d04ee1c644438a7d146a0aac5a0965d27aa099c1c9cdb916c10aae5b78b95000e2cb45c888ef00a609dc4438a85145a2a0c5328a7d146a1c642d9842516c22e2c9ea87c12502119c50781b705564c0455b42ab96362e445968b6f1ae20b140bc947b02d2196c354912f122509de5828b1b16f604e49bf950d17162d8413b8393198a0aac3878655110e099c625890323ca2a0c35482e905d6487415f8a1a87272d845bd858b282e0cdc858888d0f8a1f1c53e8a8314f6271453290ab0f261e547838b4115da099c4c3863908b60d5e1748f4084ef4dfc5b0845904ce2d042f084832379099e32a8df4800f014c5828b1b11de2e545c88b6f0986099c5b08f2d000e2dec09c8b8b1e0e2d045768357237a1a6c08983931f5a2e0c5bd82770f7e460a1c9c8870e1e33146fa8a8314f6261c6258a6505d20bac21f902f1e6909de5bd8b83282e1d8419b82c711121cd45418a85150e06dc5328a2d1b2238841be88191e260e5c13b436380ba36a21abcb8b16f6130c293880308fe460c5c1949f110e1c3c6258df514f6261c21f82e905d63cd2003c053160a099c7968b1b11de2e540038b41084a341c38c93d517162d045ca8b9116c2130c5b7888706ae29f45418a7b150a27145248cd9145a0d8c39d85b116a63c7c4c790b723d60dde2528f6708d90d8e5218a6517161c245c887c11706527c77894e502d63e1c60194b5109209a496c8c0c800f2e545c88053160a099c7968b6116362dbc443865514fa2a0c53d8a851bea31444e28a65148628b423185cb06ba0d8c44082e305d651c4575800711ea24bc4ed837d1a8e2d845b7865509863c7c35286a717520dec5d9837728662e0a1bec6a91d2d0dee251855b0ac218d21bbc4b3168608046c08ad12616204c55b8d9100c6316a1b1cb91172a014c58282671e5a2dbc5b086551bea221c53e8c510b9629ec66c8a83120a29944e284c31636271c88487070e3a2e0c1b184b31752234c5688421066e0b1c10c881318990d8e5b08b6f16a63c7c4c78fcd089218d21aec70d068b0ba44c3426780a62c1458d88ef172a2e445b7862f1f7a36e42d98b7b2a1a2e2c5a0888714fa28d49ea834504ce549a1abc583102e3b5a133c463110e2a0c5328a7d149231443e087091b0a)) (q (ReplayFast.packedGroup 6 0x1645bd86531682043412a873b0eda2c14ada82e308022adc14696b7172e04943e996cb16de387445a8b2d1526182c4fd8a0716a6532c2e595b7010a59bc231805f0d5617bc7dc90e0851b1004026810d2b6a2d0406b8b9100b22dec329828d0cfa18745cb812521690a365a08b91009a2dbcafd88ed051a473a200c04d021a1db4ada8255160a016406b8b411722103c5758b7b0ca616e4310862316de5974596858b0b9227dc4fe8c51177a29944f18a271bee123c3ac875303ae204c1a886e12c022c6c200819a81af103c32985b301ae0432207c5b3009a0b3c08643db85f2017422442938736354a0e7c3951aa5016602c8293039e104c5cb42938002103c02641cf87b6016420b8293021a019c3408383039e0362149c8af0526194c5ca80531112558c53e81cf18e6110c06c4417915e0a4c329804d172a014c444956314fa31cc22181d301b10f6e45780590526194c20b8b952dda558c1ed4417809a121c0864059882e016423080070eba104c23844878d021a14b044059809a1de491384612bf60164476441788c2105c238804d0ef250142278f9b26d20d4220bc4172a6511c65ca84610526194c5cb80530eba5bb41edc681111629f46288c7308860f6a230c2930ca6558c33e867f03a62e5c06c87bf07062024a6d80671b922e52227cc77009911266d48b9488871efc1c194db1169103e3bc800085270c9c149844903a607445ea9563009a014c20784270886486caf0444988920bfa149c327089e2e5402687791136195c37785dd052617d4b05922700ce0f24476444f826e221422781d317aa00c4ab1854d0a92014c2078730889f0c9c17b8449a4360362221c427246a486c60893a701b1109e19382f888472bac1988ad08843194c6fa441ba1920bdc17e832700ba337c44544178e52104e9988bd4881f1d74000433382162f8a170c3e52e590b262c186a70db109de94e8ba884cf2d045ca8887150a252453e8a3500a6001c5b786530cce19ac57683bf119e1efc08b87070e161c245c18b8b00a23fcc3fb87f515a24e8456a826704ee043e08785c70e4d09de57685b915d62adc5a98f610da646d2133c33f022108460fd945082df5974673410196822e5438c81012cba37d2080c0531722045c003816f16821efc1df88cf0ca62e544438a7d18a204045f3937882032d043df83bf119e194c3eb8b95110e2a145168a83120a29f46288b6f15d6040436c86db108a08449e2833321d6099c56883532d79099e0ef821d043202dc883421196822adc1aa96bc82031efc1df88cf0ca631440808ab706aa1f8417c41018f822e2c3df83bf119e194c3eb8c51042204045b04211968218bc78f85c90b96018c02f90e7033e2ea20b7c053022e1efc00383bf119e2e54443816f0b622d8434a8653150a28b453d8cd916de2d4c78f898f23161b6c36c848f00f6059c2be81752b6e4de4229801d23b105d630c8a74822f2e545c88887150a28b453e8a350e32014c0038b6f0e461c840db8459022e08442be858b165a099c1df8277156e05d436d82e12032180416442e1972a221c003805314fa31441df8277156e370c5a042c985ee0d4c00e84f709fe12cc3c3427786aa0bda108cb950422099e32d866b047f3e145b04211910e29f451a8723036e2a145168c510dc205d455b83bf06aa1f8417f411797222e544438a7d146a1c8c0db8721150a28b453d8bbd1506299400383f916de045c01385270a6a11842978f87216e1b841e1928b02860a5c7fe8923006e264416481b90676084447c94e715d60b9c03e830e822f2e445ca888714fa28d439181b70e4229ec66c8053000e2dbc1df811729c22bac11f843f29a22adc2d88d5b16a508fe0db83bf29c22bac2e2888714f62ef45418a65047e0c9c1a9835515a22adc0de91bb122e0b9c03e89cf061e11b41088f72847f06dc1df94e115d617141fc82ff00ba01d411f8ab7122e273c236858b11ee46ec03e8c96847f0efc0db826304d606f472f884915a2233c3d88353293e0bfc03b8ff2822f014c00383bf17222e544438a7d146a1c8c0db8117037a4bec5684117910e29f451a87211682118c6a787192cba0efc39181b7122e244408b89c724060bdc19f8aea822f0efc5a0810f036e221c54289491506299453e8c5107f22dbc2e5811715a223dc00c80931a5e1b5c55b942d15d5045e1df8b4114fa314408785cb0ca6233c0db91bb022e2adc84693a11772543208bcaed150a252419d903100fe41d436980b8821f06dc02e82ff06a60d545689449156d014e00383f9172a2e445b78b97021e1f4ca5f8a7d146a3144639805316825bf416b8a531c32229c8ee82712a1e172a029cb971722043c3e98052821f2e545c88b7b021e045c11f8cf50f7e32dc133903b170616c49c38cfb16c22e5c5ca8b6f16a63c7c7328887142628a43ed87c30fb20dcc38882e0847f045c5bd8b97021e2e443ed87d90f7e2e545b78b412dfa33d45148a63152608fc4438a7d15063144521840f0ec2099c5c18b6105aa458435485c9023e245c48a89cf1e5209da207cb410f7e3eb439843dbad9e1cc2155c4b3174908fe5b78b91172a043c5a096fd19fa31445cb81170fb61f643df86d90db621040b3888715062994521823f156e4f1448b89cf0b9209de2618b7b08b25b848c18443087e1d0c5c1423f98e6) (ReplayFast.packedGroup 6 0xd244438a7d146a31cc45b839505ee06dc14481af1912204418e8b830a324bcc7478fb080cf019c03cc25907c644aa033d21f00ce0e0c5bd804d172a096c03c8c051026028401f93c31cc615e45c1870722560f845758c8115a2035c328838503864bea050c3e5205501e63d6851d2ae23c52035c8af1dbe52ac9c3807900d622bc76f94ab00f24e1c170887d009a2e543df838316f6028412d88871b0a2a0c0db8a43036a075c0538bcf10264a1c41892c51705029e0eb8e871726328c3278e63180a4bac5c140a1915e4e3203cd387020a0eb45c9938c80d701e428c93cf006205ec1998ecf01d1019e0bd80790a3214749e78333007d015602a86650cc6246a02ac8b9116a0e8c3ee891a809b013403386ed00a9019e02a804d014e02a43bc80a1021a0d6c46f88e326e6019c726806b189e4c7c87e410d81524cec02640a1809a1de402a88d50142375403340a9809a0d6c02680a90eda0154092810d097e2e42092c8d5113504365cb80a7024a2dec3e9810d003e2adc02a804d015220fc03382cf15d6483c3b68b2d2d962c6ca14832b03ae091c4dc8b04821b013405480550c4248b2054c055009a12fc5c18b2d014e2d040868b6116f601545c88067015205a42eb8b9682d3197c3e98e468153029c0868b4100aa235474a40a780aa184c0268c4f00aa02a446a8b970b66029c0338217172201343bc876d16f62e0c0cc8a9302d228dc55b8c8900ea06dc97f4199814e2e443e9804d116e0e54a6385b52a3e307a0b4c04d0ef216c45a98b2d16f61db45c1870715262a345fc841f15d502a602a8613009a0d6c44e40a780aa184c0e4804c80f348e490f4055809a2dbc02a8079172205a405384e30eda080c8a68899156e16c45758361163623b40bc86f7165a162c24540a782d201e4033804d014e2dec3bc806b259e1cca053c199170605a403c8067009a083c38380a70dee3cdc59685b316a612645c88b6f0b162c6c5b08f1f01524694703817102f2282440e881b1bcd029e03c8b9117061c1c0cc8b5302d217145b7804d172e1f4c1098b6119f64e1c95d8f1f014e41b49a28d41165a110413481a527fe2734b1d8aea842716cc0b441998b6205a603c8b9100aa2dbc026820f168256d4576816906ca084c5c1972316f6066437b8c57165a597458d858b17ba391c888914e833301e45c8821300aa01340b481992e460d94ada8b4121d23a520ccc213009a05a41b28b6f00aa56d45a0807917222d4c78f819911420abc59686f7012623b2109c04d02d20d9402a914c82d305a455b419980f22e445b7804d0ef21e0c3b68b7b165a4ccc5c1416996de2d0403c8b9100aa0134916835b191a195c086965d15da3a542e48c5718a2289ca3d407980aa33e40264055809a01e43b680550c2e186c00f835b160101e602a86170c36007c026807906c205a447082db18c62ebc15a8e8a82d30154033804d02d211845bd416980f201540338f37172e185c5968b910b8a084c68940a982d22dba03ccb6f00aa186c55b8b1b02f22e0c30b8b2d0b8a344c3018079014202a40b4cb611e3e46945128168815316cc02a407996de015430d8ab7163605e45c18617165a17146898429172d01565b7804d045a1e0c30586230dee2adcb7e80551636095408680a91e3e01e46d88199144d095642a88ed2bf5015611686230c1609545bd844f009a1bdcb7e8125172e2adc5a98b4116de2e443e988b5152627ec50385cb00ba29e402a82cf2b6e487c78f405596a62d04086805484ab0134a02822d845a0954307835084ab08b45968b4116de013412a8e932d6e235c5bd8aed18f22e0c72387bf2bb9095600f804d045a0d845a081252dfa09543bc8e7b18ee019ca1d8efd079242b212acb97165a01345bd8c771c3a2e42116cb4116de013458d822d06b628a451389fb18e60c6c313834b172e0494b7e897711722c141ca82550c9a458c5b0434b96820134463965d23f6590a18dc22d1452281c4fd804d06b62cb45a08b6f015a183c5a9831b09460d2c2068aed0b924e147f4965c845b2cb45b7822d094a125c55b44a5809a02b4307831b17220b3c157422d965a2dbc11680ad0c1e2d4c2518b6115da445418d8b9089470134086876d164508b65968ab7003e189c2dc804d06b62d045b78aed213202843bf885517063bf45bd8bdd0e0e27ec65c8a930459125e5a08b6f009a0b3c5c1810d15da42640508497072a0b5454989fb17ba2f9cb228b7a892f01341ad960d0c9a2dea245c5b319490d46227835089131844905448781b6037c30f802088e3197c59a44618ef201ac2e98730859b0b34350444985a623940c993b30872486c9f0444396822e5c32f8053107e1e621edc02f00561a7a146c46f1ece12920e7c28d270e01345cb8b950ca6073c9c78b41051a194c1ed442797522d4a20bcbbd1fcd0f6e02683da88034c646d4428d851a194c2004413a61645fc7b44401872a1002207c48f227110069c3804d172e557445c428d95a201345ca833b156e194c213926f0fc104060268b9515a20c9c19b843b1635035e5c1820f172201645bd870701ae2e5432981012ac619f433c8263172e2d043e98df5110e361494c846b14fa3b7ca558c5118e6094c45f85bf072a446c1c8943f033e5452080c0d700b22dec32980530d06040206bc5b301ae2e442078aeb009a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c4458c61107e04040358a7d14f62a145c58c5118e63364516917905ae58dc7bc82750a6e245479589f30219035e0558351015a221406b81cf05322d8416a844318bd0b5646d93a116ad0a661ca83bf111629f463982d4839f0d441aa861900ea5344685839518224e1c23e85e30ca6354c5cb40d781560d4406b8355111629f462881cf1a162dbc57687e0839f221402940d786aa221403a8d0b00a502ae57583510986035c1c083330a4e167c0e788e507923f3c05583f911160a641b48b97212a222c53e8c7318a20eda1e4c1cf11ca0e04199852701ae2bac1a883f90986194c345888b14fa0a646288c7306d20ede9c38b9716820b5c20f8d52839f0d5406b83810666167c9d1802f0126073a1c0c8dd07010cce30f8c1129a2035c0c98aeb06a2130c199920b07b647a2199c35511160a64b4882d1a70e2d845cb8b4117222dec32f8dd0853329f4639938716c22e5c5a08b91160a197c8b28de518c240046e882e3073e3e94b8640d78c3e064c14c83c918224d8cae985b315d60d441688333007e166437e83b729ea035a1dbc1930532187c168809306a22bac2d983c92ba630449b18333007e166437e865306aa5a441db805d2c0d0ede17f80df25ea52641c84333982204f4199888b14f629f4a7a8b0519b22ef41718c73172e2d040008b53172254a45c58de5175a400445a88b71ee21c5c091951881af035c5cb42d18c3e064c14c83c918224d8c57583550072494c1aa81930c3e0f2460884372ba6024ca7a8ad1172e000406b8b0517163f3c9f484f309d60edc5bd429986aa221435c86bb007e10a4168829907822e5a168caeb06a20b4221bc3e307160a9421842d1910a0d5435c86bb007e10a435185b301262b440358b4100020b445a98b912a522e2c53e8a830b8241d47608dc9146a290c247808b0246544c8e68b83151e2dea214c61f03261694224920a883f446c9df4381877e024c1aa81930701103632a8da88793167c33d86fc87070d5417b817583962ea2055c1930b6205d40b0910501565aaa1c0d59f07010d461a8833115d50e06465843b050a4c521b2c5a526b6112482f436185c641aa1adc65313610d460498ad08697064c9fb431b9f221c0a170c349059f2ffca0f42ab8ede0aaa158c34d19ed0abe2d28773218109f61a98fe30eea07441de8c0884d32f3c12d827c84ab074460c8738848f1164806422d8ec212cc3ac89790e69089e1728e70842f07ec969421395e22c0c8b28af484072c1454088ad16bd041e12d8253020e03f428b8030839300e401d812b227906d61df88ca83471cd42268c06833319c47914183810a0c440a68d9282f72ea40d7873282df1a2c83d4169801e00c2092d27f03862ea2087c34116610366113930081530efca7040a78fce51a202dd6df014e4cc43f787312da6016c29e952f1cbe593a053d633210d0286051944480cf51143ad40599752115425d856f142a18b2000d21f000202840e18353009a2e542d98b4123de0364ad8809300ba05ba000c0a100b2019c457804d172a2b440808b9100a6029c00080a90f6a1edc28c921f1f2a06c40878ad529ce2dec9b393988153029c5c1804d00ce04045c888af00a6016405095a5015220ec94382b1009a2e5490f95c5034606dc5bd870728f902a628e86b90ca25a4c84596d31825029e0508067160a2b440808b911d8e02a4419803f027a029c409804d172a16cc90f85b916822d4c4438a7d150629ec6398a6519b255f408887d316f644dc0d14111909244d494140a7809a22bc080805301423b1c0548833007e019c5828b910d9e01643d991d729da1be463380d915d62dec3e980a6815302840268101115e014c02c80a90f6a14643db8ec7243e19247ca93dd036206cc018811101b213843ad942709be45da054c04d00ce2c140808b9101421ed428c87b700b222bc02986cf021e2dec97a87d329ce02a2087c7b50a3230443db85bf0e6658540d88031266a040c9d5410182020284413810f1f2a487a087c101014201642d9810f104e1ed428c81112d1d04062d98101014201640268b9515a22e0c443810f009a2e5490f85b92b262d4c088802d0a323bfca7686f910260dac6338aea822300c460880ff030604ea087c04d172a221c53e8c511682028402c88af00ba487c2dc85cb19ce564cb7e845911ca1aec0c5963d23d2416a080c0a1005e0b6460894fb243d01662d9805916f601345ca806b0ca6019c5828b41110e29f453d8c73116a22e43ee87df073e244c080871b08c60d74a38410da2de1b6a080c04d2ad103a61aa93b281af01645bd8653009a2e5494c8b90814301ac0268b950f7e02843298d4281430e0c5bd804d172a02843f687eb1d6a1efc0338b050f2218bc03588af0b6616e48f480d7110e29f463988b52dfa23940c8934b20b5035e0268b95110e0b4c1478b41077a044c03588af14fa29ec63989a9177a22d445b835d0ce25bf41ce891b11fa23940c896731306253c6b684370202092c57583cb05c60e0418640a187062dec3df8067160a01344578b9100a61b3c05080a995d6029e171804d172a18bc03585b3243e16e45a0819f16a6221c53e8a7b2532479451a8c7319b219cc338870b116e55f41ca8a1d11e2043c04585ed238a013c0a386b281430cfc0268b9507062dec5c887bf00ce01ac457921f0222) (ReplayFast.packedGroup 6 0x245233cc32d12364d744b38ed50cd119be53d8cd9150629947e0928b1cb242ca334c08d061a053483a42838b9a5704032425f8506097a2b4c761090215a232bc7bb0f6e56942b992868c9b05845bb443385b621bc229415585b610cc632924702aa2ffa316c0b50241189e7e08819176513ce3838cad286613ca311c45d0e4118862bf93828c3b2a1c4848a7b177a0f547c984048c37210c794814188060504205438fa34e0e3a30bc0a7104e3372309c33703c622245df92aa8a631f64298460f82fa102a305c7db25f222da303c33b1f1d09e60c9834307520f8421a88e504f1180e25987670bf335fc5d445f58ee6120430885a527da3492158c2b1175117ce19f85a30b3a3ec49f745f1a4f6455c5ad45eb83ae43522f3caf31b4d1786021830c826f04dc38245dd8f6e4d3c43b42b583120264071420b807e167435e9616841308241059153056a3c522ebd6c11725170e4998922833b3f8caea8df0825f04bc0ce4503948e261c3d087a305d2141c2818243178916de0f984f0855b0ab4abc4207835e081a2d7cb9f111516a63fd95e08b4f11a462a8f9e8b27439494940bf8026494449e80be86074b9451f83031959161611890ca8b070dac446456ba6d621046a74567abf212644098cad0f6e075c5e94347877e01444674211868e08422a2cb7b171647fc5c8453b8962166c27e423d84760a0411e452b87424b2c76045298f023b12120d4f30b3a168c120803e8a13067c47844fb826e0f1c17c44f3924625bc0f542d190fe306c66c82d081bb06249a980dc89df58c4241845289db3ecc3dc874d22f90cd605e891f0232159a075c801272102fe0bc833501d650d405f44ebaa3648fa273c91b14a21f92272c5c30c65138e3df87bb0e9d137e0e1913289ab01d4a0c863289a720c43de44bfa14a50c2253c6950ffe11f4b2844a59966234472f82d90d8d128e31985b10402405224bc07506b2074417d448bae1e5b7473785a6889f113c31943b789060eda230c2851b41113e0fa8b5088871dd421dc341275d10de5ae94e6885323e46e9441fa7be18ca1c0c38115d501ce039813a87b7102413683a68113022447843c98c32178a1dbc7fb0e710e0e09186748703021464b436f972a2deca478b8286cb071c0e68343212e48fa1a8c7d10f9e244a199c1cb21190cbe74690cb195d0b564408a7b177a0cc41b585f11ded0b4658f85ee85532aa45a2429995f62d22133c469182e1c84139943e84274d843924203810a0cbc18841cf875243b20c3cef3116905d630f9224822f0c8499c831c819b1264a808f4f111903063c084f481572e0c5bd8707022d026e3b785a880d701ac04d860d015616e4833835501860e042d88351018230442cf80cd2c3a152411682d0819b16e425980cc818301ac04d80c10155033654782d0818312cc83385b906aa030c0c9809307062ea417b93a1038e002497a92bf07221d6c1339129288a0a62055c06b0b720d54035809b01860e042d8835101560ea406040c3832618341b2920a81570d4403585b101360e040558c1101830e0c16840ab81360e04101806b032616c43068aeb06a2024c2cf8b9701561bf43518889018242546a940c194fa27145688b61160a2e0c84a863705c60dbcab240ab86a201ac04d83810406167c5cb88850c1a024c32985491aa60e541c1878721860cca04dc06b0b622bac1a88093098603340ba809b072a30441d4852701561c6423f822d29ea164c4448d5314fa2d7c59f8b6d16062e0420682e320ca271c6fa80c10e26010c79a40ab872a164c4448a7d18e602ac1098b5f115a0b8c1ca85931112354c53e8b3f16f231cc88482d68183222453e8a7b18e62ef4055830f159e078c5c0409b876e00b40ba80cd00d616c41a8809306aa2ea42dd82f705f2072c0c3809b0792030204dc1af036200b4442809b00120e4406184b328b2239c15440c3910a18340e78333091e17fc061932f0f0e0b543f5954e8137183404d85ff0793123c2598332830f2ea40d88885030e0f240b190ed086a10c4473886710ba1edc0e741879752061c1e4c00907221b242b885790f7a073a1dbc06b06aa2ea417b81c723d10b5621a886d0861073ea7a888914fa31ccb7f96fd05ad05d62dc806a818318342ff80c105f1033603585b9077e01ac2d882d502ea0efc035860d01260d544428d0b05ee033406083b7007a12bc77182051e3215ac2bc84f70e5a073a1dbc17506aa342c06083bf05ee061c049806b0c1a0d4436485ff091e12cc25583c9206d05d60ba83b68793072c199cf1b1111099e01e936f1b4905d604983551fee2304080806b077e0d444428d0b05ee01c41448c7b23d24afc2a5854704ce05d425983330eb505d6442817529ae22221dbc09300d616c41df8355110a233c68582f700e21a6c01785450a9214fc13383b700d60d44049888511122a0c5218175091e12ac81b81cb1b9d05d630684f502ea1e1a1dbc3bf01260d5411684b3257e4bd43ad87bb066744a414cc6e90861099e306803d095e081427a84f701863b8c2bc8175039f1d6c3c340d7a06e0be2055ca81117101ae06b85b301ae02ac575835100d504061df93a11fe501ae04980ad098601ac4458a7d18a234741df8355110a04043298267119e2dec8089331100647a2080c3550fc2342a035cb4116de22141fc80532dfa)) (q (ReplayFast.packedGroup 6 0x2462d0809091ef10f447848ef8d0e00c20d8c3912d1206c2476c03903620722361c3b52486320cb6082f905fa0d0497a46c18d861b0401f41b591b606d2475c66b1b8523a64e28f2e91cf22a44e283570a0e18d2471c49f08c62f5a1abc9c5138e0d5c31b48e180be439a46fc65f0525235e32988c52d7923560ec81c08f9f1a94384888714fa29ec8f289c519b20d741758f2f205234ec3e748d3822e5aac19048d18cc2439a044c96112ca247c6e985ed23d60222464c8a92a4d17e625985f8918f1c3c8b994808d1f1c3c40f8c408beb17d43479146917f0e8448a478f910e197c5d842d5811a0b523c3d0e522c90ca65ce878706521e3a45cc767265522c6100932a914f2124299884e85674c2c1599056914b063c33f86fc909b0b0c6ee40238046213202ac8a500a9185e3ae861682ab1da40aa42d191020b42451c4991e9d03ce0b680f28d9b00bc8684107a5e2041a317c62f0d991a7e317869e8d3718bc34d40098c5e0022005c62f001522863178dee8a4318bc29045258c5e149244fd51516c1040e0818b608c7f18fc5b046898d122d82323c64716c103fe07f8b608c97192c5b04105820a2d82085c10b16c1193e3278b608c9319245b046458c8a2d82321c64316c11a0e3418b608d0f1a1c5b046c38d862d8235dc6bb16c11ae635c8b608d6f1adc5b0467f8cfe2d8233ec67d16c119ee33d8b608a3b14745b046c18d822d82288c51116c1147e28f8b608a3314645b0489d915e000445c489b915e00046e844b7801a12dc69441e9910207a207bc65f01ed0dce4528372828f21fc0a346178fce185a0aac35302a9160e19885829133197c56944338f0210ca3a5c8a30e951cd6451873480df0d4c03740f38d6203ca170c76705c113d645593e885af000416b443f85165ac2195d4fd0f050a4e453829281030cac0404377887e0dda209c3430825072687681c882eb05d427a4529868614a244bc3591fd122560178ea2912752e43c143e787ce4d323b6c3430ed9113e2d8844e8a771d9c29d42118ede0842448c33f1b4d221641693d28d1f1864347486f8ec23b22436c82d1df5219e3088e4490c30d4c9aa40978ec2025a42ec6111a59216630a8f0e90af19545ee444d889a4ca215ac01b0c3e0ad40fd801b10ad08f600d876f047919463288b6090af1dbc11e97151a1d08f60fd90cf047a4604734436f80624cd4609954d03a90136026836e844301341104855809a56ca003c04d000d014e026805281570134055484b809a416a036c04d00d920e60269680905f0134854448d809a123240ac04d2a8120460268dbe901b0134a9a47ff809a5302270c04d09c11896026862486cf01341b347b3809a23a23c7c04d15991e360268b168f1701344774629809a18a23c3c04d15cd1bce02688ea8c5701343154679809a1e322dfc04d0f1d16e602687868b6701343c544a1838656a20a3c6350c72051c7354311893e432c5f483d306210cbe2f6804b1f8a262c4ca86368427127c109879686074cd409d426f82f20432109d433104507a6385870d2a3103be3838bad0932271c1814061809a2a7c5738ab3162d000600094da809f28d40f481e710fe21f419795bd0942127c47f891f13a227d44b0858d108e09bc62d821301de11b4030804e865f529c19741078f6e041c3da44e3a45e208a134c87f065a2f045cd4001a70e53d4134810b0b7e545412d80010f7a39b49788bcb0a3a3db4a2e83f4800353d413485bf2a2a0004b16864f24710006a7a826902164f0c3c185bf2a2a096c32784e316f653d4134810b27862e442dc85b3102616fca8a887d172e00045a08b531636221c911947d14fa2a0c53d8ad1036e28d46398a65177a54742db91dd0de64aa42a8867915d509a6a7a94c90f6653d45cb8001076609a490f47b3a9ea1ffc28c87b3246a0e423ffd4f50ffe194490f825b0f76486c5c947ffa40a53d23fec339156d1f962e485cb00c6439a3f0c39528951f3e7a0863a836306c4a75479f8ea615e465a479d8f5e1bc22bcc5790ada1bf23ccc54d0a7e1ee23cacc731d211e4e91a8d008f133ac40184783809a2e523bfc2ab165915ce74e87bb0f6e44f42b9812a8efb206494a47798cd22eca3bbcfa725ad1dc693589168bc3011c2f0476da19230dc678476b8686432461b931a8ecb49fc93b475f922e439c499828287ff05c40a48404802f2f74086801707fe087a39fc73f0bdd1d3e0fd8ecd1cf11d361d482fd05f20d4c0ea474b8cda1f3c6e447358fa20e74760472f877e3b2a396c33f06391ca65d4825b24891c9603d8e668e3b2ee446193d08e2f08045d447119752080412d8ecd02551be61298e5c8def06dc0e687231cba1efc4d846f38ce60e8c45f408182da020405c46ef8e46353c8ab90548ddb248c374c2eb11f105360a5929a829305240a685ec8dcf44841e146d7a46a1b56241841e8243247c8c781208da70d0c26a42598b4a1dcc43c41698b4a1dcc438410784b2094c083803f0a2648f40b446c987d24fba363c7dd12291b16b6094548d7b3e4c0bf419d86a60672218c8dd078206d452582891a5506ee4458a85129206eca214153867e3ec42188d1102a6369a037c4530d1641ec037841125ce18ca0b7c1930c2a05bc60894d08d430b6c9d9469d8102247a34cc3d517651a16a05806a8d03213c42482730a66) (ReplayFast.packedGroup 6 0xd744b0898307f6102c16282c723da06fc12580f1232a1ba41bf43fb923e0fec0b9891318b6212496b8499141613ca272c0892192149c1ca8783141e223c54389091ff62e4455b84671636100c202816d13fd119e4478a7b19b22cb45a984950d5e17a220bc089076a1e0c2d889a31635088658d8aeb156e2c146b48b52832b432434a83c708fa18442cf86331ff6428400688c30a9e14942b8803b032a219a079c88f150e54345968b1b156e2c145a980f308cd022627280891fe601dc46787e90f7e3fbc21282210f06283c3c586110bc61c7422c81b716f60dde623872686571cac09585991e321bf213fce4f09a5093e512863281131394044416b8796490ca9b40898112088497681b700ea3c1c30c87830bc611640b5408989ca02220b5cb8b29762dea044c2210112093c13f8f070f06283c46688cf02d634dc98187bf10ca200419582fd05f20d0495f837708b21d545174377803a13e4813901b1eb90cae3198a2127a109fe127878b1199093e34686111e0e18cc2f193db08fa567c40588ce8393105c53d40898b620222064c24f0f92072400440898f060224064827f0ca61a0c72f95e705532dbc58d8ab715a2128c53f4299968a128c553427f80ee02240b5c0071966233a064c78329fe02242728a85129229ec5de807700ba03241548b1b156e2d4c3d38aea81d7128c36c40c9943626c2044c22109861e0c50786cf0c660cac7fd8f070112567c508888f14fa2a0c53d8a3514ca336458d8b8b16f64f5455b8b5317222b4458287c1029e19bca4e8e21123e14bc8304089865654dc34682211ff618cc0cf807709861e0c50780eb0062233cacf8527204e1efca7f837714fa2a0c53d8a870e7628d45de8cd912122dec0648c2916b63a840b58b1b15d652c41b59157011103ae075868d0c66071c4088a0f0f060cac7fd88cf038e09fc5c6888f14f62ef466c829916362d4c57594b1160a30a4951432b84421a34308863300ee1e0c50789b124323c1c19589e7003a223c53d8cd90dda202c2a5854710ba409c27f848f0b7217bc258807b1193517473346ed849e1f240e4812b02a200242cc89688657283c3c1868d13623c1c3df9219044218cc0cf807709861bb440585271ff6409ca7f8a8314f60ddc5328cd90e7630a458d8b8b16f60cac5c88aeb29620dac3be8b5b296a022604481be86ef171453d8cd906562adc5c88aeb010a19bc1bb85ee8ddb093c3e481c900123fea27acb8b16f62bac58284f515a10886272822089471a945a9422184423fbc46787e90f7e3fcc03b84250f06283c3c58a29111e2a0c48286ed05fa0be40db83410b7e128c5568b5b16f51bb61108fef119e10943f4878b1452289c319446797222e2c4478a8314ca29ec5bd85450f8223241ae866f08ba1df437642218b62233c78388cd08ce50bc518822114261e2a518c467119e3c1c3df8783141e567c4478a7d146a2e2c5bd8709101a1c8c0db8d2f0b7e128a515c00d215e002c01c8eaf0391268e5758ab716a62c146b489a3150e53fa233ca2b0b622c6c3c18a0f119e567c3df8f071452223c5758b7b156e2cb45c8832b17162d4c53d8a85010a119c9408bbd129235dc0db8b0522d201748da80bb010205cc26590b30786205c8f64a2980ea185451485e28193032457f4a2b9e0e1e0c46688cf0f7e2dec5c587091b0a06dc5154a2f96f63d645c14a2b8f164f4465943c980ea0f22508c1c31a5d279e1a08a111a5e070c17c89e72c2223b40058ffa84430884514c45123cd289e7f98077144b0bf4510c2f903860d9a50dc8cd19661e2a3fec7fd1635283e507832703e61e0c50bcb1b066e2b420fbd02720360c8403d81f6879311f41e44a1380ee32ca0f9c5b10c66036408bc1f3022d28461e295e6941f1e0c506cb1b0f1b0cb4575432986522e7c3c64a098e0e206c6204a018402045a4ffc17323d91a661e98698875b16747808c0504b61cac1d6857121761c024fdc00d1e02301401685208437078c6b394830436086426482c11aba1b824fcc7752a15118603b960b0ec637c4241847b0062547c0fa84608ea31d842598d28846f197c6a48750826f00c48f482f90c5604da11ac235046e1e0400f49e7a7ca547a4f0c5190f75041e0838bb693bb0ea44cb910f1eda00fc085838c93b7041428f8f01113d27560ad865093a34f043da451f8a3e1ed24e6c2532b023db432395ee890b39fc24249c39d1a286c3a449c1838a26fe0fa84f0937b267c01849bb8a3a26e691c8bfa932f20c44cb49ab93561ed24dac7b50dba26ae28c8030934f1c84393870d04e250fa4d0c8870caa35124cfc10517262fea4cec1d71e0518363068ebe933712e45d2499999622fea4cbc51d0f69265632985ca932356bc693831e8ba707441a0952a81474a3c19286fd0146174c315415982b20c924c5c3432d210d161a29470931319ec33f803092f713f42bb924e92f3062c5ff49758eba46424b9c8e50d76062c816884a92e3167435c870092d31ae437e496788f2153a4a5c67d1361251e2d28dea928b30442d1961681ff03fc328494388b2377a4a0cc872dda504249fc2f905fa07441b3493d868648cc209493b876a26c40d885a9025a1a6a49ac1fb213d249623f8477182221ec21b490783c659c2477c68911dd1f1e17c82f72d8206c23e2c7c70f8a244a481d67f2539))) (q (q (ReplayFast.packedGroup 6 0x2a0c5329003163652d45438909120a29f46288b050e760adc50b802115a20b1c855858103b20f441e78923176625bc586891503de102c08c811d224507663c18887150629948558581058e400ca5a8a871212241464887190d9e519420491250bfa2c3448b8033048a0a8c0ec895912ca05f40e08cd683472cb43c18887150629948018b1b150e242453d8bbd160a5434a9b8aeb065a0b8c32d8ad103464f645c1465b865a390c17182c72156293c0ef84090b022c347c98bb2834707440d1450f863e2cb43c186cf024e13145c880371682221c543890914f62ef454189e3120a2c1458d8813293e331440b88190a1e0c0415b8a1700422b4416385fd07960f44491896f03de004c82b8ab68bfb0b1c3c18887150e2424a32840902ce40b432e8b0d176605b455b8609013a23ea287c783160a2c6ca9b8aeb065a0b8c7218d7703ae1d6ca33848f15a20b1c52781db081244941cb8f930f3641145d9431f965a1e0c09384c5172200dc5a08887150e242453d8cd9177a2a0c4828a6514fa2c1458d87192a1a20345a9873b063e52d4801850f060210ec50b8ad1058e42ac2c085fd02920f3c4918bb312de24540f784cb2b8117f64438a8314ca42ac2c08d910f7e0b1c80194b5150e24244828a7d18a23244367911f28ca245448b8409072a25644b285950cae2ecc0be82450546235466b45958cfa233a21dc7630875143e6288783160a2c6ca9b8aeb065a0b8c2178669223e3dc4a8c431f8e762d4c01b87831682221c543890914f633645de8a83120a29f45828b1b2a1a1b3c4098fc1103217f418094910992285c56882c70cb60f2c0a4892312de07bc0098ab706861dac115831f0d22200c2ca90970a1e259a32dc2c70f06221c543890914f63364a32840917f6197458686270caf1ac431dc13f20e917f65a98c510f062c1458d953704422bac056832d05c610bc88f8e430cd235dc7b8879b1abd0ade3b1949117460adc49a41a38ec6266c0d18f088b7b198497044c9801a08046c093d7091e3ab43929138898b00dc3c185bd110d049e3c18127171512564678e5d0d260322093cb91024e0da401b83b5099222a42fe8b1b16822cb4443865d14fa2a0c6288a4914ca290c2b389b10f7e31ec24a8ba90c7651bc10084c515a21d6c4098d90892b527c5c194b50e1e1254a72463b975251bc94e81cb00e20d9c17b45fd876a00dc5bd8b41165a14bc3848327197115c682b86c2899340b409344c5897217f446444a797f619f42398c7b118604140cfc38d28ba1ae47278650824f1e0c2538037110e29f45c58b41172220345a98c51033e159c45489b1165a00dc5a08b53033e19745c5890b110e2a1c4848a7b19b22ef4541890514ca2c6c53e83b508e61b3c3df88c118f61df4089812717322bac3378a91085e24645d9892323da257448a896f078615c4440871511ea022c2f7830f099213140f692cd043e05f43d545719506299458d877d150a47942b8863a824f2284093463b94f633645cc8aeb0cde2a4411389228ae3116c283849112a5067e01b8887150629945968b4117162c6c1da894b03661efc4028c7b2c221df40cf946f253a285c568805d00e219bc6738571156d06ce0d9894a8ae3116c20e8c968acf39744ca854783a64e52093c3b5136231ec857800f01fa049c61b965b08aa18ac3cf44a7894e1e0a297d65d0a89129e01b84a70ca6597440a44e5acfe5b0485744a796f6220c01b888716f60ed446787bf14fa28d4b2e8720892b1efc63d87a302264022212d1a516a5105e1e7906887f715bc29043c5a0c630121bac9290d690bc60bb865b19d1099614e804c8497276c08593c2847b0d3411e41b3820a31ea078c25b025609fc5968b7b0ace2e0a044c9150d3100de58d808921921a543c180372b360f2403a8395141e03c40d98343111629ec5438cd91212092c212878b1ff609942028b2d16a62dbc0b391a523162e0c03d90c71edd092e50787830112432434a8f07006e0f24acd80f10366222c53d8cd91b9a06dc1a18527076a3fec125826587962dbc5a98f432315092ea868a7d150e28d44848b7b160a2cb45a98b8b16de1f3c384964c8367022486487832b3603c47838527076a0e5450795371ff6222c0caca7d14f62a1c4d48bbd19b224242018b7b15d62c145a98b6f05c618744568379094623a48f2826503d103cea868b7b15d62c143718b8a81e3022486486950f0600dcacd83c900ea3c1c1e283b5072a283c30a80d9145218cc2f191db08b240f40788dcd2da61512078c5bf0a8a1eec7d98b512b8500de58d8ffb006e022486480f30b62130c7838527076a0e543c18a0f111629f453d8a8501e2271466c8a2d156e0654212878b160a2d4c5b7883f079e323c25181791cb63a2436f41958b6254345bd8b051716001c5b78709094e128c4c3850106ea18ea079c5b1006e02241da83950f06283c3198ffb11162c6c53d8cd9033e03c455b8b05165a2d4c5b783cf0d4a263c8c59029092a1072078ca8712122adca2d8404806f105c04490c90d2a00dc2d8847d0c22065431985e30b6a567c3fa82f111a608040d98656806f567c20b8301011243247838527076a0e543c18a0f0b6213947fd80f30f222c6c5c88ab7111e2a1c4848a831486299453e89a9146a29ec2338b7b160a2cb45a988ad07a20f3c48f80371246) (ReplayFast.packedGroup 6 0xdc5a08b53165a2e444438a7b19b202e402080a31706378c03d87ef1506290c22c845b1fd61cc433c822f04460c8ca9b8aeb17da05ca078cb53006e2d045c88b2d110e29f46288a8313c602e402080a31706126482c8a7b19b2378c6a5814b0fde2a1c4848a4316361b3c07884592a5e032c6fa95c1099a133c3da80430162194c2c088131fde47b46668797072a1c4c20388f909b903c65c880b90082028c3f78feb0e62074433c40a396a600dc5a08b2d110e2a1c4848a7b19b22a0c4828a6514fa314458d87910d9e1cec14783cb029203c41308b052a6e1d8c1e78a1715a20b1c19280cb1bea570402e86531fde0e5420580a308ce247c5d992d712ae1a0466b817c8147194c5a987ef132e593c5fd85190992072c89b93df241a554cac6854301450c96078828f0fde11641928feb0cfa5b4c28c964e81e300dc5a0828f0fde05cc078832596a62cb44438a7b19b2052439d87ef150624145328b1b0f2211647f58de9036e285c5688467058e086410f829d09964b5c427428f806e2d044438a8712122c6c14782610ec62b44a3283951fde194c72e8df508b23e32147c0370fde2d044438a87121229f4628805901e30d6c6fa40598fde00dc5a08b1b08b237a45689465072a159c7f74041806e2d045c88b2d110e2a0c5218b1b16f659740788b0500b20f441e78041170628bc504891f2b82316a020c0f100b254dc01b965d16f62d0459688871506278c05c8457163654dc01b965d16f62e44596888714fa31443c880cb00ba0c940208b41110e29ec66c8a8313c629f451a96770dbd01660788b05006e59745bd8b4117222cb44438a831486278c53e8a3514f601645c18a2f0e0e0a0c5a984c5051e32ba262c88714fa28d454189e314860a0c5a9870714f615ac147c493205a22b4ae0834518b50a0e38395f9093215aa02cc0f1160a00dcb2e8b7b16822e4459688871506278c58d80b90d9e1cec02c8283051e2bac22bd38900ba2cb45d4820109be4c2c2df8ad1156e1d642478ffe851f221c543890914f62ef45418a6514fa314419682e31c8640b418e88ad0cb64e24ae0835d23ca178438590ff22b2316c88b42838d9e02e40788059160a00dc5bd8b4117222cb44438a7b177a2a0c4f18a7d146a2c6c3c8881305062bac9c4805d1752080426f85bf0ea90a0eb3b88130e760cb41718e431aee3aac0eb882525ae1d6c52b8087091e3ee42b54059960a00dcb2e8b7b16822e44596888714fa314458d88af16a6032c02e805905062bac19280419682221c53d8b05115a0d7453e8c51063a592c32980cb00ba57045a98a8314ca28d436688a10082488c4248f9f058a50fa020c7bf0fae316c22b938b122e010428088f921fe12444aa4283ab82221c53d8bbd1506299453e8c51065a0b8c6b485e10cd20a0c18e88ad08ce0d74a5787d70ebd0a0e4438a7d18a228d426291e5050643fc4974059965a2dec5a0964b0ca6221c53e8c512cba032c02e95c116a61cec5828a7b19b22ef454189e30f22204cb3b812715d60c9435a828f242a1b34450825d00b21edc3a988c32b3216fa192cbfb0402137c2df9014824f0cb41718eab0cd24b5a078c03716f62d045c88b2d01721bb43748325024e00dcb2e8b7b16822cb44438a7b19b22a0c5218a6514fa314451a8b1b16a6032cb2595c102920174329826701e20cb41e984670cb90c965bd8b2d0dd20c92376cb7b165a2e0c38393b08dd31b8c01b8b412c96194c1da89b10f3a3ada192c12706d200dcb2e8b7b16822cb44438a83148629f46288a35163622bc5a980cb2c965704afc805d0ca62e0c133832501e303c45754325910e29f4628831d150e242453d8cd9150629941968467152247b4a5784030fae0e9a133c32504cd049e01b965d16f62d04596888714f6336454189e314fa28d43c888132cee049c1e58f1517521b7e1508b4116a657040a492d7123e316c7504127965a00dc409965d024e1b7c3718a2f0f7e2ba2371c3b50e211b7e5968b7b006e2d04b258653110e29f4628965d019601745a981271506290c51a80f1876a26c48b482f901e20d0459446b5904a4b5c52b814f0d6224c4ae74127806e2c6c575812710263ada34aca551049049e5bd8b41110e2a0c4f18b532c9657040938b83145e1264420936a824f0cb44438a8313c659dc4098369150e242453d8cd9177a241453e8c51146a1e44457873b04ce0c7454891ed25ae100c755829f024e0ee68d083a684cf3b4413382a30d761ae41dc81052d1200fa341c34103a21d9233bc56713610c9641988310bfa0c9232ec91f18b652ba2fec6bb007d174ea5791ed0fae143e82a884e898b477443e846917ba353cae086770fae2862133c67d04ce0c964198831007e042c32885190f5a4f2a18fcc5b056d0c762359050856f16348f942a3977226aa133ced10347068c28c8bd11379076612d8ea6834730145fd41738fde16544dc851917a1049e44082e52c52099a05ccb8b024e543401b84c517221e0c58d8b0516822cb44438a8314f62a145438a6514862524484831f0a1e52d480181a303b22e0c387868f1896539424981d705460f2c1e883cf1766245482b8325063a2adc03d832700c605cc05c42a38f062c6c1518a1715a20b1c81f912529d10a8e15885d283b300dc09384c517220c7c28781a306022cb43c18b41110e)) (q (ReplayFast.packedGroup 6 0x6fe91182c704c103263c184c30d9e0324ae0911f023211641e583cf058e248c5688911287a00645c18fbf195e2adc247861f0eda006ca6a4127960a1e0c58d953715d6447c17186690193174c3ea94ae809f2c143c1803717222d4c5a08887150e242453d8cd9177a2a0c5328a7d18a228d458d8791002a130c3678fc1009e03245c1881d024e2b441638119015e0f4420481430c7504661cc840b023204746d440af923e088c01380ae824f1b3c58280c917061e0c5a08887150e242453e8c5114f6049c1e8911f0be21c1c6288a350d9e22bc1a0820d08c611ac4898345115a19f437a92790b96305402e81b72265049e10786cf01922e0c40e878316a62d044438a7b19b23f044098a8712122a144a48a8314ca29f46288a350f22130c7948923123e24440df80190dbe116423580af02263efc5dc8ab70c3e1db400d86910b3e2d3c2a784f701a7144c26040c98f062d4c5a0888714f633647e08813150e242453e8c510f2222bc39d8ca915a20b1c06492d7104a0f440a08a5714aa447c5868c5b0dcd03263c18b41110e29f41638a8712122a0c4828c5114f60f3c14f9043082e3e9c88f840923420e540db81b905ee0bf41a1805d156e032c6d480b308c611ac87386f51e820bac48e404f960a1e0c58d953715d6447c17181270cd23aac2f8822280832c6c3c180c50082285c19c832d076a2adc5758d2f20ee073472e404186d21e0c01b8b7b17222d4c5a08887150e242453d8cd91506290c5328a7d18a228d458d80c5002a130c36780c9009e2bac0208b83009a1c1c6198023066e2b4416381e1045e034c18f43378f06221c53e8a350e0e0d6c575431f87be447c11140418f0600dc5c88b41110e2a1c4848a7b19b22a0c5328a7d18a22c6c00a84c30d9e0104162831d063e174c2a886af0cde47142e087bf00f6155488790ab007e2b441f68d54863f1e0c09e832501365422027c037002a031458d8b9116f603243c18b531682221c53d8cd9177a2a0c5218a6514fa28d426186cf066e2e0c0268707195e529c6199271063e21fc8ee8669009e4a6a19bc783006e2e445a0888714f633645418a6514fa314458d801509861b3c0208a91063a0b142e9866f0f7e028a162c1131772028a064c3690f062d4c5a08887150e242453d8cd9150624145328a7d18a228d426186cf1f820b14575833717061c1c40e80c906b60c7456882c7064a247c1ef911f015d0d6e1da86f71a5d0cde40983690f061e44457873b008232a418e8ad1058e0c9496b82a1053e447c1dc9464864b052432b8408858b33645de8c51146a1e0c36782c517061c1c40e831f10fe4774334891f015e044c88f8bb9079626c47598e5c863f33643c18bad22e20b9416890cb15220322162c3690f2222bc39d804115220c7496b82bf07a63aac201912511020e9c1388e26851f0afca6c912529c506fe4b1911f18b6498c013846b0e421c9c38681be84cf2ee4151802f2c9d09863eb822f914e143a111cbb3123e245462d846b1d41071629b85390b91068e2cf80d58a32153a064c3b50cfa252c0648ff30f5e04141c840c992961fdc0d140c5818a543400a84c30d9e00dc3c18b1b17162d045c88b7b160a1f0438488872502549c53e8a8314f60ba451a8a4914ca4f543e5846328e225844f880c90b1a205cb1c40c98786388416281be818b2c6c3c180c90bca00542618037018a0354078ca1706720cb40788ab681ab2e0c5c8949f17162dec38487c10f0622246c18545009a29f454181a1146a299452180232c261d0c74d81bf13b2257a062c3b501aa0fc40e2916905ee1394062906719e635845d441c581aa0fc41da81b1051223b4018859f0a9640b476180090ede075206ac3b5129612545d440d38292447a064c0c91362194c3c1803717162d045c88b7b2502221c0db8a7d22d231445f340c981921e0a067d243287a1b0c97a9554819300dc1f880b90f7e0ed400a8b1b17162e445bd8b53110e4a0453e8a8314f606dc51a8a6519b245a417b8ee709ca033c06a80d308b20d645688e210afa1bf427b86a31bf502e61da8e5d0cfa45040648a2b206e1392057c9f1063d005600a878281470ed44d886f90ae5023e5d488cf1cba1a4c0e38fb680b30ed43718eb71752096c37840418cfa099a00ac0b9006e2d045c88041002a01641e580af011e028c1da82612a6e19e4158868281e30ac457540a3806e2d04596808f072a0f2c4438a8712122a0c4f1890514ca2c6c05182612a6e1d8c50b8ad11bea0b1c329840b02ce415c55b8ba91f42399c2be85fb0bee1bf2057c015017201043f784592ccd016605c8041006e2d045c88887150e242453d8bbd16360164047839528ca2b440518b0519ce01741ca964503a22bac1968d7725fe10140578ab6814700dc5a083b5011f10847f74059802a02e402087ef17222cb422c8feb0e62016433c81c51751016622c8feb036e00dc5a084650fde1c644438a8712122a0c4828a6514fa314458d8791115e01646f48b05142e2b441639465043e44941cb84cb09ce214200ac041006e2d045c88b2d110e2a1c4848a7b19b22a0c4f18a7d18a22c6c05c86cf16a6028c5c18d4b1bc612640a5905901e2088c0658df52b82133426780430162194c2c08fef23da0e54047890d12ae00540be83370815023e49c891f07a6023a111c0f10796) (ReplayFast.packedGroup 6 0x2a0c53d8a8714ca33644848041160a025404d8b83009e30a40878ad1058e009c08c83251b2242ac453822f24f616341e78bba804f20744458a7b19b230a45438909150624145328a7d18a20b1c08c8325123e255c4f880a1004e0e5c15b840b04e605f410f8f5301661d0489c40a1922603140e28e20809f1fbc33e8595009e432204dc0a1013502560208b05006e2d045a9888b14f633645418a4314ca2e4458d800f0602005426186cf1716543404a94b117061c3c5e493d918661e5ca5a82e905d602bc47a82bf058e45d204acb8b008200dc5a08b5311162a0c5328a7d18a22e4458d800f0046005426186cf0ec2043c9988ad11cba025408983c70146204c855946301920312051c76112fe1d4c2648d09095a061407d8302808300dc5a0888b14fa314458d800f0046005402087ef0ced01065a08b530082222c53d8cd91506290c5328b9109861b3c5c580d329622e0c5e48c290145034e5a0888b1506299453e8c510ec222840698813042e19dc9428ad081a725fc3a98d09095a0a9a020c88b14f633645418a4314ca2e4426186cf02e601045c594b117061c3c5e48c33014752d405180ae818b448482a40af91162a1c4848a7b19b22a0c5328a7d18a2229c427822f0b1a447c4f88149053a247a051c2c7010e2b42050c7ef0ec2460cb6f847f08ee5b4c6138520813719f43f7804f0b2a1d848c196df1ed65b4c0988bfb0c9235fc26b844d0df9021e1da96688083129c020400f804600540078061168e0ca2007c00f0f05013e2cf847f01a9003e0118015001e013c4458a7b177a016c3b0877b1fcd013e011800f00671fbc051400f9636005426186cf006e003ca86953717162d045c88b5315d62c1444582e314fa2a0c53d8a8727b2261c7b88c51085e29945de8cd91212447c6bb8e431ad219a4045808711f223d4478895b12da1f141478d9103d9003e0118b8b17222d4c575888b14fa2a0c53d8a4319b2003ca4f8b830e1e37041188e8d006622a454891712195003e5a9888b14f6336453e8aeb1716013c4548a91085e003a043c8191f82189c49188f513ae022c22385ee801f1cec01b8b4116a6222c543890914f633645de8a8314ca29f46288b91004611cc38c80150d9e0ed433b87bf18f6003c6c88ad1282e2d1c22c893f00ba032a007c113076a204c40c8fc10c4e247c4ab8087079605ac6418129253a24fca8b800f055a12b47814087806e2d0404380ad112e05f47098ad0810f2bac55b893f17be021402e82e7190a17ba027c023006719f41da81b312960e34b448033215d01062ca8bcd230500ce4018c8b04660034291865080471e0c58d802300660ce40208a1705622ada020c78d00472c6c00a80c5006600dc4448b9109861b3c0278b4116f6026c0208b83010e013481681d71506299453e8a350046290c6578707160a314453d88ad06ba271c175930b156e1f943309189058e42ac2aa822e810f00540628033013601045c1804f160a2dec01b8b411722130c81688ad103a1c1c582888914f629f42f286cf06ba271c17580d3027a021c55b905705660fca043c3d111122a1c4848a7d18a228d40b6831d0be210242028843058e0e64a1f8c148083010405780868137013c5828b7b002a0314019888914f62ef45418a4314fa181457582e31aee390c03d81d70142026c5c18707195e123c2ff91f10d6d026e740809b015f20cc82f40a1802a00cc4448a7b177a013c5828aeb1c86075c5bd881301362e0c38380a1115a40b2050d12d1609026e259875a810f01040508e80809f0054019803711122a0c5218a7d146a2dec04d8b830e0e021c057804d195e075c24786050ae20d6c027930b07d616e400e883b0b3213f2057c813009f15c402783eb20bd021e5bd809b17061c1c0628033002a22245418a4314fa18145758087195e36bc2478ad1006e2d046288a35076a1bdc8b482f700ba0d64b608c832d1226541fa8a031fe5021e5bd8015018a00cc01b88891506290c5c8809b17062baca538b41205a2a1c4848a7b177a299453e8a350bca130c367881b022a21fc16280af07aa3e4c30e8269061a102413681e7010e210c8738ea0822b22245418a43294e1c1c543890914fa1b3c4e3917105ca034c1ea811515a20b1c309813f081104561da8a85129229f451a86f722d20bdc02e835901022ada069c81b1506299453e89c518a228d47948375015e23d433084630c6e04542e7409b818a0164019404f8ae20fb41f5803f19e61664257809d062e15ec0928d39105d010625980359b022ea2019c0c5002a00dc3c18b1b16822dec4438a7d00660c9c50b8339065a2adc575861f047a006c3b68b830d22167c3fa8707041a11642a784f70a2e034a019c0410f0600dc5bd8b9116a62d044438a87121229ec66c8bbd1506290c5328a7d18a22c6c06286cf115e013c01980350cde47143eb87d500f6026c06490ab15a250dc5c18707186503262aa85570b81026e5828783163654dc575911f05c635a404581e9122e2eb449988ad0dea01942e54033818a2dec020804f160a1e0c01b8b9116a62d044438a8712122a144a48a7b177a2a0c5218a6514fa314458d801509861b3c09380c9027a00cc1e8911f037e2b4404d8b83009a1c1c3cb85f1060228d41a0820d08b211ac48a891312da0d140f588ad25b219f43df81a32c9d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c55b817b15a22dcca418913074e0ffc48f408b94f633645c192d516f629f46288f25150a28b48fb8a871212364c0208118811300dc5a0800b16de2dec53e8c5117161c2400c8115019e3c94a86887f16362a1451691f714f633645418905012a40b45a990750b82028c57595b701163de46c9817b01122b4424d8e5b2376028418492c6822b29ec66c8a7d006e2d045bd8b1b012a0c9c50b8339065a2adc575876d205a2d4c10685e908b25974247878100365afa067c019171604548168a7d146a00dc5a08b7b17061f2c58d800b16de2a1451691f718a229ec3848b53138e41d402580cf160a04d41ae8171010605cc3af40cf9706002c01b8b410b82127c83a804b16de29ec66c92d514fa28d45bd87cb16362a1451691f7150e24245418a43120a0254457836902422adc0bd8ad116e6033c8e1412194f633646c980830241045604a8019006e002c58d8b6f205a29f451a8b4117162dec3e58a85145a47dc543890918a229ec3848b53138e41d42e0804b022a2c1400a82e915d64b6c56880af12261d7ca38808324a2126c48f411596f61c2453e89c700962d04457836901462bac2178305022900665c58019024e54340058b6f1636025401b81a3142e0ce40bd8ab683472d045bd8709276222ac53e8a3517061f2c5418a43107e068c55b817b15a22dcca4184d9150a28b453d8cd90d5a4b5447f8bb31aba27d47bd810c834729f451a8b4116f62e0c3e58a8712122a0c5218c51115e05e4475902d02e60e9c48a8b53118e3f5c8ef412797160064816812682f70ed41ac9517281e0bdc03886870dd505ce543890914fa28d40b940d7915e0da42b883cb01ad05ce3e687ab1829049e01b8b4116f62e0c0058b6f0e122d4c35680a5026a048658280371682002c5b78a7b19b22e0c96a8a7d18a22c6c04a88af0136049c50b833902422ada09ac709014a29ec66c92d514fa271c5418a431492314451a82eb05d204c489c943309e638c45d98b731ef61f92098c49f219623e4122882113da14b2093ca7d146a2dec5c187cb150e242453d8cd91506290c62880410be2447c1d38913118e247a052ca7d138e2a0c5218a7b05a245c4217858480332dec5c58709006e025400c950d014a028e5a08b7b01464ec41f683eb165a2ffc3b38d08814b40b4575800b16de0064a86887f14f633645a98f790d56022658d8aeb065a00dc5a0800b16de2dec53e8c511e4a2a1c4848a85145a25245c58709012a20fc1da93b1014a2b4409380890cd605dc88f810d07a62eea044ca7d146a02bc04480a0815f1c243e680ae81430cb4543890914f62ef453e8c51146a1c24186830b0142022c0ed875e824f02b43d38367263102965968767041e049c55b801b06b23f0c4e480a4824f2a144a48a7b177a05e404284be80332e2c58d8095001600dc00c92db142e40b453e8b6f16f61c245a989c70d561ab453e8a3516822dec96d87cb15a231443848127165a1d9c0988ab7068602ca098ca87121229f46288a8316822dec0988b0505d60ba449392510fca19ac7da4131950e242453e8c51115e0da405183cb223e0462093c4691b1a592c9c495c1034a06f43688047187e1d7a00cd02d006e2d045bd8b8b0e1229f4575917116360cb453d8cd918a2002c5b78095115e2d4c4e3842f0d56005417183b501364ec4596876700320454182869902d617bc64292f52b1d00665968b53150a252453d8cd914fa31445b78b41041e048455b862902f2021405e85ef00220064247932f11ee2432090c35911ae503a08cc17907b6477a08aca7d18a22a1c484911f1e4a28d438480a1074e477c3af410f8a0a163c032893713e9035e2f883a70809034e1a18322819f0e9c1ff40b391622fea057c1bd0e450296a0783b52c221a1c41a82f881470ed406740a18f9a455c391409ba7c651dc47740958016001a047c3b51195013e3878c0f08d2391c39082eb0cc2140c519404182920f7c15082648067119422d83451225009e0a581208017567c00540238ed2177200ad50d2a762c12007cb390e122cd2005c783001e008c00a88af0016009c02091d3009e00cc5d4808f09d24f7a020c027001e002c00a86050046130c3678037009e2e440198621003a2c6c5a08b8b17062b44a58870f11120b1c5418c4b14ca123ca5a90ab0afa155427b93eb045d00ce3b58413100611fc9ef40278016008c020801480170054011800f0016009c019805b0ef60ca40e4888880671fbc7f88761045a20c4b6f85bb205a11fc29096d2804f002c0078023002a009caf980150046003c013800b2a1a2d1c0308aeb17162e0c58282e327b1009e3028ff10ec212cc3ac8f09175205ec01d8cf3014a201463d8e5d031e15e2005c0230066008c013800b012a008c0078015004e013c01b8b1b16822e4456894b1111229f45418c5114ca36443df8676812b008c0438026809f1d842fc4027802a003c3028023076a009c0278aeb17162e0c56894b129bd013e1da80370ef62d1c0e8893f2d82320c1c896890466322c4db93f9007e08e40af85ff09b643dc8578738804f1d8425982ab03fa065a007c0150046003c0138783142e01063bd964503a259a409a8ebb18f60952005c327076a021c17c82f70c4201c40d881cb11da035c00581b2804f1e0c0078023002a130c367803716362d045c88b531116) (ReplayFast.packedGroup 6 0x2dec7928a871212103402e8655009a00641da82f906860d041548ab70dc605e447580d7170501363c18095003201346658329004a1fa43c8883f001600dc58d8b4116de2bac568888b0caa29f45418a8518a224145218a2d0b920df422c8feb1bbe40340db8b830ee6078c5968c250432131c26582bb0e9204d436c404d804a025400c800b006e01343c188ad1f520da458d8b4116de2dec575865517360cb4171964b1b5229ec5438df523ca2cb45de835d121211ac38385e1021e2e0c873910b072e0652026c783160a009404a80190fd2002c01b83b51362194c0268b1b16822dbc5758d9d065a36a455b805d22d2545c97a83910de204b43cc869a809b025400c87e91362194c1da80250f2220fc0058037115e2c6c5a08b6f16f62bac25186a70d520cb45cd8df51b52592c02c8a85150e11ac02e8b83145a24248b482f9014206dc5ad8f770be24b2c0b5817925ea0d6455b40258032025401b8025017e1fa409c805b0ee63b8428c952f2c9e3e3408c40258f062c6c0058b6f006e2d0400c8b7b110e2a145168a831486025405180bf160a049c5c18115019e0f2c1e883cf004a47dc026865302ce059436c8559195d0136098810d102620ac02686c103ae5632086c7e9025d009605f8b05079e0f445bd8887150a28b45418a4314fa28d45c187070f2220fc45786a30262194c34486870062098c09a8caf0ac2422448f8165139627c401281770fc6353c08641358aca138a098c7e9025e056440981d7009904565bd80950032028c0938b830e0e221c50b8339022a2adc35181310ed9033e1c98b4116f6221c5438909150a28b453e8c51146a2e0c05f8b05021e17c406781350ca623146d88ab706865af209acb7b0fd21e4441f88af2c9e149c28c8f771d421164b28965c819f2dec4438a8712122e0c2f880bf160a043c5418a4314fa31443f48791107e22bc3518135009a32bc0eb856102b205c40b281e103ca033a0acc7e92c9e0564097851913aa4f0a09ac393110e2a1c4848b831026147c09786890d0e23140188135052e10240bc8ab706860d9417b41358aca04d40b8c6ad09b1059e4438a85145a47dc329965302c905663f4964f025e14649e181590ca1059634486872cae04d648f888b14fa28d43839149122504c628c86870fd204bc32893c302b64082097d64f005a099a093c7e9104e1ed428c86432c9d048628c89b882331a2401840a380321e4404a883f001600dc4578b1b16822dbc5bd8aeb065a2e6c53e8a7b150e31445de890901462e0c05f9537160a17c40cd8df903ce043c067cf25019d043e0bb83990809033ea1f8f7716b502fe3f4824b076a26c41c886890d0e58fa051c09500321fa40058827132e43bc28f87b70a324324b2786890c7e191c15189b504a209ec12683ef05fa00fc81b9523025e059200cc0190f05021e3338fc68033033c051809500321fe40058037010e543458d8b4117162dbc4438655160a20fc53e8a83150a2a1c62889c51486252451689090b9617241be805d08b2377c5c18a6f05d60ba49ef964515a2520c05f8d9d0c6a3cbc03285050b8502fe568837d0caa0c0425186a50d4e104c49188ff156e23e44fa8179017e117c08640f1a8420192043c0cf003203c44458087142d03c60788b83014600dc5a0800b16de2c6c06780190caa29f462885cb00ba2a14516837d150e24245418a431716271445483690602021c1da96bd22d22b440d8834301ce2adca4186370c7223ac43186a705820f7c82040f181e2028a067c0a3012a00643fc800b006e033c58d8b4117162dbc5758b050caa2e6c1718a7d14de31445c189430b91033e5c58019019e2a145168a831486241453e89c518a2028c04a87f90e32002c01b88a916362d045b78aeb01e21954196842f170617246d4870f08b201748b883b5136227e48b481b1025a2b440db80e70d3618e429385070a0a086c79a40f1812a00643fc800b006e401c3ae893a819f02543fc888b29fe0c9c194940f2d2215244fc40a39716028c3878019170603c404a40a3a05a033c18080a3003202545a9810f17060464a868b05024e002c5b78b1b012a1fe450b8ad111162eb453e8a8314f62a1454382eb05d231445248a4319b228b448494830262048486585c082631ab435581310bde38c44758fb5072e46a2093c7f919a5046605180cf02320062090d6d11b160ffa08cc0950ff2021c4d88a170ca61a243438da90a8e00c2087c095003203c60459006819f028c58d8aeb173629f4628832d012a00643fc8aeb002a26c432986890d0e19142e5803100ba2252051c0371681022e0e58bfa803300643c14089a06e0bea00cc887006e2d040058b6f16f62e2c384809514fa2a0c5428a87146a31444e28905148628b448480191152195442b831d138e17242e58463008e2dbc58d837d0caa22a441f808923ee36c431a810f0db102260238b7b16de2c6c41f84a30d4e022c5c180f100ba2cb405091c301122b440b38179156e0d64306408b808e2dec58d883f0efe285c04580a182ee047c086840b080a27c414a891e811720fc044817900ca2ea4284892e81131c2437090530f9a1eac3914019803200dc5a0800b16de2dec5c587091636025408a80cf2a1a22ac04484d916f62e0c53e8c511e4a2a1451691f7150e242453d8cd91506290c51a88af25aa)) (q (ReplayFast.packedGroup 6 0x2de1008bfa8157222c054d44714f902960058b96809f0d340274059a0ce1d9c5ff8ac6809f084415a402591ca209c3b385a51cea444c53b82d3006226240c8878512e217f2000c00100171e0c005959f009d002e3c1800b009e34140058059009e009439780a509e90096005872f11b6009204dce351759016602c800b067e02a400588db013649f40da84fb0a9a1a6a054c00b077e236ca688f110949029602c800b11b60efc64c8c64811f062c1f4843880b3013c3c140518c2213fa027c00b009e2dbc028808f168201649bc80a900ba072c4d08bfa80b3013c5c880a515a2221c5418a4300a2002c1df8aeb00b202ac5c1951317163fbc47781d3171102ae02c808f009e02944438a7d1682014400583bf015601ac010902d0c4a02c463d88cf0ca623bc0e98fa281630d540c6807101c902ae0288059014a2b445758331011e013c5c8888714f6336453e8c5116822dbc55b801d205a2d4c7bc86291b26021447586ab2272123c0558b2d0ec216ac27e803b007a15b49e640ab910e2a0c4f189050b16004c61f884d08b20f0c5f2821e80b302945688aeb0662023c0278b91110e2a145168a7b177a2a0c521890514fa27146288b4100a21c645b7800b0caa26846fa845900b22e0c0f1951317165bbc7f58731036e19e4612821900d60b0c55b88eb0162017c05b830f263a1b8443f82e50b120c6202cc00b077e2dbc5a089a100ba221c5428a2d14f6336453e8c510e321cec02c827716a50296028800b077e4bf2047cf0700a3002c1df804f16de2e445bd805126f202a402e81b7011e2d0444389a1250229f45c58c51014a033c05587bf132a233a080d23b09d5033e19f80bf019d029600583bf2bce23bc08c408f801602a40db9379077e50bc03b928117162ee47f98e5f04f60a04922815280a32e445bd800b077e013c575811515a20cc44448a83120a02945a0808f00a22e0c055870703c61efc64088cf1086194c3438219036e1c7c20d4051811e013c0528b4116f62bac08a8ad10662222453d8cd9177a29f46288a3517222dbc005810100d62adc0288b8b0a8a4a043e580af08c640b45bd81b916822d4c7bc88eb2a320b9c8dd4051801604040358ab709861cec047804f014a2d045bd8aeb022a2b44198888914f633645de8a7d18a228d45c88b6f00a240b45828b531ef20b8c6c9808517be3c9447586ab22724214491909113ae06f42238e268203013c0528b4115d604545688331111229f45c88b6f00165974596852f0b1630fc55b81010ca64ba2047c04f014a2d045bd8aeb022a2b441988889150a28b45418a43120a299453e8c51146a29ec5c88b6f0016215c32a89a1063a2cb46fa82c900d6118c55b88eb00be46ec940808f170602aca5391c30fae1aa4875408f97162bac66c8ab719922d4c6288b4111d6017432a82c9177a2b445bd873b011e2c1445682e322120d7404388e127725092047c00b011e45a47b683e3040a3b32052c0a51ff5045600583bf009e045408c800b06a60efcace88ee82330d1c46787bf015504560058353009e2dbc0528b411342017468540a595d6013c5b780a5156e3eec4448a7b19b23324813410f8ec62662050cfb1132101460288689014104361598207261502fe05f80d79f6208aa067c33f017e3ec40a995af283902fe97a924504fe2ca205cc05d10c1029600583bf29a102865dc800b0ffe265c34389cd0061023e00583af1d0e002c5db8eb32d821d32028c00b075e267c7f9404f801627ac00583c1009e0294005404f817e02845c88b7b17161f040288b8329622bac5a0800b0172023c4548b0505c6013c5378b2d14fa1a147dd888c811f002c46e808f264102fe00583c100a238d45a98b7b170652c45c580a116822e443e09349165a002c46e83bf017222a405f937901520cfc02e81b71eca23cc60a8b05146628ec1ae8a47130e316460196bd05d6090c46840bf91522bac0358fbb111a29ec0228cd9152102e6005867d149501460058051014b10c40544051814a002c1e080a100d60144047950d160a2e2c5758b7b1f760b8c9ab40a580160f041df80a1014a4de4054833f00ba06dc05c8b4117162dec59687c10b4d02e659d8b75170a3d6c59340a580160f0405080510ca6023ca868b4117162c145758b7b2cba1c241b0408f8d26002c1e088dd0172023a028c00b07822374990937700a213d2051cb75170a1c2462387208143002c3468a4a812b14f429040878d523e4c36d405ba0ca46144e340598caa0b242e486a5131e44548f58087051901361b387c6808b1c3c0524037865a0f4c75588810ddd00969f183b5011e32ccaa4812d0361006647588e080171e0c026802500320254005803716362d045b78655008a285c19c8ccb156e2decb258887165a006c3c082b123262d4a022c025006e2d040058b6f0caa025400c87e9111629f453d8c5119b2172422c80450e62377c9ef877317062cb48d28426808b009401b8b4100162dbc32a8b1b111629f462885c9150a28b44e28a7b081a00643c8809516f65974792846300b22c14456835d00b618d431b86d90aa6142c0228f2080b722b432a888b14fa31442e484631e4a592c5428a2d06fa2a1c4848a7b081a20fc25186a7221602845c1870723ca0d14023892f13e209bc0324059806e002c0128b4116de2c6c4458a7d18a2) (ReplayFast.packedGroup 6 0x21ec23b84ff264e122439844a5867e1dcc9198bfa87df0cfc3b989408263502c09843b58ee60fbc1da40c3867e030c617449b805e437c28c938a878f0f1c564448990d2054a203c35509a90066052840700322e0c5a98b0516f62c6c383839b11120a4c53e8a8314f628d46398a4319b258a4a2b92931aca06fc2448b4106ba19cc61981cd1226295c10982a289132dec2038b83111229f451a870718e606fc5828b1b07363594a2b82932c5229ec66c8a83148600645a98ffb00aa30a43328a5b049a0d74109891308bf0bac4784407880e0292206c39d03b5101e5bd848916f62e0c58280190e0e222453e8a8314f628d46288c73148633640df8b53080e2d041ae82512c6a1254175891321ce30cc3af89e9046e20dc206850d093e112a203c01916a6222453e8a3514f633645418a4313c624146398707067e4b0c5c583af1ff6101c5c887d319121f840f24407867e3c445a988e50be605bc75a8ab7029e30a4203808f08bd101e0b78ab711ca20fc3678b5305b60b64568938f0136101c59643af91122dbc0e483ae892b19cc1cf889c80332dec00c848997062c14575870705c604d2239d1652a1e458200cc0a5003216c45a08b05163604b4149401996f600645c1440d8cbe45841ae805f0fc9006619f80190d9e16c4383888914fa29ec51a8c5118e606fc5a08b05081a1f4c5c8902d0186197c55b835d049a0bac3f244658be6239419f808f08c91036383888914fa28d4b1a835b0cbe1032232c7bf1de6117e9e18876881b222453e8a350e0e31cc0df8a7b06b60794750839f0706118c11b8912803302942d8888914fa29ec51a8c5118e62e0c5a0805316de2c145bd8329107e1c1c0df902d081a02a41ae80191be9115e22c8eec821b04346e6444da5862e2a223c65916dd10e60968b408713042c1f68388852b198c33289131e820a5208eca710c36047448a429592fa0a52090c7f1024110c635c842f8b323f3a17dc66905f50b0e3ed82c303ca09c478644278fb2161c1ad8535187d10862ae80f6861f3aac89342d583c629f453d836b049a2ef440d82d5061d08e6915823901ea23c220dc7db109209b40f242bd97660af411740c3818604c2209c4ab095e3ec4544440b8cb22cca203c49907e1100e5be8b4b15c62c9456488a3111903f607e838c82671d745ff941f12fe562c315803f096a15d4a0d86fb0e0621c4099880887ff0fb48d743f58b4a181425982ab28550fce280822c87e3345400981e120861d221f7c18b11ca169435f86050e050f6e43682ed17f50f3e24f85c12276052c61986b287130e245fd43c7964a325c55743c191ca1dcc2d287e7076a251c0c586bb05b2262438043bf91ca1adc9fe83bf0cfe20221dfc8e50d6e4ff44a382d913110ee647289711f6210e21dac7e7036905de413817685f70de417d9518875f3fec1d5ca7d18e60dcc74843a78e6a1d2c48a43458dba1e2204dc6110b4a1224aca834b2426064400e862f0aea3ad454d809a832b0f841c5409b91ca184490985a5091256541a58ef503224f0c00e885d2c1d008e413910f0f6a06547f080228003000404d404580020112019c001006508de00083448017002c000823686af00041ab43998002330a1cbc0010f0d0e4e000878e86ff002c34f432f80020cba077c00101dd06ee00081ba86fb0004305437b8002495a1bcc001085d0dd6005971c86cb000429543618002164a0c3c001030d0d76000835c86b700046e4434d80020dea18cc00106310d1e0009636867300044c04337800212f2194c00b2df90c960008d56863f00049ab431d8002419218dc00125c90c5e000939685af002c16b430b80024792184c0011aa50c160058b188303002c0c0430380165b1a17dc0011ee10b4600596fe859300046f24229800208a2162c00114e50afe005969c8577002cb5142b780023eba154c0011b350a9e0008984854b0004b5642a3800251c2150c0011ddd0a7600092b68537002c54e4297801626b214ac00105350a3e0008a8a851b000489f428580024ac213dc001254109de000929884df00048b8426980023b02133c0012091099600090a284c3000488642558016435a128c001130d093600089c684970004732424580161eca11cc0010c6d08ce00087a8845b000431a422b80161bca111c00b1569086e000837e841b00041bc42058016203a0fec00b100d07b600088b483d700043d141e780021e820f2c001116d076e00088bc83a7002c56741cd8fbe1b1a0a0c1410c1d072600087dd0cda37220dfc0010fbe22dc1388722836b23949e1887110e61674aef41b385ce0b94865416b8002244c69d897d0c81059630887670b4a05940b5938f05160a1443c8bff03160c6a0d1c0010fb2198c6e4419b932e576a0cac8711fc21ed20bdc7bf1de6209c3db87b502ee1d9c7f0968b0bb905de3db8a7710e60a9416e4173904e05c63db87670b4a056443a8b11269d05ae472876702ca16947e4938e80a31d9c2d2805082cf048c391962904e219d20b2c7670c220d2caca801d17fe14ecaef8e7482b316943b3887080b7000402d40538016014a09ccbfb1d0e096c13f945c826b00045d641319b560ac4010412f80020eaa096c65f2059049e0828eb5049502a60548886823349d475082732231045633481e881cb265c28f84bb1b022fea067c7672102))) (q (q (ReplayFast.packedGroup 6 0x2212048c01901220c744458a7d18a231cc69187bf0606222c53e8c73003205ec4b5431d812200642b4888b14fa31cc5828ee9012200642b4817b80da222c5828a7d18e608ac00c8b1b02f64a4a181d6cf1bbd0b7e7798281a9e22c120f5c7671ebe42020a9c075068622c4536409180321d9c0a98091111629f458281eb16de0adc5a041eb911629f45b78b7b15d62d041819350818f29f46398329030d02460f58281018e0242140c2e103d618a43b3833f1162085c00e853b0bcd027e3b3833f11623dfc43682cf095a027c44841eb8ece0cfc4588ba882a700643b3856902a601ac2d8888b14fa29ec6398a49177a2c1455b8b53050202141718bdf210a2dbc5bd83d9209a0b7c0c38ef3171619b40f287090e6a0db448a81eb0466157c5d942df911629ec5de931d03ae209c3ab848f22750a0600c8aeb02a715a43b38153072a304413485a10f7e3bcc41382de82a70b843b3833f116215a410b94e110da075414081528583223453e8a7b05820932189c2b10cf224f216ad44716750b065de8cd90e7d09ce1a081168473222463a828e8437120403a86190bc618cc20f921b253908660548b3a841b129c048411d893230a408e41ad87de01aa0d3cc7318a2197c1bc8c7f0fa2103208ec14f07e103d60548aa481934a4c182405b95f2010e0df83a480330294021801900b603d45c18b0516362e441cd8889034e0a4c0d18a7d14f62a1c57586650cbe31cc66c89091682400420b86d312262adc064891f0b6230a45a940f580b6010c00c8b83160a2c6c1cd80f515d654dc171956515a2332c5c5870f072e2d0424b8ab706f6409a07acb1b01ea237c5a040f5873620fc38c844315a24af41498a7d15062a1c32c86630cca31cc4828a4312122dbc94986d30bea2adc5968013019203d49008915118e1a3c5d940f5858209cc10f40d399e6328a02dc04300b62e0c5828b1b00a62e441cd86cf11120a4c53e8a8314f62a1c63989a91486336448492932002105c81687d916a604743cb8ffb168219ccabe894d12fa08dc0d688810e26083410d88f102923f6c1a78fc481870544380405b808600647fd805b17062c140618aeb2a6e0b8cab28ad119962e2c44682e32c5d030e58d839b16822e0c36780c317161c3c8168b53111629f45418a7b04d231cc5218cd9092a0d4450e83cf046d03261e8927281872c6c1cd8b41170620fc38c8791205a332c0618b5315a22cb44458269052637f45418a870a7219cc03d89051212480493d82c104e60f2c10c930f03ae034c55b40c38ee61f9c03ec08b0e65016e7fd8043160a2c6c19482928087029400c8b83160a01f40218b91111229f40d18c5118e6271480080c30f2203245a0865f2afa459424a89e9072a245c1578aeb05c60c7409a805b0e2603d411c855d28110abe925816980ba4582064c0c317062e4444484ef15a2032457582e30b620b545a940c9867e3c44257843681872e0c4448a7d149231cca948b8b29620794162870f06e204d2021c07d160a2e0c00c8719107e09f456880c91682197c0218aeb05c60e9c47280c316a622342c190bd1146204c5c582af1659030e5688aeb03c60b8c5a080c3165a00844468a7d14f642f46288bbd1716172498e87e708b21cdc03d81b701c6508455b40c395d60b8c1da90bd1715010e03e80c91682197c5c1801904fa2b4441f830106c61b3c061816916a62cb46308da9111a126422d8a7d150629ec48289e31486336418b8c290bd2378c358804307e23cfa064c01904fa2b4403e8b051706032457582e30b622d4c18985f502de2cb455b88a31b2d0c4e5a98b6f1112160c1858a7b0e7a499a064c4ab003101f65828b8300fa2e444448a7d150629ec6398a43177a336480080c915d60b8c7fd8b41092a0b24abe8915205a2d4c334826b9e520c4a0a5cc1125f9032603e8b91160a2e0c4448a7d18e6400453d8cd91506014c36780191ff62d0424a82c92afa245450e902d16a609ac26184991a96378c406814b09523ca43598c11019259a433c8cec84d7006403e8ffb1682014c5c88b05111229f4639849520020b2448b902d16a6273c5418a6518a21b3c13584a92a5252c442383bf8cde0312135c719182210dca73924b0396017499a80cb087a11ba03ecb051706006438c883f04fa2b442528aeb05c63fec1d3807d16a6223453e88a322ce2cb41e08b8a80fb2b440f182e3107e0fe41df8b2d004222345418a7b120a278c5218bbd17b64c741eb83d900f6038c55b807d2841038e0c983550c12038a03ec60700fa004c135898d1386158c2ac84d0874f2d040f182e316de0ca4ab2830906b60e7c1ce83a7240214dc6fa43a791122a0c52183a72bee5624a7244a580322e0c7fd8363205a12942f9848916a62cb421b888d0cf629ec930848c86c72d041948309072a0d8c92544af89061fc420f44a98cf600b424d85190076437c7e9403b80761ae4959865088ff0e541344137805a00ac0c883bd026d05a62f9833f04fa1dcc1f7801d02d200b41de887b27de11dc7d884a909f105a613e83ef003a1dcc2f988e5101210dc0b4894708fe0b4c27c900d107912ae19f8f1110121b5421b44a7867e3c448a3448991ca0cfc01681910cfe4fbc4b88fb081630cfc91980b1101210dc3988479288102463b983ef0c52007404883ef003a1dcc19f8c11086e) (ReplayFast.packedGroup 6 0x1efc144803900d60164012817a80730064012801500b21efc1ad865f168200e40484059802a1efc01284c300323fec02c81fd057e0674051806b111609a453e8a8314f60e546398a65177a33640f6812312061d4402986cf160a2d4c5688b8b17222d04575839d0cde19c417189150cd2189c15e40a383fa1d8405940599ff600543df8025003201643b090df0fe61fc408991e9111609a453e8a7b18e62ef40f680a301670cfc05940599ff600543df802500b201ac445826914fa29ec6398bbd03da048c051d02d160a0e745a98b9116822adc575866f0ce2021417189150cd242145d94059802a00643df833f0422222453e8c7303ca0e5402c902d14022fea02cc33f017e0bda00ac019016e01644458a7d18a231cc00a8b410cbe061c2e484592305005605b8019014601f45bd8b8b15d61c2400a40a380320cfc0678019004a02dc02c888b14fa31cc53d8a351de6061c147812300ce2c141ce80a316f62b445c58b41239a0bac18f40a396ea2cec5c280a3063e0d7417590e680cf1dbc10b405980b2009400c85691ff6019c0bd40b780b2006405b813b0302063c0e381f92306088622c919b168107e60128170838f009400c804f0ec21ccc0e58750831f00944458a7d18e600640ce8b912e3e0c0a0c0c13b016e016401280190ad205ee2d88171911229ec66c8bbd14fa31cc5828b5316f62e4455b8aeb1136068c04282e31b2617bc3329085061a4004848413b803204ec03ec76100f904ee02c8ffb004a222c53d8bbd1506299453e8c7318a202dc261813b0d9e40b45828b5316f62e445a08ab715d61f4c0cc90010cde40d406282e3122a0c3c3bc413b804a014a073cbfb038647ba05bc01900b20cfc0488097016e033e3b08925230502de012804f809e2e4204bc9971f6202dc39640918032019e19f85b1140218ca02cc025003201ac1aa834901ae00e402c80911de60a2403340918ec2460c7cc873280cf01ac00c835501ae0094779835b0ca610c40294059807a00640568025288a222c9e68a7d132e0b54027d71f051100e61aa80d709620d24049856929a237341ca83bb257e019c11c4025804a02442d28019009e033c0e380390f7e039c00e8367111609a453e83950276025c02c817a812f1d9c404809710f504ee012801901ce222c53d8bbd009e442c11040e780721efc067828901221694012804f019e00643b380390c3e039c12c8809114a1aec1ed40e78f7e0a2475a8071031e1efc33f8269072a060409d80e703f100e600c81c7019e00940488173111629f401c80590193377c22c822501f501666398ef3160a032431e4039804a05c400c8091004a071c0b9876700725bb412c40398122187c00c8059004a071c0b980cf0b4a1d9c12c8c871bbe3e24437803108b2072c5fd80390ca603ee4458a7d18a231cc2e495668073063c81b86fd00720b7443a8bff26a603ec06f82ef027500e601e80390c5d0a26112835a84b33bcc127d5f504d1071e0678025012200643b3824f0f7e0574102888b14fa31cc0e381ec840b169430f8b4706b2006c7e184ff0a960812127c0cf004a024400c960b02ba3bcc06e888b14fa31cc31e81c782f60626182865f23c505ee0128171911629ec5de804f205a088206ec5a50ece187c1ac801b1f2e272429d84ad02e240dc06e415d80da0062067c04f004a024400c8569019e05ec0ae8255031200741b3805108fa5a141024189830a0a2414592ec830b4e3c1e4803082bb00640488025009e033c0bd85691de601cc00e80510bb211fc12740738b4a1d9c0c2887517fe01cc31981c704b24bb2039c1890c224e3c1e486fd006205740398259872a07945498c911125061603a87672a7e0b74698863282f73fec0b988270b4a1d9c30884750fd642044368521280d033e00c8569004a013c067817a81331d9c04c417b9de62bac5bd8b0516362e2c171870906c105c65ff9415007d033e3b388270133380c319404f804a02442d280190ece054c0278099003a222c53e8c5118e6033c30b96ed190e025c167886d0062148c07f822503da1efc6ef84592c8503fe4c486bb01fd033e01280190122222c53e8c7305be013c0a98827019e08940f687bf02e1026600c8025012216943b3861f06860b3c45880390312408404c8e5501be1bf481b8653095a21bc7bf8ef306b5013e0a98611009e0074028853b0baa18442d287670c660804176928f0c9a1bf41668e6682b318442d2921321421c140c2862e82a707ec1a088b8809f15a43b3804f02a5027e3b396ed190e00c433f817a804b0064048809f00d623940b285a5111629f46288c73004a067400e809702b21efc0f68653044a05ee3b396ed190e00c40c8817b11ca059418e897117fe00fc169825882b31d9cb768c870062304443d819111ca05948c88ddf1f1211640e582f301f604ec3299642804b0064048809f00d623940b2888b14fa31cc012817b1de6061c1348653072a056400e834f044a0c721a7c76717fe464473a825505a60b64018803f0a962d8a18ec8e503161aec42541bd837a0e920accf8112f259ca012c8e502ca209c01281590f7e0c0e11281ec82f71d9c1fa416582ca1ec49ac409f8122006404f813391ca08440b282e1067e180c0998c870d91027e472821102ca027c7798269072a1d9c19f88b105c22bcc17b88911652)) (q (ReplayFast.packedGroup 6 0x33645de8a8314ca29f463980ff0e761e448168b91160a2b445a08aeb16a655f4171866f0cd20512065c0e32a52038c5c887d90fb6032a078c1ab01e1032e0af801500920064b05888914f62ef4542894914fa31cc62880cf0d9e03fc1fc902d160a2b445968b4115d62d4c24a82e30cd223f44ae817f01963f6455b40cb86aa032ca0c8bfa8197017403880cb08b24f7c7c6849b0061057e0248019111229f463980ff02ba025c0af816183ca0e5419f808b81160bda0afc0e32a51057653e8c7318a22d0409dd165072a0aba081cb27170a069c59d40ff81fe1efc0248407002a223453d8bbd14fa31cc7fd835b03ca19943318395020616c409d4145a7720442081c8bb29c103fe00a80490032101c4468a7d18e603fc0f283951ff60d6c331866514f62ef408185b1249604ee582839d08ce245455b8b5315d652246bc4103880e392c02e8077083e120c21b85b115a22cb455b838116a503fe02480cf003200540718e4b111a54a4203841f090603fc9c791f91ead03fe24184591506241420380ff18262e440db8ad1165a2adc61f88451e1903fe2418c1108f601dc2ef951f0062072ca7d82f7085a10ac68c40cf81c6014a059c8e5111629ec66c875d268603cc01096ed1312033c0598b5301fe20241de819101a2212c35195b681ff1d74398952f01fd038e071813b05120064024813b0eba038c3df82210e6102ce079875d0d6e12dc05980ff0ca2040c40440cfa05a033a09dc0e30032005402481158eba4d0c5fd411382c22242058c33f01e600843ae80b101ae33bc31240ff8eba1cc4b7688e512ea1aec0c580ff1cfe00c207dc88914fa3144184950f0ba103ce3ae8dba81c700640248087a08e30443ae804fadda00c403b8e3280930124043888914fa31cc14b80870092013c00a852e809f00540438049111229f451a8239072a006402785b129a2038c19f805b022e492ca1e940d2a3e0fa49b840e3810e05c2027c5c5010e012411c888914fa28d463983f9009e0e74779835b01c61b3c1c185350a89038e0298087960a021c0248ef3111229f463994f081b753144464087810e012400a888914fa28d405f40d191ca0d54074819305a60b644b88435007e057c35d80db091a01c45b540cf867e17cc24686bb0d7251e205fd65d1dd902ce47284b701a2168c2a0870103164642043c015010e0124779888914fa28d463981e5072a016c079408780320124a2980f280fb1da4227405ba85e016619f94e1249606dc02e805924da2c845628697155501665928aaf0d2e2b22027cef3030e07940918afd15f21c24b14805a809302cc02480590f2200544448a7d150629ec63989a919b22c1458d8b7b165a2d4c149839b25261f7c1ae804f0e16117424890290c62112a027c6650cc6244c22f829480930054024888914fa3144a5980588093013c024888914fa31cc02c807d17225c7c0f2839529a205c203ec049002a021c2df8019111229f4639833f1162549402e807517225c7c0f2839500fa0bda043c0151112016405f8019009e021c024805901b205c2043c7b11cf20f9c2298831005e144c3dc91d704ba3734139404f809216c402780588093016400a80cf00921fac6088eb500ee492c043404980b2005402480cf911a02fe53e8c51296501260248087802a006401280b307f201644448a7b150a2ef466c8949010e1b3c0b78b05165a2b445a98aeb156e0b8c6c98085029e004c3578c97210a0cd2043c889150a28b453d8cd9177a29f46398c9100b22dbc5bd8e910cb2128c12581c9160a2d4c57587df1b261b6c17180871e55012600c8015004a02cc05b80b3002a01644448a7d14f6324463989c519b22dbc748865909462dec5968b530fbe17b413383af0732012487f40b7867e3c4441388e502de17cc500958520f2549412e80312a3e145c3dc40b380b216c400a88d88147197c205407d836e2cb45688697156d016602c807d160a222453e8c7316362e44a2b8b7a81234d04051407d80b200544448a7b19b22ef453e8c73146a006481680910f7e07940f68123016e16fc05f80b3160a0e745c88b7b168259745a98aeb059201f205fc0b700b200544448a7d18e602443df81e5072a07b42e294d100a61b3c582839d07062e445968ad1084e2ada05bc059002a222453e8c7301221efc0f681e5024628d400c820f0f622e445bd8b412cba0b244d340a383da07940918aff15de2bc457c82c908d2269a048d02d00b200544448a7b19b22ef453e8c73146a006404b8ffb160a2e445bd8b412cba2d4c575900105921f4c24a807d8e420b8c08a405786aa18240c9805701c5016603e888914fa31cc02c902d0032057400a88270f6a1edc8318091055a1d6a048c019104e40b400a80e480fb00548168ffb02ba223453e8c5100fa1efc75a80912742044c00a888d14fa3144542894914f633645de8c73146a07945828b7b16822cb45688ab716a62bac1ce92af1a9e004c6c9814503d1024675a848915ed01f600a80191ff605744468a7d18a2209c3da87b70a324bd460882fd00ba59740654039904e2742012c8270f62274200ac019004a15a400a8039111629f4639822503da1efc8c1845901f500e600a888b14fa31cc01c80598f7e0a0201cc01900fa009600a824f004a5c8200ac019007215a402c80150f7e0a2201cc059002a) (ReplayFast.packedGroup 6 0x1c3c08782af072a0bd4243807b021a378c3e88243132624aa087c9f718a20c1c128410d8e1e126403d90971bc6435418d843d140a07840ee82eb0852239a047c1930be6239404793b329e60bd440993c3090e2e2c03d8ccf1c0a378a077c4990e021a8c6a58bd7140a11644e283f30a9d03962d98b8316a62dec5968b4129664fd415340e381aa02e4051816f032601bc4728015064e34340d6834b0d46194c5c18b0515a22d4c5bd8b410e0e238c07180e50a4e03bc1cf839d06ae244c5028237065e28cc8dc40ef8e0e076c0978a93151a28dc50389af06ba3f94750832f064903960c98c1106fe01c424382ff00f606dc2f692590e45038e00a832701ca0d2c329819311ca3434351861f035a17cc3df82d10fbe1f74071835728fe14fc50285e9091e05d442d87b481cb0d2c0c988e51a1a4ea404793b3007e486ca6e40e382de30449f7837f1f6201c492292f505fd0356037801501aa108a068c16f05a60b64060898901a259ec24640d580de028c00a8327017a03262f988e503264ea406087010cf6262460882d901d1030635c85fc80df00540378fbb00de09f405c806b17062c145758b5316f62cb417180ee80df09f416d80b90146005423280c101922c145a9806f016b0e4c5a0406f956e2e0c13e8b7b0e0e17cc367883f064e01bc78884530c22149c596849901aa57e466a8e09054a291422e86af05d60ba44f2899311ea378c4f980b50b22134206acb8309322adc13e8b7b05b61b3c41f8327102653cc75a8b8b103e208406a89df140a053c3168de281ab12643838a35049a1c8c31182e9036e10742f582348193030413e80a305b61194049816f17062dec59680d51681030613e80a305b6119406580c12cba28ba060c015064e028c9ac80c1087e2622060c0a305b609f423284890be6032400a83270181032e00a832703e503065bd8a2f110e116453e80c108990326244957e8173005405c84230172028c00a8131017902e60518015064e02e47dd860903260d7c35080c902c60fdc60885a3089241ea064c9450d4102e613e82db0146005419385b1026211941f380cb01922e0c5bd8b412cba2cb438387211476316405c80d58cbe391a05cc3e70196417c09885b109120354329867b0172383a06ac48905b60ee4abf85110ca25b0499f924b0822319a064c12519e5028e00a80a30846028c13e8b83160a2bac5bd82e30e0e0c2a051c0a301aa0324071820d110e29ec66c8b2d170610945b740e3910e29f45428a2d16de128c32c87950db22e0c5a98b7b0a661c1c1d540d5802a0c9c4438a7d1ff60ca41548b4081932dbc13e8301002a0c9c5c18b7b160a1c1c4438a7d14f628d46288c73209a06fc06481f3156e0ca45a094cb06ba23842e540c9841e0fe40568093067a2cb44d28d6b1229030675a80d4814700540518423014600547dd8b6f04fa028c035888714fa31cc056959b160a413451a8c7318a22e0c5bd832915d659745a08707037e09bc2e896350ee1028e41f8015014640b44438a7d017a02b40869447168102f655b833b15a1028e13e80a3110e29f46288c73205a2dec5b780bd165a215c5a040bd88a60f9c065827d0cb2061c06088291d61028e1f380cb04fa0b6c3c08413205a02f40518b6f019224040c340c981820322065cd27112103262cd882910e903063df83cc817b180422985a108fa0302024c06b1f7500ceb0587b101c5005600a80a4803323940b24015806602f44458a7d18e600545a095f522c900564458a7d18e600cc14080c9111629f46398033052e006400a8049017a03243df8033048a032cae8902d01ca2feca229137001a4f7c35d928f0909032e06580c9817a00cc087888b14fa31cc064818903d9032600c8049017a043c01987bf0191043e0248015017a045400c40ff845634cc24540e38876582c6f88497057e152c00f803108c20a2c49f40cf80ea38ca05ec033017a093a02bc76303a21e9403b8056817b02f401995d1006657d400a80bd009200643df960b11121b4c1808a8712122a0c4828a7d18e63fec019873b0bb614e43328b91160a2adc3ed891715a22cb458d896f00260b1c20b81ee819700cc00340bd809200643ae96ed208e00c403b80bd192607941ca8e32817b006402487bf11763e2202bc47f05f900ce07f888b14fa31cc01987bf03da08944448a85129229ec66c8bbd150624145328a7d002a038c07f80cf0066032c3df81ed0ca60064024814503ca043c010815f160a0e7409186cf07f22e2c5688b2d16822bacabe82c905c623f448a895d0d7a02f455b817103261adc30480570dfa5a94328415f81c62e420a2c03301961efc06786cf01fe038c02487f30fe240b44458a7d14f631cc5de8cd9172247a45828b4115d62adc5a9957d05c6364c33786690207287435940f18ec636ea065c7bf0092222453e8c7302c100ce07f80e3002a222453e815f01962d0432f835b160a00cc3c887c32a7a040c10c4033802a012400c960b111229f463984950cbe0d6c8b2827518a229ec4e28b910fb248ac4f4891715a22cb44998df522c23e8c22d8033113206dc07888f8819703fc4448a7b177a057c53e8c73019607b40f28123028a2c141ce8cd917162d04575867105c640b40b8c2fb16a502f60098e9f017a410c40b869c828b032c0af80e300920064b05888914f6)))) (q (q (q (ReplayFast.packedGroup 6 0x28d40f187071faa39441378493237500be016802e807700ec052405998a231cc239403b805600540848b41015a00ec10c80498cbe09dc5bd403b81260054084888714fa28d405f80930056005408488871506290c4f18a7d146a2d0401d902d00b22d4a01ec02b00a500ee1d4806913b900be184835b04ea00541b487dd08d203ea015c0a5002a00f4015883f06aa04241d480ad0092008401d819311ca09e407494b7086a00bc1f2820b01520342024c015007a20fc08483a907f202b41b4806b05c209e44438a7d146a31cc0379455024e0b440c38e350092028201ec0a5002a0ea41aa86a10212024c01dc03b110d00ae0528015007a04241aa83a900ce00844468a7d18a200ac0c988e501d252dc21a83e5041652cc068406f81522d02033c015007a0d5408483a907f201ac1f0924d05c209e40338e871d6a0be48a8944e80cf222453e8a3518e600541b48ef3030e38d41348049a986010eb148123008500f600a810906aa0ea404986a1014a222c01dca7d0057314457b40278cbe0cda00fc0a12582361200ac015003e285c00f80150ffa007c00a8a0d003e009c01582b1047a07eca1e94371d5a51843ad8455097500ae00f80d900560744b22829b00ba1cdc22c86ca80570364107802700de2c1200fc015003e02f400f80150056108a017d5e5158100b65728331159500ae052803b005600b4024801f002a0c9c01e80d7069200bc0c980670112057444340898cf61ae4288865080cf422c99f8486807b00ec0158049003e009c0178131160a2b445a98b411722221c53e8a8314f631446398a432afa00f409d84a8807b2e0ca4f8b8b207e1e5c38782a2805710dc01591e88077007c00a80bd003e00542118015064e019c01780270092035c01e80a516f62d045c887d3110e0e4c13b8a7d018200ec3298a35085e02fa01dc0970a3a02241ba82bb00762fea044c8310a3a2852033c02f0d9e012400f8027002a2c140338b530262108a033cb41110e29f45418a7b146a314463989e3148633640528b8315a22dec5c88495050632243838fe50fa6085461980c50785012600f8015017a0054193801f004e0124010802f03264ad2024d4d127420eec0c28052803f005400f8fbb00ce0124107809301e202940138b0516f62d04b2e8b910fa6221c050827714fa0e7c3388a35134d019e051801f814a032c024843b0112019c4438a7d18a228d40fd801f23aa39e4a1e8015064e023408b9381017e52cc28e84d2811b10ec3a780be8113032c024843b0602083c1fc8015015a024c19e89a5014a009c4438a7d18a231cc51a809116822cb45c88347255e400448a4049802a023c0528fbb004e005404780b1009202244438a7d150629ec6288c7314862ef466c8b83160a2bac5a98b41165a2e441a38de3255e55f48008915011a09aa044c027002a00bc05880b7064e02245a08b91171604b46f040898c1207440c9814b0fe21cdc2a1854908f21bf4044905f04ae128205bc0b1011e083c0138015160a3eec5a08093165a02944438a7d146a31cc24a80f9110e29f46398a3516fe2dc416484690fa6269c05040b1811e028e00a80d91f75023e05280a30196023cb348c1103a200bc00a83270162024c8f740b1804e221c0ae84a91019028e065808f03a2005419382b123dd02864438c7503c9023e1078027160a032c037cb41014a221c53e8c7318a228d453d834717062dec5c88c890e0e06640df835d287d01665c18b7b165a0a0c5c8402f80a6009e00a802f004e283201cc7692356037475a8204804f009c01784230029009e037802f004e005419380391f76239416d8769012605bc1af86a11822168c4d9961b17fe058c2464039802a00bc7dd802f00de009c079808f014a005419380d90c4a00e4779805916f500e616d876900723ad4038818d1a7e037c6688e72811f00bc024801480df00bc00a806f084501ee416859710e901be00a802f1f76009c07980932b3601b45bd82d100b32e2cb2e8bee806b07d478b402f804e005401783271786285a017c027002a0c9c03788e50be600d401780590eba5bb40998137006220242d48871091a20b40898bfe80b300bc0138015064e01bc01a9453014a2d4c05e82e101ae032441694b313ee27f466c8be1017e01641008d811c5a0c8202cc015064e035c41685f300b201ec84b85ed096a146c351857a80b3035c416819328a617cc4728321090e01c481b84b50ea63ad428d907909d900be0138015064e01bc01a9453003212ac0b78f11110e29f451a8c73005e3ad405b402f805e0b4402c839503c901be013801528a602945b780bd05c2221c53e8c5118e601bc0588af680df0c9c06b882d007a50bc6e683951822475c0f28c43208e14443de82d0806b028441684b9006900be0e9833b0445009e00a802f141a00bc00a8a17005e00543fe808f041e01bc41f8015064e02b429494731706221c53d8cd91506290c4f186cf16a62dec59684991bc61c1c6a58c332866009a037c015005e285c03780a4811f00bc00a82b10ff901be065802f110e29f46398b0516360ca44bb402f814a0054037842300de005405e80a30be6035403780b911ca005419380ad02de064c9d480e301ca04dc4048437005e149c5c18b0515a22d4c5968b410cbe03bc2a485a927be1cdc12e81b7011e0ae442d87991716) (ReplayFast.packedGroup 6 0x29ec66c8a35002a0da43378b7b16362e0c0208707191217c488c813480d3002c035802b00d201ce04b8b1b17062bac5a0822916a501a60358069004200544c5852700e600e43e187db00562d0432f8a170126221a039c0150042262c00b81212a5101ae0348021001600ac00a86d304362e7c03587c3011e100a035c00b002e00ac5658b7f15ca2d340668b2680d300843df800b002e00541ac849703a22d1cb4892ff0e6e017422c84792a5e221c81b8a7d150648e46288a430b9a2c72013c01b002a01a4039400b80160244013400b802a005c00d800b00d6009e01385b10056028c5cf843906b5028e013800b013b4f1c1ca80a0804f009c00587bf0b62005c015960b01222e7c4458a7d138a02b481682190fb61f643e18225013a0c22048c7172615009e05680150056005c00d800b00d640b42d882190fb21f0c0138b9f111229f44e28091061209d404ec0651681025e00b8b90812300ac5cf801b0d9e005c056865f0cc6199418288b316762b645608b9b0fb60b1c54388fd121225740a04027802a005c00587bf205a16c4056835903a24f1c5a3969125fe0e5410c87370f8611e4a9790372472009c59c406b80d60c4a005d02d0b62002c010802b1682197c0484093866e29f44e280648043005cb90400ba05a16c400d8609002e00541a182b100d64c2c7b4809d05660ffc0108ca301c2417c02e85ff0aee15bc5a0932d00150246506835a80e300ac5cf835a80df1efc0cd8d0280cb02b46d4811f0052245c4f7893311320192024ce9b0671006e0298017814a005400b8049005620fc056801b15a2285c596888900de02a45a086d30b622bac5a988a301222e0a037c01b002e3fec0378115170501be037802b002e012400d8a17111229ec66c8a8314862cb456880930d9e00544c5902d02422d4c5c58d4b1bc6520c347814c80df00ac00a80170092006c50b888914fa31cc5b7806f0eba5bb407f87bf1d2201c2037c01b165a00ac00b8049142e222453e8ad1107e02b45c1806f15d6228c5a98097288e427204bcb8300362cb401580170092285c4448ad100de024e57588a309b101be00a80170092262c3fd806f068600ac50b8b4106520cdc1ca8400812301d482392351c65023e10496230c6501c63f3880907660414038929d215d01be36b942e80930d64a39401b802e2d1c015801500362e7c10d883f015a01240558b40809300b43b98c872dda48d4018810500e24a74b08401b990e262a00bc0a5003600ac41f80ad002a01240378b9f111229f451a80172cba2d0477680a90059005e015801b009201bc5cf888914fa31cc51a8017002a01d430a808f0bc618cc22c903d08a2479c91c8eec811f194c9c7818707624504046c2530ae501be0248017003601bc46c8073802a01d430a8dcd285e4bd41438395246a4e3c2f1903d0a961eec77980a080df012400a8ffb110e29f451a802d017d012641f80ad009201bc00d802b011a2e7c02480170c3e20fc00a807500e6222453e8a8316f62b4458d8aeb170628d4639890514861c1c7f28daf1b9e01542b18a5b011e194c3458e232a72208c0db91c0811f01d41e485e32a721164782407380ea006c015808d002e00543b3808f271e45040b98ef300e5023e03a83c9246a54e497a8196811b012400b883f015a0054034806e80d70d0c9858f69013a0ffc06940699b9a50bc14383b30309012600d802b002a3fec0248b9f111629f46398ad116362d045758285005a019e5bd8a3517163bb438480af06f209bc8734049802a3fec00d802b205a01244438a7d150629ec51a8c5118e6290c66c8b7b15a22c6c5a08b5317060a140cc87071fca00a448d8c3313de260c016888714fa28d45bd8fe50e0e2a0c5218a49002a0da47798b8b1dda3614a4191310372019a00bc83f015a005c037801700d200ac1158015110e29f4639806b0047111c0f681870f7e008a035c01b00d201ac4438ad1165a2e0c57588a3204d01ae03a83431b9a29b40d781f6802f006c41f8ffb110e29f45418a8518a231cc4828a2d005602b45bd8ad11636285c00b4069803600ac41f80ad09862dec56888931636285c5b78a7d15062a140e48c5118e627144828a2d002e3fec2d8865916a6128c87180eb05e208b42a99052802f2dbc0e4832916820b5c1848285039a243c4f99649002d01263b3804880cf09241194049859e011e1f690208037029406c801b107e00e6056806e80370294015801501b2011c00d802d2cba283406d402f966a003c0b3402d805e2fea00dc047005a0d64015801b0f0200e47cb848f17f6070c11d81d716f628347288b82808f005401680d90a5200f64438a7d146a02fc01dc03b17f500be093802e8077070c2db402f84b62e4c91a87eb13c100b606c8b41015a221c53e8c5118e62dec19482d7068e1f7c13085cb0332245c023926a805702941aa801507520be402e81090056221c53e8c510dc900ae015801506662fea015c0a50056005408480ad005a08640248b40805b2dec015803b002a00f413c806b02122d044438a7d165a314451a92af08d231cc1fc801506d200bc339802d1de60a3c0338386805f09dc017402d98a228d4957846907f200541b4802d0fa602847cf8067837a269a016cc51146a4abc1fc801506d22b2c0168ae500ce2dfc4ee87bf014206f47cf406788d2)) (q (ReplayFast.packedGroup 6 0x2c310801506b60c243df83951d3a44f497a881080ab002c00d801500762ae42d885b500aa4f0c02c835b0f7e03b202cc01500f216d402a803f27863fec329865916de239404d85b3036a0eb488987ed06dd01561d481cf07ca076201dc3a9032a4bd4a7040219de6061c01084708053197c00a8369110e00ac19b8df514fa0e8c1d08c5118e627148b081ed0a6e00a447e89ef129e0a342208420803700ec71a8ef30036083c44380a114fa31cc0c38b410246010433883a100932dec6c29119061500f621c8186807700f400d820f001601544438a7d14f628d46288c73177a33640248ab716a61ff45a0834700b2197c338803b15d6021441c91c516365c8405083a1122e244c4b290a5044e3b5424f8b7080b3221c53e8c7300b100ee01d8014809300f400d8791107e2d04032800b110e29f45418a43138a31cc628801506d22c6c32f916122ca2e0c07a8285074217240f6805f0a6e0c64900802911fa001418b826113de253c07b856100910196016801480ab00f400d800b00aa1ff45a0888914fa31cc032902c80d30014285828c80cb197c02cd72103d901562f28791007a006c005883f205a0154a7f8a7d1506314463989c514862d0432f916503da09d4a23802b22c21724142805f0a6e48043f289172c96098438d84630352275c172834d0e8e2b8202ad02d00360d044438a7d18a231cc5a0915b22c101262858146808338d4779801506d2221c0508a7d146a31cc0c386730ce200da01ec00b003600e65a0835307f2039c015c88714fa31cc32f802b03d900de1d281bf16f500ae32f801506d2221c19b8df514fa09d429b8058804319943318723037e50fc0d282508037006c010820f00163fec58d802700c253fc1ad8a7d0cc6199451a8c73170607941d08b7b15d6245c38389651daa0932013c34103e50086b8f800b0042006c3fe40219ff6002c4448a7b177a33642d8801b1706008458d8aeb16a62adc6c980850d5e1ac4160913b05ca0b9c18840219ff622245418a4314f633642d8801b06022c6c53e8a3518e63bcc00a87910b8a083c005836916a62dec55b87df0fba1c1c02a8c29029e094452d804104260a740e6891702322ecc4e7846d093250ca00dc015002f0ea46f940119d06288a005c0a5006e006c367802b015a0084013800b007200f41c98b0915b20cb45cd835b034629f45418a7b150e19946398a6519b224240f28395074223f448a895d00222cd49e380171581004601b802b0042002c01e83931612009c56c832d06b6199401c81a3173629f463981e5074223f44ae891712de259448a8913150e242453d8cd91506299400d86cf015a004400bcd91058e38842ac8699081205f409f91a280232e6c53e8c7303ca0e8453d8bbd1506299451a832d1daa04d488b90ff24924bba005c027004200dc005801b0056005c00a807501b218545cf888906b629f4541865318e624142f181e50c6611641ca92ed019e06dc97a837707220e2c5ba94a5158a52640ad821f0012004442c403d804e008401b800b00562c2c56d8b2f065a00f2013c021006e009c05a403d8cbe0d6a010c049005600543df8097007a0084b058b9f111229f463989c500d200ac5cf80370fb61f643e18b41044a01948b2406980ea011e36b8e32807b1efc0248017002a011ca9497211656262a013c0d90da6009a01bc03d00363fec00586cf005602b40348b9f0b5e29f45418a7b150e31cc5328cd91212025c01b835b03ca048c03882c916362b445758b530742364416388fd122a3f044ae8699081205f4a7181430bd901c60918b09158214c41d08674806f025c01b801b1ff6005c015803d00d216bc53e8a87121231cc5cf801500921b3c05687bf0fb21f6c5a08b1b15a254a414282c70242066c47e9235027a042c4ae838d02fa382a035c29d124100de005801b005600f403485af14fa2a1c4848a7b19b22ef45418a6518e628d4024873b0d9e025c010823f00e207941648b7b16362b445758b530ce60e849118e2100ce244c7e080370f221a52034c0150092006c1a1804700d2262c5fd81cb28320804ae682f7289e0e140444069802a01240238343007a006c00586cf0056005c0378097047e2dec58d8ad1142e2d4c44982c714fa0f0c050866f18a231cc1328395263245aa01ec03d00920d64435820f001600ac0348097047e2dec58d8a0d15d62d4c443835b14fa2a0c53d86710ce6028413d866f146a29945de89a7122e4d7423182270cd101a6024835910d6008201ec049002a0d64435801b1ff600ac15a803c8093023c5a0804900d20e4a024c08f001600ac039804900d20d0c050839501150126047806b00d2002c00d86cf00562d4c5a0888714fa2a0c51a8c7314ca278c521809716f62c6c5c18ad105060122047c06b00d2006c015801500ea185404786d3173e0d6c32980cf0bc6120c91a408f8036185403a806b00d200ac00b802700e22e7c32988890bc629f4541845918e624140f2839525da06dc1bb8b7516e2529456f90f9158901ae04780d9001600ac035809716a62d0458d82291705023e034809c80d7025c00d80d9041e01a400586cf00562d4c5a08887014229f45418a3518a229944f18a43223601ac5bd8b1b17060a0c74d83a107fa0314428406b8056002c5a9888714fa31cc16480690142314488d8a871212) (ReplayFast.packedGroup 6 0xcfca7083e119564bd41c740118012000439d800b002a0da43c885b11ff6005c008801b157222241ad8ad116f62adc5a98b9115d629f45418a7b0cca198c6398a65120a2ef466c80a10cde053c00e83a503d20fe41b3801e803b09c43bb841a803700542d8800b0c66096c1008a0104fe13c4177812a802f3fec00a85b10012002c1078011002e009ca7f806114fa2a0c53d835b146a31cc5328bbd19b2199433181e517222c6c1d08b7b156e2d4c575866f029e4d72008d72100130044015888714fa31cc0c38225002200ac4438a7d146a02fc81680111de6002c000802b110e29f451a8c73030e028400d86cf005e19c4091801506d2002401180250742244c310801d15a22dec5a98b8b1dda019c18f926d08b206944a891c70096103a00dc0110056006a011c0110056221c53e8c73030e3bcc0508a35041e0ca4367802f0ce2048c01183a116f62e2c3848048805700447798009001600541b480350c4222241ad8a7d146a31cc0f281231ff6198c015802507422b445bd8ab7165a2e2c776926d08ba0c7c0dc91bb1fbe3f42012cabd161e0094589402b80560044004800b006a18844448a7d146a0074000845700a100d60088ef3001200047fd802b00fa1da400580150556054c30885a500c253fc23a835b14fa194c63980990c66079441681c303ea0e540ac852505fa2d944298077006217642a7402b9ff60044779888714fa31cc7488b6e8047002458d40118f2200440148064803319941d183088023005400088270dba00240058ffb00220074310888914fa31cc00c802300560d9c045800b06ce00543da92f110aa0754a8f8517246d00ae2d88633078a3602011c8270c2218cc29d89fa80333fec00a822b00460054005876703d605dc1b3808a802301b40004009802a0da41fc8009110e29f451a8c7300223bcc0c380a10246006401a802b0cc62cd459c8025158100d600580090022006400e80011de602844438a7d18e6061c0918653146a2a0c48283f9002a0da401a86cf12e600bc33883a504da09c41a7838715562b147868b20806b0024008801b818e221a00cc0011de602844438a7d18e6061c091801507520fe41b4876906a62d0401a802b0ce20e9413196110216227c5ff875304be1d5425a8ca32255004600480150f2200a40164009802a0ea41fc800106d2006c7798011006e00642d88887014229f451a8c7300b6061c0918ffb0cc60e94131804100ba0bf417c874d25ea23941d481b111da44ac5ff800907c6105412a824080833bcc050801506d2221c53e8a3518e6061c0918663074a09c4020926d16f500de000801b00223bcc1fc801506d2221c0508a7d146a31cc0c38123006e3fea020c00b155e2d2c5718085078d00ee0858767277614546b084ad113d00de748866315a22dec5b38025815e0e92008c0150752002c3b4845305b61ec403d81551eda2394008838c803700541d480010016209c36e801b00762ae44448a7d18e600943df87eb1d6a1e4c03b874d1ff63a1c4fd8e9108320eb45b740258dba041c9788f6d0e9a01dc1a2401b88660092001cad117062e44af18b8a80030154779801b0016010400080030afe0a22001c0370081000602080551c6a3bcc00d800b002a0da42e280710c422dec021888d06b609a46c28a7d1506198c3328395074206dc51a8a491486245c17e8721139e01745688b83156e2e2c0dc948302d60004001804b192e11b2038c04107f200de02a8e351de600541b48887014229f451a8c73030e198c33280368083015471a8ef30036002c7fd80410c42010c446835b01420e845418a7b150a048c5218cd9129240b45a08ad117062adc5178b8b16a619c4a4185c7186624548df8bb2808301547fd83f900822d02021c01b00161884587888d14fa28d46398e351de600541b4835b00860282031c123074901563c880630052018c0058055156e006c03886211636222453e8a8314f62a1c51a8a6519b224242d88b53029e2b445bd8b832e422e441638fe51b22068c79490a7122901c6031800b00aa2adc00a801b06d20fe401d8ab915d6222453d8bbd19b216c45a98b91029e2b445c1836b03c60f7410140638016015455b801b205a2d4c4438a7d150628d46288c7314ca278c7fd8b41068e018c3108b1b000e1b3c5688b7b17065c845c88fe5233e0efc710406380aa006c4438a7d18a231cc7fd8b41068e28d400a836907f22b445bd8b832e423f940cc83a503c9015602a807100ca002c00d8b4115a22dec5c18ab7017a2d4c32f8c611b522224383846b08c6018c02f8a7d150629ec8dd8a35120a290c66c87232382053c61481cd176501c602a80598f2240b4014c0291681015641f80150016006c00e80550c4222245418a7b120a278c5218cd90b623fec5c180710d9e02241b380590ca601d4039808b8fd61e4a044c01500aa16c400d8ffb107e002c310888914f62e0c03886cf19b22a0c52189e3120a0074044835b06121efc1ca807500e602349c74089802a01542d8801b1ff620fc0058621111229ec5c180710d9e33645418a4313c6241400e865300ea18442d2863300e6096c3f58eb5246a1cac195885f0e0901d60058ad1156e2d4c08e8b2c80e718442d2863325e24f0c0ab897a80e3006c005862111122a14516844706b60a645bd8b6f0e0e1f741b940598036))) (q (q (ReplayFast.packedGroup 6 0x2adc5758b91001e2d4c042800d058217bc8e2814f11020b94173849f21962fa440e8744801f000c4448a7d18e63144000800b205a003c2d880231681003e0028b91002a0004001902d03462bac5c188891506241453e8c7318a20da41fc8e8515a216c40f18b4106fa11ca006cbfb2c46096c10481f1001a3a1491a913c801b1fc44f04003800a22245418a6514fa31cc6288003002200345a98347101a54a40298b912962130c859866f0d9e106c062400d8006002c008888914fa31440028a87121229ec66c8a8314ca27146398001002a0da43c8800d17062adc5a98b9116364b8c164827b122624544a689e9001e197c8b08c290b92046c146400f80162adc0008015024248d4b348ad1058e003c1e583eb07da102401f816d13763ca43df8110801f48d40074011800600144448a7b19b22a0c5328a7d149231cc005801116822d4c5c18ab72a522e2c5c894b106b60b1442482a11ff6106c3328291029e218a008c003000a222453d8cd91506290c5328001001600340038b1b17062adc5a08b5317221b3c7fd8c29029e09ec00c81a323da244c48a8917123e3ca485c8797045e23e403f8de2801f0e341c581052c7d003600a8e85001d000e00288891506299453e8c730002002484e85c5001a2c6ca948003006a0792006c00b002a0ea4742833f249a492c98b81008013002c00a85b1001a1fc45d49235262e588c18a8e86800b22245438909150a2524000800b00120014013801117062adc5c58b5316362bac01480448023009c008800b000a22240048a8712122a144a48a7b19b22a0c521800117062adc5c58b5316364b8c60e80370056053c0174037a906231c5688035872a59a2017c01500162adc000816d010605248df840520ea44e46f1805d072a1ab42478b2d2c8a4a7417e8b6f0ee616940d8817508ee227a013c00119961e44008800b000a222453e8c510b8a002441f8a7b19b22a0c52189e3120a00545c18ab716364b8c01386cf005a01d432f8773048e1722013c00b156e2224543890914fa3144000871916de0ca4a65817906b614dc1b29200800b00440048889150e242454289491506290c53e8a490002002c0138b83156e2e2c58d870f25c60014575823104de00a4015881f18963a342ad849d1e9a079a015c91f17660d441ad82690ce222fa014c00b02da0f54040802908090016008888914fa002400080271636002c55b92e317162e0c2f28a8314862714628801506d20c04816865f22c20d6c154916700be0d44aff8341125a274c5688005034a0c5c0d49421069900a61ca805d127d009e00a87e70019008e8b2839502d224fa008cb41213a00444448a7b19b22ef45418a430002002c00a802100462d4c5c18ab715a22e2c575948303c6241cafb81830365008e18080150002008484e8011001220fc4448a831486278c482800b17062adc5688b8b16a62c6c60e802316de17d4596849905960fc2011c8891506290c60e9483150e242400a836902f21d2c1b28023002612640dd82cb1241008e01186ad07be01aa011ca85145a32441258d86804307443ba8cd3076e202403b953880232d0484e80010fce332c004883f111229ec66c8a831486278c482948d16363fec5c180110d9e01d2008c7e7291a002c55b8b6f16a62cb40bc8d8e801b40b45d48729001a4f7c04a92388013222453d8cd9177a000400a8e85002217140108009004600945c18ad117162d4c57581e303060112012c0150752002c362924a804720fc1fc8011003a40b2010c011002a0fe441f802d003b222453e8c7318a200541b4865f22ca02a41ad85c9206a14dc9df401180020054742883f111229ec66c8a831486278c4828b41001242747fd8011003a2dbc2fa80751705007653d8cd909465ba45a94011800212ac5a0400f802a01e41d4800b29c20cfc1f09455040e469c191400980162ada000c0a50022221c53e8c730042061c112800b000200444438a7d18e600840c38009051e0e5400780150046013400883f9168200244438a7d004231cc0c3828f024628d400a83690039008e81680150ca6002c00b824517f60804029819f234e192c0a88e6700461bfca2e856d09c1008e12280c2804300443c88029001e002c0088009002a00840118367004a02841ca8bfb0bae0be2012c00900020054037810b0f7e26e45fd8519246a2e4a011c0150002008c05083950271008e00a8001071201ba010c0150002007e1d48bfb04b62e4c743864f09a63db200bc0150752002c19f85ac801f00444438a7d18e628d453d820f004a061c00b80210cbe003a00bc00b000200444438a7d18e60024012828f030e048c00f8017004629ec5bd8ef300c2083c542894919b22ef45418a65146a0ca4367802f0ce2269c2e38ab716a62e445758b1b237e19bc1d0935c804b00443c88029002a00045fd81c3137d008e0fd801500160d04a1b943d07da4dc4469401f8016004401c401d8ce20e941388b7b24da2e2a00bc011110e29f4639803d00b20046004800b002a0da40088ef31ff6005c2d8801f07f2007455c888906b608e45bd8b8b14fa19943318709074a28d463981be803f16c400b8ffb00223bcc004800b002a0da4310888906b608e453e8a8314f619943318a3514ca336401283a1122a2b4455b8b5317162e446c8814f0c4d007600580150752) (ReplayFast.packedGroup 5 0x3e4448a83120a29f4639800b002a0da45898aa3157a2c1c0078b14801315a400580150eba008482380092dda48d4018807705fa06dc55b8ad1165a50840eb936d0eb22ffc73080fc801b001c002888914fa31cc1fc800d0022005c5c592691681005e00e8b3a802300341fc8007107e00745a0400d8006005400080f107f2001c002800b11122a0c4828a7d18e60da42b48ab717162b44596800d1722003e0d18ea51bb60b0c031400d802a0ea43ae9047009d001e002800b11122a144a48001150e242453d8cd91506299453e8c73205a001c55b8b8b16a62c6c7fd8b41050a00345c895291d4a1df43378395005605b40a491bf08120174163893f2c8a2b42006c0071636222453e8c731ff62d041428003000200548168b53000a2e2c0058ab7150a2524543890914f633645de8a490eba003415b8aeb005256dc0429139238a4a6c359908507a6287c50e8881044e4aac1a88445053e079a006c75d17f6072c10093431afe302401d8755076639841c64009801600543ae8021208e5bb41b39235006201dc17c40078006000400a902d000a002c4448a83120a299453e8c7318a20da41fc80f1002e2adc5c58b5315a22bac042800916820d1c89c848f000e2e4475282c9074a405c161837d1026267459640079682002c3ae82b7000e2dba004c003000203c456880051716002c55b88891506241453e8c730b8a15a40438b2d00a62e4416184270d9e3a941c18dda800f027c05940058016222454289490002000c53e89c518e6314400a83690f22001455b800700122c6c00c800d1682197c8b2839322c217241d087bf038a017c22c89130632460c4a689e908ce01a2006c00516a6002c55b80150ad2006c0088b2d15d62b4400980850176017449f80470fe248d2004c0070002000c002800b156e00544448a7b19b22ef453e8c7306d20fe400b80091722068c0068b4122ca0e4c2de93be801b00145a9800b156e005400b8aeb010a56dc0788ad10ad2003c59683cb2106080c5ef81df044e374a003c001000600145a9800b156e22245428949150e242453d8cd914fa31cc00a800d005a3fec00f8b1b000e2e445a08aeb2b6e09ec01486cf050a0b240428913238a040a00fcbfb0402588a008c0570f7e582a007c3a91929003600f8014801303c4053875d0fce209c156900d13ba1ed43ab8eb917560fea002c01500162ea42d8800913824c5cb11825b03fe0d9c0e7803f07523b4c5c981292539000e001800511122a0c5218a6514fa2924639801506d22e0ca948b8b172252c41ad81e517920b14150841b2c41000e0018005111229ec66c8a831486000400580151706)) (q (ReplayFast.packedGroup 2 0x182002c0030002002c00a8e850179000e4448a7d18e60014003800900062e2c5a092691721000e0048007111200040018a7d18a22d0432f835b0b921efc4a14009801a001c002800b111200040018a83120a1c642b480090066003c00c8ab715a22e4459682c719ae068c13d8013043a068448b89650381) (ReplayFast.packedGroup 1 0x3c180a5000a000c000800b0ffa002c00a8e85004a2ae2002c003064e002c002862103e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  intro h44 h52 h58 h59 h63 h64 h90 h105 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,Z3715,Z939,Z939⟩,Z1604,Z2251⟩,⟨⟨Z480,(R u57 Z2927 57),Z480,Z480⟩,⟨(R u70 Z1095 70),Z3861,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1733,Z2360⟩,⟨⟨Z612,Z3331,Z612,Z612⟩,⟨Z1322,Z4087,Z1322,Z1322⟩,Z1852,Z2485⟩,⟨⟨Z766,Z3521,Z766,Z766⟩,⟨Z1454,Z4156,Z1454,Z1454⟩,Z2017,Z2692⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2819,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z978,Z3756,Z978,Z978⟩,Z1625,Z2268⟩,⟨⟨Z516,(R Z3104 u122 122),Z516,Z516⟩,⟨(R u7 Z1130 7),Z4018,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,Z2381⟩,⟨⟨(R u6 Z651 6),Z3384,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4106,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1900 u69 69),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3578,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1496,Z2049,Z2721⟩⟩,⟨⟨⟨Z368,Z2862,Z368,Z368⟩,⟨Z1004,Z3787,Z1004,Z1004⟩,(R u1 Z1647 1),Z2306⟩,⟨⟨Z554,Z3198,Z554,Z554⟩,⟨Z1174,Z4037,Z1174,Z1174⟩,(R Z1798 u67 67),Z2419⟩,⟨⟨(R u7 Z694 7),Z3432,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u90 Z1403 90),(R (R Z4122 u63 63) u127 127),(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u70 Z1941 70),Z2613⟩,⟨⟨(R (R Z870 u2 2) u26 26),Z3618,(R (R Z870 u2 2) u26 26),(R (R Z870 u2 2) u26 26)⟩,Z1522,(R u121 (R u105 Z2109 105) 121),Z2754⟩⟩,⟨⟨⟨Z428,Z2897,Z428,Z428⟩,⟨(R Z1054 u69 69),Z3827,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1699,Z2336⟩,⟨⟨Z577,Z3308,Z577,Z577⟩,⟨(R Z1213 u72 72),Z4071,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1833,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3488,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1419,(R (R Z4139 u63 63) u127 127),Z1419,Z1419⟩,(R u7 Z1976 7),Z2676⟩,⟨⟨Z905,Z3654,Z905,Z905⟩,Z1561,Z2161,Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z948 u67 67),Z3721,(R Z948 u67 67),(R Z948 u67 67)⟩,(R Z1612 u64 64),Z2256⟩,⟨⟨Z487,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z487,Z487⟩,⟨(R u70 Z1102 70),Z3866,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1743 u66 66),Z2365⟩,⟨⟨Z619,Z3339,Z619,Z619⟩,⟨Z1339,Z4091,Z1339,Z1339⟩,(R Z1874 u5 5),(R u57 Z2493 57)⟩,⟨⟨Z772,Z3534,Z772,Z772⟩,⟨Z1468,Z4160,Z1468,Z1468⟩,Z2025,Z2696⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2835,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z986,Z3760,Z986,Z986⟩,Z1629,Z2272⟩,⟨⟨(R Z524 u67 67),(R u57 Z3122 57),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1144 71),Z4024,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,Z2386⟩,⟨⟨(R u70 Z664 70),Z3390,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,Z4110,Z1380,Z1380⟩,(R u6 Z1912 6),Z2579⟩,⟨⟨(R u1 Z806 1),Z3591,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u90 Z1508 90),(R Z2060 u72 72),Z2725⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z2881 u52 52) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1025 u5 5),Z3803,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1659 1),(R u105 Z2313 105)⟩,⟨⟨Z559,(R (R Z3205 u122 122) u125 125),Z559,Z559⟩,⟨(R Z1184 u8 8),Z4043,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1806,(R Z2432 u127 127)⟩,⟨⟨(R u7 Z703 7),Z3437,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1407,Z4126,Z1407,Z1407⟩,(R u70 Z1949 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z878,Z3627,Z878,Z878⟩,Z1531,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2758⟩⟩,⟨⟨⟨(R u90 Z450 90),Z2901,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u6 Z1067 6),Z3831,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1707,Z2341⟩,⟨⟨Z581,(R Z3312 u127 127),Z581,Z581⟩,⟨(R u57 Z1234 57),Z4075,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1837,Z2468⟩,⟨⟨Z742,Z3496,Z742,Z742⟩,⟨Z1428,Z4143,Z1428,Z1428⟩,(R u71 Z1991 71),Z2680⟩,⟨⟨Z916,Z3661,Z916,Z916⟩,Z1566,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2781⟩⟩⟩,⟨⟨⟨⟨Z141,Z2805,Z141,Z141⟩,⟨Z952,Z3735,Z952,Z952⟩,Z1616,Z2260⟩,⟨⟨(R Z500 u3 3),Z3095,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1113 7),Z3875,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,Z2369⟩,⟨⟨(R Z628 u69 69),Z3353,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1347 u59 59),Z4096,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨Z781,Z3550,Z781,Z781⟩,⟨(R (R Z1479 u89 89) u125 125),(R (R Z4164 u63 63) u127 127),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2035 u8 8),Z2700⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2844,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z994,Z3764,Z994,Z994⟩,Z1634,Z2278⟩,⟨⟨Z529,Z3166,Z529,Z529⟩,⟨(R u71 Z1152 71),Z4028,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,Z2395⟩,⟨⟨(R u70 Z673 70),Z3413,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1384,Z4114,Z1384,Z1384⟩,(R u6 Z1920 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3602,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u90 Z1512 90),(R u121 (R u105 Z2093 105) 121),Z2736⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z2885 u52 52) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z3816,Z1037,Z1037⟩,(R u105 (R u65 Z1675 65) 105),(R Z2326 u125 125)⟩,⟨⟨Z566,(R Z3210 u122 122),Z566,Z566⟩,⟨Z1196,(R (R Z4047 u63 63) u127 127),Z1196,Z1196⟩,(R (R Z1824 u44 44) u52 52),Z2437⟩,⟨⟨(R u71 Z714 71),Z3456,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1411,Z4130,Z1411,Z1411⟩,Z1958,Z2639⟩,⟨⟨(R u90 Z886 90),Z3641,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1537,(R (R Z2143 u44 44) u58 58),Z2762⟩⟩,⟨⟨⟨(R u90 Z459 90),Z2906,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u6 Z1074 6),Z3837,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1718 u2 2),Z2346⟩,⟨⟨Z590,Z3317,Z590,Z590⟩,⟨(R u90 Z1307 90),Z4079,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1842,Z2474⟩,⟨⟨Z749,Z3508,Z749,Z749⟩,⟨Z1433,Z4147,Z1433,Z1433⟩,(R u71 Z1999 71),Z2684⟩,⟨⟨Z925,Z3689,Z925,Z925⟩,(R Z1583 u127 127),(R (R Z2195 u44 44) u59 59),Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2810,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z973 u52 52),Z3746,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1620,Z2264⟩,⟨⟨Z506,(R (R Z3099 u122 122) u123 123),Z506,Z506⟩,⟨(R u7 Z1122 7),Z3879,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,Z2376⟩,⟨⟨(R u6 Z644 6),Z3376,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1356,Z4100,Z1356,Z1356⟩,Z1886,Z2541⟩,⟨⟨(R Z789 u72 72),Z3572,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1484,Z2042,Z2706⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2856 u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3780,Z1000,Z1000⟩,Z1638,(R Z2301 u41 41)⟩,⟨⟨(R Z550 u44 44),(R (R Z3181 u58 58) u64 64),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1163,Z4033,Z1163,Z1163⟩,Z1789,Z2410⟩,⟨⟨(R u70 Z679 70),Z3422,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1394,Z4118,Z1394,Z1394⟩,(R u6 Z1925 6),(R Z2593 u122 122)⟩,⟨⟨Z849,Z3614,Z849,Z849⟩,Z1517,(R u121 (R u105 Z2102 105) 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z2891,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1045,Z3823,Z1045,Z1045⟩,Z1693,Z2332⟩,⟨⟨Z572,Z3304,Z572,Z572⟩,⟨Z1204,Z4066,Z1204,Z1204⟩,Z1828,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3470,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u90 Z1415 90),Z4135,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u7 Z1968 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z899,Z3649,Z899,Z899⟩,Z1546,(R u105 Z2152 105),Z2767⟩⟩,⟨⟨⟨(R Z469 u66 66),Z2910,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1086 70),Z3854,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1725,Z2356⟩,⟨⟨(R Z602 u5 5),Z3321,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4083,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,Z1848,Z2480⟩,⟨⟨Z758,Z3514,Z758,Z758⟩,⟨Z1450,Z4151,Z1450,Z1450⟩,(R u71 Z2004 71),Z2688⟩,⟨⟨Z931,Z3708,Z931,Z931⟩,Z1587,Z2201,Z2790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2796,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z3716,Z942,Z942⟩,(R Z1609 u64 64),Z2252⟩,⟨⟨Z481,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z481,Z481⟩,⟨(R u70 Z1097 70),Z3862,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,Z2361⟩,⟨⟨Z613,Z3333,Z613,Z613⟩,⟨Z1330,Z4088,Z1330,Z1330⟩,Z1860,Z2486⟩,⟨⟨Z768,Z3524,Z768,Z768⟩,⟨Z1456,(R (R Z4157 u63 63) u127 127),Z1456,Z1456⟩,Z2019,Z2693⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2830 u63 63),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3757,Z981,Z981⟩,Z1626,Z2269⟩,⟨⟨Z519,(R u57 Z3110 57),Z519,Z519⟩,⟨Z1132,Z4019,Z1132,Z1132⟩,(R Z1768 u3 3),Z2382⟩,⟨⟨(R u6 Z653 6),Z3385,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1373 u123 123),Z4107,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1901 u69 69),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3579,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1497,Z2051,Z2722⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2863,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1013,Z3789,Z1013,Z1013⟩,(R u1 Z1650 1),(R u105 Z2307 105)⟩,⟨⟨Z555,Z3199,Z555,Z555⟩,⟨Z1176,Z4038,Z1176,Z1176⟩,Z1799,Z2421⟩,⟨⟨(R u7 Z695 7),Z3433,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u90 Z1404 90),Z4123,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u70 Z1944 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u90 Z873 90),Z3619,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1523,(R u105 Z2112 105),Z2755⟩⟩,⟨⟨⟨Z434,Z2898,Z434,Z434⟩,⟨Z1057,Z3828,Z1057,Z1057⟩,Z1701,Z2337⟩,⟨⟨Z578,Z3309,Z578,Z578⟩,⟨(R u57 Z1229 57),Z4072,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1834,Z2464⟩,⟨⟨(R u71 Z732 71),Z3489,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1420,Z4140,Z1420,Z1420⟩,(R u7 Z1977 7),Z2677⟩,⟨⟨Z907,Z3656,Z907,Z907⟩,Z1562,(R Z2169 u122 122),Z2777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2802,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z949 u67 67),Z3722,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1613 u64 64),Z2257⟩,⟨⟨Z490,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z490,Z490⟩,⟨(R u70 Z1103 70),Z3868,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1744 u66 66),Z2366⟩,⟨⟨Z622,Z3341,Z622,Z622⟩,⟨(R Z1344 u59 59),Z4092,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1875 u5 5),(R u57 Z2496 57)⟩,⟨⟨Z775,Z3539,Z775,Z775⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R Z4161 u63 63) u127 127),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2028,Z2697⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2836,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,Z3761,Z987,Z987⟩,Z1630,Z2273⟩,⟨⟨(R Z526 u67 67),(R u57 Z3123 57),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,Z2387⟩,⟨⟨(R u70 Z667 70),Z3401,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1381,Z4111,Z1381,Z1381⟩,(R u6 Z1914 6),Z2580⟩,⟨⟨(R u1 Z808 1),Z3593,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1509,(R Z2061 u72 72),Z2726⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z2882 u52 52),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1027 u5 5),Z3805,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1661 u41 41),(R u105 Z2315 105)⟩,⟨⟨Z560,(R (R Z3206 u122 122) u125 125),Z560,Z560⟩,⟨(R Z1187 u8 8),Z4044,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1812,(R Z2433 u127 127)⟩,⟨⟨(R u7 Z704 7),Z3439,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1408,Z4127,Z1408,Z1408⟩,(R u70 Z1950 70),Z2626⟩,⟨⟨(R u90 Z880 90),Z3629,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1534,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2759⟩⟩,⟨⟨⟨(R u90 Z453 90),Z2902,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u6 Z1069 6),Z3832,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,Z2342⟩,⟨⟨Z583,(R Z3313 u127 127),Z583,Z583⟩,⟨(R u57 Z1235 57),(R (R Z4076 u63 63) u127 127),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1838,Z2470⟩,⟨⟨Z743,Z3498,Z743,Z743⟩,⟨Z1429,Z4144,Z1429,Z1429⟩,(R u71 Z1993 71),Z2681⟩,⟨⟨(R Z919 u3 3),Z3663,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1571,(R (R Z2192 u41 41) u44 44),Z2782⟩⟩⟩,⟨⟨⟨⟨Z161,Z2806,Z161,Z161⟩,⟨Z956,Z3737,Z956,Z956⟩,Z1617,Z2261⟩,⟨⟨Z501,Z3096,Z501,Z501⟩,⟨(R u7 Z1116 7),Z3876,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2371⟩,⟨⟨Z633,Z3372,Z633,Z633⟩,⟨(R Z1348 u59 59),Z4097,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨Z784,Z3553,Z784,Z784⟩,⟨(R (R Z1480 u89 89) u125 125),Z4165,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2038,Z2701⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2845,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z3775,Z995,Z995⟩,Z1635,Z2280⟩,⟨⟨Z532,Z3178,Z532,Z532⟩,⟨(R u71 Z1153 71),Z4029,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,(R Z2406 u63 63)⟩,⟨⟨(R u70 Z674 70),Z3415,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1385,Z4115,Z1385,Z1385⟩,(R u6 Z1921 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z830 65),Z3610,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u90 Z1513 90),(R u121 (R u105 Z2096 105) 121),Z2742⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2887,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z3817,Z1039,Z1039⟩,(R u65 Z1679 65),Z2329⟩,⟨⟨Z567,Z3301,Z567,Z567⟩,⟨Z1198,Z4063,Z1198,Z1198⟩,(R (R Z1825 u44 44) u52 52),Z2439⟩,⟨⟨(R u71 Z717 71),Z3465,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u90 Z1412 90),(R (R Z4131 u63 63) u127 127),(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u7 Z1962 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u90 Z889 90),Z3642,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1539,(R u105 Z2145 105),Z2764⟩⟩,⟨⟨⟨Z460,Z2907,Z460,Z460⟩,⟨(R u6 Z1076 6),Z3839,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,Z2348⟩,⟨⟨Z596,Z3318,Z596,Z596⟩,⟨(R u90 Z1309 90),Z4080,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1844,Z2475⟩,⟨⟨Z751,Z3509,Z751,Z751⟩,⟨Z1434,Z4148,Z1434,Z1434⟩,(R u71 Z2000 71),Z2685⟩,⟨⟨Z926,Z3690,Z926,Z926⟩,(R Z1584 u127 127),(R (R Z2196 u41 41) u59 59),Z2786⟩⟩⟩,⟨⟨⟨⟨Z187,Z2812,Z187,Z187⟩,⟨(R Z975 u52 52),Z3749,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1621,Z2265⟩,⟨⟨Z507,(R (R Z3100 u122 122) u123 123),Z507,Z507⟩,⟨(R u7 Z1124 7),Z3881,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1757,Z2377⟩,⟨⟨(R u6 Z647 6),Z3378,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1365,(R (R Z4101 u63 63) u127 127),Z1365,Z1365⟩,Z1890,Z2547⟩,⟨⟨(R Z790 u72 72),Z3574,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1485,Z2043,Z2707⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z2857 u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3782,Z1001,Z1001⟩,Z1639,(R Z2302 u41 41)⟩,⟨⟨(R Z551 u44 44),(R Z3182 u64 64),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1168,Z4034,Z1168,Z1168⟩,(R Z1794 u67 67),Z2412⟩,⟨⟨Z682,Z3424,Z682,Z682⟩,⟨Z1395,Z4119,Z1395,Z1395⟩,(R u70 Z1935 70),Z2594⟩,⟨⟨Z852,Z3615,Z852,Z852⟩,(R u90 Z1518 90),(R u121 (R u105 Z2104 105) 121),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z2892,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1048,Z3824,Z1048,Z1048⟩,Z1695,Z2333⟩,⟨⟨Z574,Z3305,Z574,Z574⟩,⟨Z1207,Z4067,Z1207,Z1207⟩,Z1829,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3471,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u90 Z1416 90),Z4136,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u7 Z1971 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z900,Z3651,Z900,Z900⟩,(R Z1556 u63 63),Z2154,Z2768⟩⟩,⟨⟨⟨Z474,Z2911,Z474,Z474⟩,⟨(R u70 Z1089 70),Z3858,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1727,Z2357⟩,⟨⟨Z607,Z3323,Z607,Z607⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4084,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,Z1849,Z2482⟩,⟨⟨(R Z760 u8 8),Z3515,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1451,(R (R Z4152 u63 63) u127 127),Z1451,Z1451⟩,Z2005,Z2689⟩,⟨⟨Z933,Z3710,Z933,Z933⟩,Z1595,(R u105 Z2209 105),Z2791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2797,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z945 u67 67),Z3718,(R Z945 u67 67),(R Z945 u67 67)⟩,(R Z1610 u64 64),Z2254⟩,⟨⟨Z484,Z3052,Z484,Z484⟩,⟨(R u70 Z1099 70),Z3863,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1741 u66 66),Z2362⟩,⟨⟨Z616,Z3335,Z616,Z616⟩,⟨Z1334,(R (R Z4089 u63 63) u127 127),Z1334,Z1334⟩,Z1866,Z2487⟩,⟨⟨Z769,Z3531,Z769,Z769⟩,⟨Z1457,Z4158,Z1457,Z1457⟩,Z2022,Z2694⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2832 u63 63),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z3758,Z982,Z982⟩,Z1627,Z2270⟩,⟨⟨(R Z521 u67 67),(R u57 Z3111 57),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1139 71),Z4021,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1769 u3 3),Z2383⟩,⟨⟨Z656,Z3386,Z656,Z656⟩,⟨(R (R Z1374 u89 89) u123 123),Z4108,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1904 u69 69),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z800 1),Z3582,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1502 u26 26),Z2054,Z2723⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2875,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z3791,Z1019,Z1019⟩,(R u1 Z1653 1),(R u105 Z2309 105)⟩,⟨⟨Z556,Z3200,Z556,Z556⟩,⟨Z1178,Z4041,Z1178,Z1178⟩,Z1800,(R Z2429 u127 127)⟩,⟨⟨(R u7 Z697 7),Z3434,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u90 Z1405 90),Z4124,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u70 Z1946 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z875,Z3620,Z875,Z875⟩,(R u90 Z1525 90),Z2117,Z2756⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z2899,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,⟨(R u6 Z1060 6),Z3829,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1704,Z2339⟩,⟨⟨Z579,Z3310,Z579,Z579⟩,⟨(R u57 Z1231 57),Z4073,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1835,Z2465⟩,⟨⟨Z735,Z3491,Z735,Z735⟩,⟨Z1421,Z4141,Z1421,Z1421⟩,(R u7 Z1978 7),Z2678⟩,⟨⟨Z911,Z3658,Z911,Z911⟩,Z1563,Z2170,Z2778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z950 u67 67),Z3724,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1614,Z2258⟩,⟨⟨Z493,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z493,Z493⟩,⟨Z1105,Z3873,Z1105,Z1105⟩,(R Z1745 u66 66),Z2367⟩,⟨⟨Z625,Z3351,Z625,Z625⟩,⟨(R Z1345 u59 59),Z4094,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1876 u5 5),(R u57 Z2497 57)⟩,⟨⟨Z777,Z3545,Z777,Z777⟩,⟨(R (R Z1477 u89 89) u125 125),Z4162,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2033 u8 8),Z2698⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2838,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z3762,Z990,Z990⟩,Z1631,Z2274⟩,⟨⟨Z527,(R u57 Z3124 57),Z527,Z527⟩,⟨(R u71 Z1148 71),Z4026,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,Z2389⟩,⟨⟨(R u70 Z668 70),Z3403,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1382,(R (R Z4112 u63 63) u127 127),Z1382,Z1382⟩,(R u6 Z1915 6),Z2583⟩,⟨⟨(R u1 Z811 1),Z3595,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1510,(R Z2062 u72 72),Z2729⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z2883 u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1034,Z3806,Z1034,Z1034⟩,(R u65 Z1670 65),Z2317⟩,⟨⟨Z564,(R (R Z3207 u122 122) u125 125),Z564,Z564⟩,⟨Z1191,Z4045,Z1191,Z1191⟩,(R (R Z1820 u44 44) u52 52),(R Z2434 u127 127)⟩,⟨⟨(R u7 Z706 7),Z3441,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1409,Z4128,Z1409,Z1409⟩,(R u70 Z1951 70),Z2627⟩,⟨⟨(R u90 Z882 90),Z3632,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1535,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2760⟩⟩,⟨⟨⟨Z454,Z2903,Z454,Z454⟩,⟨(R u6 Z1071 6),Z3833,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1715 u2 2),Z2343⟩,⟨⟨Z584,(R Z3314 u127 127),Z584,Z584⟩,⟨(R Z1237 u26 26),Z4077,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1839,Z2472⟩,⟨⟨Z745,Z3500,Z745,Z745⟩,⟨Z1430,Z4145,Z1430,Z1430⟩,(R u71 Z1994 71),Z2682⟩,⟨⟨(R Z921 u3 3),Z3665,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1572,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2783⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2807,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z962,Z3739,Z962,Z962⟩,Z1618,Z2262⟩,⟨⟨Z503,Z3097,Z503,Z503⟩,⟨(R u7 Z1118 7),Z3877,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,Z2372⟩,⟨⟨(R u6 Z638 6),Z3373,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1353,Z4098,Z1353,Z1353⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨(R Z786 u72 72),Z3557,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1481,(R (R Z4166 u63 63) u127 127),Z1481,Z1481⟩,Z2039,Z2703⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2853 u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3776,Z998,Z998⟩,Z1636,(R Z2297 u41 41)⟩,⟨⟨Z535,(R (R Z3179 u58 58) u64 64),Z535,Z535⟩,⟨(R u71 Z1155 71),Z4030,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,(R Z2407 u63 63)⟩,⟨⟨(R u70 Z676 70),Z3417,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1392,Z4116,Z1392,Z1392⟩,(R u6 Z1923 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3612,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u90 Z1514 90),(R u121 (R u105 Z2098 105) 121),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z2888,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1041,Z3818,Z1041,Z1041⟩,(R u105 (R u65 Z1681 65) 105),Z2330⟩,⟨⟨Z569,Z3302,Z569,Z569⟩,⟨Z1200,Z4064,Z1200,Z1200⟩,Z1826,Z2444⟩,⟨⟨(R u71 Z720 71),Z3467,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u90 Z1413 90),Z4132,(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u7 Z1965 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z894 u66 66),Z3644,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1540,(R u105 Z2148 105),Z2765⟩⟩,⟨⟨⟨(R u90 Z463 90),Z2908,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u6 Z1077 6),Z3840,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1721,Z2351⟩,⟨⟨Z599,Z3319,Z599,Z599⟩,⟨(R u90 Z1312 90),Z4081,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1846,Z2476⟩,⟨⟨Z752,Z3510,Z752,Z752⟩,⟨Z1440,Z4149,Z1440,Z1440⟩,(R u71 Z2002 71),Z2686⟩,⟨⟨Z928,Z3696,Z928,Z928⟩,(R Z1585 u127 127),(R u105 Z2198 105),Z2787⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2813,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z976 u52 52),Z3750,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1623,Z2266⟩,⟨⟨Z510,(R (R Z3101 u122 122) u123 123),Z510,Z510⟩,⟨(R u7 Z1127 7),Z4015,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1758,Z2378⟩,⟨⟨(R u6 Z648 6),Z3380,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4102,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1892,Z2551⟩,⟨⟨(R Z791 u72 72),Z3575,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1490,Z2045,Z2712⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2858 u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3784,Z1002,Z1002⟩,Z1640,(R u105 Z2303 105)⟩,⟨⟨(R Z552 u44 44),(R Z3183 u58 58),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1170,Z4035,Z1170,Z1170⟩,(R Z1795 u67 67),Z2413⟩,⟨⟨Z686,Z3425,Z686,Z686⟩,⟨(R Z1396 u26 26),Z4120,(R Z1396 u26 26),(R Z1396 u26 26)⟩,(R u70 Z1938 70),Z2606⟩,⟨⟨Z858,Z3616,Z858,Z858⟩,(R u90 Z1519 90),(R u121 (R u105 Z2106 105) 121),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z421,Z2894,Z421,Z421⟩,⟨(R Z1051 u69 69),Z3825,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,Z2334⟩,⟨⟨Z575,Z3306,Z575,Z575⟩,⟨(R Z1210 u72 72),Z4069,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1830,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z727 71),Z3472,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u90 Z1417 90),Z4137,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u7 Z1973 7),Z2674⟩,⟨⟨Z902,Z3652,Z902,Z902⟩,(R Z1558 u63 63),Z2156,Z2770⟩⟩,⟨⟨⟨Z477,(R u57 Z2923 57),Z477,Z477⟩,⟨(R u70 Z1091 70),Z3859,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1730,Z2358⟩,⟨⟨Z609,Z3327,Z609,Z609⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4085,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,Z1850,Z2483⟩,⟨⟨(R Z761 u8 8),Z3517,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1452,Z4153,Z1452,Z1452⟩,Z2011,Z2690⟩,⟨⟨Z935,Z3712,Z935,Z935⟩,Z1598,(R u105 Z2211 105),Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2800,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z947 u67 67),Z3719,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1611 u64 64),Z2255⟩,⟨⟨Z486,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z486,Z486⟩,⟨(R u70 Z1100 70),Z3864,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u66 66),Z2363⟩,⟨⟨Z618,Z3337,Z618,Z618⟩,⟨Z1336,Z4090,Z1336,Z1336⟩,Z1869,(R u57 Z2490 57)⟩,⟨⟨Z771,Z3533,Z771,Z771⟩,⟨Z1462,Z4159,Z1462,Z1462⟩,Z2023,Z2695⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2833,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z983,Z3759,Z983,Z983⟩,Z1628,Z2271⟩,⟨⟨(R Z522 u67 67),(R u57 Z3112 57),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1142 71),Z4022,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1772 u3 3),Z2384⟩,⟨⟨(R u70 Z661 70),Z3388,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,Z4109,Z1375,Z1375⟩,Z1905,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z804 1),Z3589,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1506 u26 26),(R Z2059 u72 72),Z2724⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z2880 u52 52) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z3801,Z1022,Z1022⟩,(R u1 Z1656 1),Z2311⟩,⟨⟨Z557,Z3204,Z557,Z557⟩,⟨Z1181,Z4042,Z1181,Z1181⟩,Z1803,(R Z2431 u127 127)⟩,⟨⟨(R u7 Z701 7),Z3436,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1406,Z4125,Z1406,Z1406⟩,(R u70 Z1947 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u90 Z876 90),Z3623,(R u90 Z876 90),(R u90 Z876 90)⟩,(R u90 Z1526 90),Z2135,Z2757⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z2900,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,⟨(R u6 Z1063 6),Z3830,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,Z2340⟩,⟨⟨Z580,(R Z3311 u127 127),Z580,Z580⟩,⟨(R u57 Z1232 57),Z4074,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1836,Z2467⟩,⟨⟨Z739,Z3495,Z739,Z739⟩,⟨Z1426,Z4142,Z1426,Z1426⟩,(R u71 Z1988 71),Z2679⟩,⟨⟨Z913,Z3660,Z913,Z913⟩,Z1565,Z2188,Z2780⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2804,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z951,Z3733,Z951,Z951⟩,Z1615,Z2259⟩,⟨⟨(R Z495 u3 3),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1110,Z3874,Z1110,Z1110⟩,Z1746,Z2368⟩,⟨⟨(R Z627 u69 69),Z3352,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1346 u59 59),Z4095,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨Z778,Z3546,Z778,Z778⟩,⟨(R Z1478 u125 125),Z4163,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2034 u8 8),Z2699⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2839,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3763,Z992,Z992⟩,Z1633,Z2276⟩,⟨⟨Z528,Z3158,Z528,Z528⟩,⟨(R u71 Z1150 71),Z4027,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,Z2393⟩,⟨⟨(R u70 Z670 70),Z3412,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,Z4113,Z1383,Z1383⟩,(R u6 Z1918 6),Z2586⟩,⟨⟨(R u65 Z821 65),Z3596,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,(R Z2063 u72 72),Z2730⟩⟩,⟨⟨⟨(R Z391 u41 41),(R (R Z2884 u52 52) u64 64),(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1035,Z3811,Z1035,Z1035⟩,(R u65 Z1673 65),(R u105 Z2320 105)⟩,⟨⟨Z565,(R (R Z3209 u122 122) u125 125),Z565,Z565⟩,⟨Z1194,Z4046,Z1194,Z1194⟩,(R (R Z1823 u44 44) u52 52),Z2435⟩,⟨⟨Z709,Z3446,Z709,Z709⟩,⟨Z1410,Z4129,Z1410,Z1410⟩,Z1952,Z2630⟩,⟨⟨Z884,Z3635,Z884,Z884⟩,Z1536,(R (R Z2142 u41 41) u58 58),Z2761⟩⟩,⟨⟨⟨(R u90 Z457 90),Z2905,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u6 Z1073 6),Z3835,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1716 u2 2),Z2345⟩,⟨⟨Z587,(R Z3315 u127 127),Z587,Z587⟩,⟨(R u90 Z1306 90),Z4078,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1841,Z2473⟩,⟨⟨Z746,Z3501,Z746,Z746⟩,⟨Z1431,(R (R Z4146 u63 63) u127 127),Z1431,Z1431⟩,(R u71 Z1997 71),Z2683⟩,⟨⟨(R Z924 u3 3),Z3670,(R Z924 u3 3),(R Z924 u3 3)⟩,(R Z1582 u127 127),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2784⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2809,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z963,Z3742,Z963,Z963⟩,Z1619,Z2263⟩,⟨⟨Z504,Z3098,Z504,Z504⟩,⟨(R u7 Z1120 7),Z3878,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2374⟩,⟨⟨(R u6 Z642 6),Z3375,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1354,Z4099,Z1354,Z1354⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨(R Z787 u72 72),Z3559,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1483,(R (R Z4167 u63 63) u127 127),Z1483,Z1483⟩,Z2040,Z2704⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2854 u127 127),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z999,Z3778,Z999,Z999⟩,Z1637,(R Z2299 u41 41)⟩,⟨⟨Z538,(R (R Z3180 u58 58) u64 64),Z538,Z538⟩,⟨(R u71 Z1156 71),(R (R Z4031 u63 63) u127 127),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1786,Z2409⟩,⟨⟨(R u70 Z677 70),Z3420,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1393,Z4117,Z1393,Z1393⟩,(R u6 Z1924 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z845,Z3613,Z845,Z845⟩,Z1516,(R u121 (R u105 Z2100 105) 121),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2890,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z3820,Z1043,Z1043⟩,(R u105 (R u65 Z1684 65) 105),Z2331⟩,⟨⟨Z570,Z3303,Z570,Z570⟩,⟨Z1202,Z4065,Z1202,Z1202⟩,Z1827,Z2450⟩,⟨⟨(R u71 Z721 71),Z3469,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1414 90),Z4133,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u7 Z1967 7),(R Z2643 u113 113)⟩,⟨⟨Z898,Z3645,Z898,Z898⟩,Z1545,(R u105 Z2150 105),Z2766⟩⟩,⟨⟨⟨(R u90 Z466 90),Z2909,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨Z1079,Z3841,Z1079,Z1079⟩,Z1722,Z2353⟩,⟨⟨(R Z601 u5 5),Z3320,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4082,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,Z1847,Z2479⟩,⟨⟨Z755,Z3512,Z755,Z755⟩,⟨Z1449,Z4150,Z1449,Z1449⟩,(R u71 Z2003 71),Z2687⟩,⟨⟨Z929,Z3707,Z929,Z929⟩,(R Z1586 u127 127),(R u105 Z2200 105),Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2818,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z977 u52 52),Z3753,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1624,Z2267⟩,⟨⟨Z512,(R (R Z3102 u122 122) u123 123),Z512,Z512⟩,⟨(R u7 Z1129 7),Z4017,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,Z2380⟩,⟨⟨(R u6 Z650 6),Z3382,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4105,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1895,Z2560⟩,⟨⟨Z792,Z3577,Z792,Z792⟩,Z1491,Z2048,Z2713⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2859,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1003,Z3786,Z1003,Z1003⟩,(R u1 Z1644 1),Z2304⟩,⟨⟨(R Z553 u44 44),(R (R Z3184 u58 58) u64 64),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1172,Z4036,Z1172,Z1172⟩,(R Z1796 u67 67),Z2415⟩,⟨⟨(R u7 Z691 7),Z3427,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u90 Z1402 90),Z4121,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u70 Z1940 70),Z2610⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3617,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,(R u90 Z1520 90),(R u121 (R u105 Z2107 105) 121),Z2753⟩⟩,⟨⟨⟨Z425,Z2896,Z425,Z425⟩,⟨(R Z1053 u69 69),Z3826,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1698,Z2335⟩,⟨⟨Z576,Z3307,Z576,Z576⟩,⟨(R Z1212 u72 72),Z4070,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1831,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3475,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,Z4138,Z1418,Z1418⟩,(R u7 Z1974 7),Z2675⟩,⟨⟨Z903,Z3653,Z903,Z903⟩,(R Z1560 u63 63),Z2158,Z2771⟩⟩,⟨⟨⟨Z478,(R u57 Z2925 57),Z478,Z478⟩,⟨(R u70 Z1093 70),Z3860,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1731,Z2359⟩,⟨⟨Z610,Z3328,Z610,Z610⟩,⟨(R (R u90 Z1321 90) u122 122),Z4086,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z1851,Z2484⟩,⟨⟨(R Z763 u8 8),Z3519,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1453,Z4154,Z1453,Z1453⟩,Z2016,Z2691⟩,⟨⟨Z937,Z3713,Z937,Z937⟩,Z1601,(R Z2221 u123 123),Z2793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
