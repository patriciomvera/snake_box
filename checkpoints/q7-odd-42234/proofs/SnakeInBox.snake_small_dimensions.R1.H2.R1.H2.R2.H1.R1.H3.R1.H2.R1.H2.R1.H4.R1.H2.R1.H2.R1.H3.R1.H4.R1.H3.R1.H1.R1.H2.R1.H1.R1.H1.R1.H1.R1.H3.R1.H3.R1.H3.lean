import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7449976881) (lf 155653) (lf 155653)) (node (lf 10699336765825203077155) (lf 3408241) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 136902151184537) (lf 102762974708232082422267924)) (node (node (lf 1433735) (lf 16913465536) (lf 1433735) (lf 1433735)) (node (lf 31338833158153) (lf 10200743943) (lf 31338833158153) (lf 31338833158153)) (lf 35738356211743) (lf 121510733373595)) (node (node (lf 47832447049751) (lf 3211559) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992677) (lf 105563317338136) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 1925349)) (node (node (lf 1286173) (lf 3457353) (lf 1286173) (lf 1286173)) (node (lf 93091568007182266614972436) (lf 139650862661696) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 120410416439491) (lf 128108541542568))) (node (node (node (lf 73733) (lf 1007699) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 3416479) (lf 55528894341157) (lf 55528894341157)) (lf 94905178124557991190806554) (lf 103367511432038939215151126)) (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 128104984289417) (lf 14630469639) (lf 128104984289417) (lf 128104984289417)) (lf 140200686117051) (lf 121510733455565)) (node (node (lf 7895918115861830975622) (lf 3178801) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702699) (lf 119858042454056) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 13134568226422339960868)) (node (node (lf 10805813397) (lf 3473749) (lf 10805813397) (lf 10805813397)) (node (lf 65424767508503) (lf 125358956118106) (lf 65424767508503) (lf 65424767508503)) (lf 14832738507) (lf 16040943819))) (node (node (node (lf 1630343) (lf 136904835801273) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 10201636888) (lf 30239321546787) (lf 30239321546787)) (lf 35738221977645) (lf 729175)) (node (node (lf 29139004465171) (lf 3424531) (lf 29139004465171) (lf 29139004465171)) (node (lf 10994736874783114616866) (lf 11274616849) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588483047582) (lf 6376087583)) (node (node (lf 119309428007063) (lf 3178809) (lf 119309428007063) (lf 119309428007063)) (node (lf 3288703017) (lf 16644472884) (lf 3288703017) (lf 3288703017)) (lf 56630687883331) (lf 13208400242012188368966)) (node (node (lf 6375596055) (lf 3342685) (lf 6375596055) (lf 6375596055)) (node (lf 104465886920854) (lf 16913350762) (lf 104465886920854) (lf 104465886920854)) (lf 14027448523) (lf 139104127590605))) (node (node (node (lf 1286277) (lf 14093884496544902529118) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 14630821978) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472885) (lf 52233044189259)) (node (node (lf 117108525703317) (lf 3162395) (lf 117108525703317) (lf 117108525703317)) (node (lf 3020251173) (lf 15301640209) (lf 3020251173) (lf 3020251173)) (lf 106115691421881) (lf 140202699579551)) (node (node (lf 50031738707987) (lf 3440961) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (lf 12101532535097922191368) (lf 1908841)) (node (node (lf 35736342749209) (lf 3408231) (lf 35736342749209) (lf 35736342749209)) (lf 101717107974297) (lf 6107619411) (lf 69826438324327)))) (node (node (node (node (lf 9518817198302440767492) (lf 1657385143260479536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 3506545) (lf 11476983971) (lf 11476983971)) (lf 9150449853405433594008) (lf 119311307415701)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 89464347790445215167578120) (lf 12080021511) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 34638576148527) (lf 999920078253801626)) (node (node (lf 84023517546408279781031942) (lf 3408169) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1433647) (lf 125354526933016) (lf 1433647) (lf 1433647)) (lf 1663171) (lf 1892547)) (node (node (lf 6241361947) (lf 3195211) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (lf 1053955576194228418) (lf 61030211084363))) (node (node (node (lf 1122437) (lf 7852564565) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 3441023) (lf 99517145063587) (lf 99517145063587)) (lf 105015911211163) (lf 122610110881991)) (node (node (lf 3422740499) (lf 3178765) (lf 3422740499) (lf 3422740499)) (node (lf 8560118005452542083208) (lf 15435874311) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117039) (lf 139103053766813)) (node (node (lf 18143619768341) (lf 3375413) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 16644374568) (lf 11745452199) (lf 11745452199)) (lf 1026932878448541828) (lf 15638241477)) (node (node (lf 14832345237) (lf 3408215) (lf 14832345237) (lf 14832345237)) (node (lf 93696104730989123407855638) (lf 16913219674) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832738501) (lf 1941613))) (node (node (node (lf 684626317392527492) (lf 8523833403) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540153895) (lf 12080685108) (lf 56628540153895) (lf 56628540153895)) (lf 11658630518499183001628) (lf 5973385241)) (node (node (lf 46731190542357) (lf 3227925) (lf 46731190542357) (lf 46731190542357)) (node (lf 102815948431523) (lf 12214255633) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260897) (lf 8523604047)) (node (node (lf 7969714099905612644488) (lf 3391803) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97318524526761) (lf 105565330604086) (lf 97318524526761) (lf 97318524526761)) (lf 127008023044291) (lf 108203214782563847118569510)) (node (node (lf 10805829783) (lf 3440993) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813337) (lf 17047715966) (lf 31339772813337) (lf 31339772813337)) (lf 16040714443) (lf 1067481769849749676))) (node (node (node (lf 1679533) (lf 14093884494345342271550) (lf 1679533) (lf 1679533)) (node (lf 127005875364007) (lf 15436128358) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971869) (lf 51133398212635)) (node (node (lf 7822122132367603810436) (lf 3391773) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7315267629) (lf 15704342545) (lf 7315267629) (lf 7315267629)) (lf 12953575585) (lf 1144036915530023070)) (node (node (lf 102814874558611) (lf 3547567) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840787) (lf 128655343566906) (lf 3959840787) (lf 3959840787)) (lf 43435877294147) (lf 860263)) (node (node (lf 4362346525) (lf 3539303) (lf 4362346525) (lf 4362346525)) (lf 136902151184567) (lf 6107586579) (lf 69826438291503)))) (node (node (node (node (lf 1204359) (lf 202317388120112) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 3424627) (lf 29139809902627) (lf 29139809902627)) (lf 34638710399027) (lf 118761551593620)) (node (node (lf 270353) (lf 3326211) (lf 270353) (lf 270353)) (node (lf 101716168335525) (lf 12482723847) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705567) (lf 6241869909)) (node (node (lf 100615985504407) (lf 3522857) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449485359) (lf 16912678936) (lf 7449485359) (lf 7449485359)) (lf 46734412128323) (lf 1053968771944300706)) (node (node (lf 4093878293) (lf 3391821) (lf 4093878293) (lf 4093878293)) (node (lf 103366442524820) (lf 139652204838996) (lf 103366442524820) (lf 103366442524820)) (lf 6241755211) (lf 13355992209000642732074))) (node (node (node (lf 1105927) (lf 8523800663) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 57349) (lf 125905692598437) (lf 125905692598437)) (lf 103366643761306) (lf 122060287959238)) (node (node (lf 82814444134824463330082835) (lf 3293453) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 32438747504683) (lf 2031623) (lf 32438747504683) (lf 32438747504683)) (lf 140200551866543) (lf 995415378645057692)) (node (node (lf 84628054252196339615170568) (lf 3506485) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 15369543845)) (node (node (lf 2214846491) (lf 3539287) (lf 2214846491) (lf 2214846491)) (node (lf 105015777091751) (lf 16644866148) (lf 105015777091751) (lf 105015777091751)) (lf 1695823) (lf 59930565189709))) (node (node (node (lf 630801) (lf 16980484317) (lf 630801) (lf 630801)) (node (lf 56628540203047) (lf 12483338298) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472891) (lf 119311441764505)) (node (node (lf 83418980732527781374738436) (lf 3227927) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129205167055019) (lf 12885426193) (lf 129205167055019) (lf 129205167055019)) (lf 35738222010401) (lf 69825364418639)) (node (node (lf 7969822190145161560200) (lf 3522875) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 797232803100295312) (lf 125356540198966) (lf 797232803100295312) (lf 797232803100295312)) (lf 1035945575395639430) (lf 15638257831)) (node (node (lf 12819095707) (lf 3539297) (lf 12819095707) (lf 12819095707)) (lf 35737953542185) (lf 8781650092566125297862) (lf 8523735147))) (node (node (node (lf 647185) (lf 17114587327) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 2031749) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808194401632412) (lf 104576584825608357357961290)) (node (node (lf 30238247673875) (lf 3178785) (lf 30238247673875) (lf 30238247673875)) (node (lf 90673421238059478307651620) (lf 2064401) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7121298999747529801888) (lf 6376071201)) (node (node (lf 120407194820755) (lf 3178821) (lf 120407194820755) (lf 120407194820755)) (node (lf 29140480991253) (lf 116561118134336) (lf 29140480991253) (lf 29140480991253)) (lf 58829979607107) (lf 7047258153)) (node (node (lf 725166411895472272) (lf 3457387) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115288703145) (lf 51132995624981) (lf 140203773485231)))) (node (node (node (node (lf 1597587) (lf 958515) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 3252619) (lf 55528894275619) (lf 55528894275619)) (lf 94902964506261946789871642) (lf 52232641470487)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 128104447402121) (lf 14227767303) (lf 128104447402121) (lf 128104447402121)) (lf 96114251522628260181950494) (lf 51133398294557)) (node (node (lf 118208171532435) (lf 3309867) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243495) (lf 102265856147496) (lf 4228243495) (lf 4228243495)) (lf 6778626117) (lf 59930162274341)) (node (node (lf 10805813403) (lf 3342675) (lf 10805813403) (lf 10805813403)) (node (lf 1499191) (lf 128657222615126) (lf 1499191) (lf 1499191)) (lf 7315628109) (lf 131407546245323))) (node (node (node (lf 581639) (lf 7986667575) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 1187845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738222026797) (lf 1777753)) (node (node (lf 84672462880915) (lf 3244303) (lf 84672462880915) (lf 84672462880915)) (node (lf 58827026554915) (lf 17046683655) (lf 58827026554915) (lf 58827026554915)) (lf 7084410014100092207262) (lf 1826911)) (node (node (lf 101715094462613) (lf 3424567) (lf 101715094462613) (lf 101715094462613)) (node (lf 3288719405) (lf 119858847760436) (lf 3288719405) (lf 3288719405)) (lf 6912860231) (lf 1062977070777794724)) (node (node (lf 2080595991) (lf 3490139) (lf 2080595991) (lf 2080595991)) (node (lf 104465954168998) (lf 16644882534) (lf 104465954168998) (lf 104465954168998)) (lf 6375989319) (lf 13429720636300764741676))) (node (node (node (lf 9887797121271134814212) (lf 2089087) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 14228168788) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021037) (lf 119311374647448)) (node (node (lf 99516339626131) (lf 3424537) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053944578930204834) (lf 14362001425) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11806208975238779568160) (lf 122610245099679)) (node (node (lf 32437539397651) (lf 3309887) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691421747) (lf 16912924726) (lf 3691421747) (lf 3691421747)) (lf 7047012361) (lf 16040911015)) (node (node (lf 14966841503) (lf 3457381) (lf 14966841503) (lf 14966841503)) (lf 11511025036863824265240) (lf 5839167571) (lf 7449927759))) (node (node (node (lf 1302673) (lf 17114800321) (lf 1302673) (lf 1302673)) (node (lf 31339370061863) (lf 17046741118) (lf 31339370061863) (lf 31339370061863)) (lf 35738356244527) (lf 104576584816600607743361050)) (node (node (lf 47832447000599) (lf 3522851) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218155) (lf 92369177608216) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 193520355475488)) (node (node (lf 981871590655615122) (lf 3342663) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 64325524299813) (lf 126456722931776) (lf 64325524299813) (lf 64325524299813)) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 2617548835) (lf 3342701) (lf 2617548835) (lf 2617548835)) (lf 136901614280873) (lf 64327672045589) (lf 1144045712696983726))))) (node (node (node (node (node (lf 286739) (lf 7449944113) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3441009) (lf 11208532131) (lf 11208532131)) (lf 136901614182553) (lf 102762974726248130400518164)) (node (node (lf 1695879) (lf 3162371) (lf 1695879) (lf 1695879)) (node (lf 57728185999397) (lf 10201653272) (lf 57728185999397) (lf 57728185999397)) (lf 69823350956087) (lf 122610245001371)) (node (node (lf 84022336846697872777953286) (lf 3227943) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906218149) (lf 116558433779736) (lf 15906218149) (lf 15906218149)) (lf 1614019) (lf 1876163)) (node (node (lf 2214830107) (lf 3490121) (lf 2214830107) (lf 2214830107)) (node (lf 93091568025196665124454420) (lf 117661971955796) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 129207314800843) (lf 136355080093864))) (node (node (node (lf 172037) (lf 1007667) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 3359103) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105016045559979) (lf 103367511405016791359471638)) (node (node (lf 3422724115) (lf 3211529) (lf 3422724115) (lf 3422724115)) (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372719) (lf 139103053766869)) (node (node (lf 7896026205551489900678) (lf 3211569) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879702695) (lf 125355600674856) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 13134604255219358924836)) (node (node (lf 12684894365) (lf 3490133) (lf 12684894365) (lf 12684894365)) (node (lf 30239992635415) (lf 126458467762266) (lf 30239992635415) (lf 30239992635415)) (lf 15906480331) (lf 16040943787))) (node (node (node (lf 1122313) (lf 136904768684216) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 11274616837) (lf 56627600613411) (lf 56627600613411)) (lf 35738221977629) (lf 5973401625)) (node (node (lf 46731190509587) (lf 3522835) (lf 46731190509587) (lf 46731190509587)) (node (lf 10994736881380318609451) (lf 11275477032) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9371806279240076607646) (lf 6376054863)) (node (node (lf 119307280490633) (lf 3211577) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362477613) (lf 16912908340) (lf 4362477613) (lf 4362477613)) (lf 56630687948871) (lf 13208400242012188368934)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (node (lf 1515577) (lf 139653681234026) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 139104127590573))) (node (node (node (lf 1417349) (lf 14093884496544902529086) (lf 1417349) (lf 1417349)) (node (lf 127005875314855) (lf 15301640197) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472877) (lf 67626341212251)) (node (node (lf 117110136316053) (lf 3195163) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315234859) (lf 15302008932) (lf 7315234859) (lf 7315234859)) (lf 12953575613) (lf 1144036915530088654)) (node (node (lf 10404224882845128286226) (lf 3473729) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405347) (lf 119859250413626) (lf 3691405347) (lf 3691405347)) (lf 1477237858288320520) (lf 7047274597)) (node (node (lf 4362346527) (lf 3424615) (lf 4362346527) (lf 4362346527)) (lf 136901614297269) (lf 5839151171) (lf 61030076833871)))) (node (node (node (node (lf 1204357) (lf 1657385143260479536) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 3539313) (lf 1368227) (lf 1368227)) (lf 9150449853405433495704) (lf 121510330671253)) (node (node (lf 927837191354318982) (lf 3227907) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 89464347826474012186542088) (lf 12080701492) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 34638576148511) (lf 120960977551514)) (node (node (lf 87421443301523) (lf 3424553) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719403) (lf 126454038577176) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 1892515)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (node (lf 101716973625493) (lf 128657088397396) (lf 101716973625493) (lf 101716973625493)) (lf 1053962173398212802) (lf 59930564976683))) (node (node (node (lf 1220741) (lf 7852564533) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (lf 104466222637226) (lf 122610110881943)) (node (node (lf 5570224147) (lf 3195149) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034123400) (lf 15436144742) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309487) (lf 139103053717709)) (node (node (lf 13745439023113) (lf 3391797) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226795) (lf 16912810024) (lf 12819226795) (lf 12819226795)) (lf 1026937276495052932) (lf 15638241445)) (node (node (lf 14832607389) (lf 3424599) (lf 14832607389) (lf 14832607389)) (node (lf 93696104703966975552176150) (lf 139652607492186) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15906480325) (lf 7315742821))) (node (node (node (lf 756683911430455428) (lf 8255266907) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 30239724199971) (lf 12214255621) (lf 30239724199971) (lf 30239724199971)) (lf 106115557187765) (lf 5973385241)) (node (node (lf 46732801155093) (lf 3277077) (lf 46732801155093) (lf 46732801155093)) (node (lf 129204227498147) (lf 12215001142) (lf 129204227498147) (lf 129204227498147)) (lf 35738356228145) (lf 8523603999)) (node (node (lf 7969822190145161576596) (lf 3440955) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751783085) (lf 116560447045686) (lf 106114751783085) (lf 106114751783085)) (lf 127008023109831) (lf 13208400242012120989734)) (node (node (lf 12819112095) (lf 3473761) (lf 12819112095) (lf 12819112095)) (lf 35737953558569) (lf 14966972615) (lf 1135037413527748780))) (node (node (node (lf 918828892453732484) (lf 115457101795695841518534718) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6715398561535624495238) (lf 15704342533) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084401006900703232156) (lf 52232909905947)) (node (node (lf 7822230220957683957892) (lf 3440925) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009381) (lf 15704662122) (lf 4094009381) (lf 4094009381)) (lf 12953559225) (lf 1144036915261587614)) (node (node (lf 120407060603027) (lf 3391811) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 16644522042) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 7047274537)) (node (node (lf 4362346521) (lf 3359083) (lf 4362346521) (lf 4362346521)) (lf 101717107875993) (lf 102157552558725185994768402) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1335431) (lf 974965) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 3473779) (lf 55528088969251) (lf 55528088969251)) (lf 34638710399019) (lf 120960574849172)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 128104447402149) (lf 12483354682) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672815) (lf 6241869901)) (node (node (lf 118208171548823) (lf 3195179) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 139648178307096) (lf 3154468903) (lf 3154468903)) (lf 55530505150531) (lf 1876069)) (node (node (lf 6241361941) (lf 3440973) (lf 6241361941) (lf 6241361941)) (node (lf 101167217803412) (lf 119861129461846) (lf 101167217803412) (lf 101167217803412)) (lf 7315497035) (lf 13355938164705535279146))) (node (node (node (lf 73735) (lf 8523800631) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 1105925) (lf 125906229469349) (lf 125906229469349)) (lf 104466155389082) (lf 122060287959190)) (node (node (lf 10134659219) (lf 3326221) (lf 10134659219) (lf 10134659219)) (node (lf 58827026571307) (lf 2031751) (lf 58827026571307) (lf 58827026571307)) (lf 140200551866527) (lf 1135028616763703452)) (node (node (lf 84628054252200188107210760) (lf 3522869) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (lf 5839052867) (lf 130307766132933)) (node (node (lf 2214846487) (lf 3359067) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091735) (lf 16913301604) (lf 105015777091735) (lf 105015777091735)) (lf 5302214727) (lf 59930565189677))) (node (node (node (lf 630789) (lf 16980484285) (lf 630789) (lf 630789)) (node (lf 88858040197222780681601030) (lf 12885426181) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103916399665325) (lf 136903762043033)) (node (node (lf 86321931657363) (lf 3277079) (lf 86321931657363) (lf 86321931657363)) (node (lf 129205167022243) (lf 12886089792) (lf 129205167022243) (lf 129205167022243)) (lf 35738221944865) (lf 69825364418591)) (node (node (lf 1269787) (lf 3178813) (lf 1269787) (lf 1269787)) (node (lf 864788446912544912) (lf 126456051843126) (lf 864788446912544912) (lf 864788446912544912)) (lf 5973270597) (lf 131407277777095)) (node (node (lf 14966579355) (lf 3375461) (lf 14966579355) (lf 14966579355)) (lf 35737953542169) (lf 114912791199888) (lf 7449960527))) (node (node (node (lf 385055) (lf 140203706269886) (lf 385055) (lf 385055)) (node (lf 1384489) (lf 2064389) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 104575551798932480008470554)) (node (node (lf 47830433718291) (lf 3211553) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686315) (lf 2064529) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 6241853473)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286613) (lf 117660629778496) (lf 33538930286613) (lf 33538930286613)) (lf 12175256455500821782594) (lf 7047258153)) (node (node (lf 864779649745649808) (lf 3506539) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115288703129) (lf 46734814781461) (lf 140203773452495)))) (node (node (node (node (lf 1597603) (lf 1007735) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 3449251) (lf 29140078370853) (lf 29140078370853)) (lf 94905178124558541550665770) (lf 47834326425623)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (node (lf 128104984289445) (lf 14228185172) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405495) (lf 6241820749)) (node (node (lf 118209782145171) (lf 3391789) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468967) (lf 105564391079976) (lf 7449468967) (lf 7449468967)) (lf 6778691653) (lf 64328208785445)) (node (node (lf 10537361557) (lf 3375445) (lf 10537361557) (lf 10537361557)) (node (lf 31339772796951) (lf 16644751446) (lf 31339772796951) (lf 31339772796951)) (lf 12249124504285601153092) (lf 15906726091))) (node (node (node (lf 1122439) (lf 16712016089) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 1089553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738222026781) (lf 5973401685)) (node (node (lf 1220629) (lf 3260687) (lf 1220629) (lf 1220629)) (node (lf 58827831894059) (lf 17046757502) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751548590) (lf 6376087639)) (node (node (lf 119307280507029) (lf 3473719) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737416622121) (lf 125356405981236) (lf 35737416622121) (lf 35737416622121)) (lf 6912925767) (lf 1892455)) (node (node (lf 4228112411) (lf 3539291) (lf 4228112411) (lf 4228112411)) (node (lf 104465954168982) (lf 16913317990) (lf 104465954168982) (lf 104465954168982)) (lf 7449731143) (lf 139104127639781))) (node (node (node (lf 1286289) (lf 69827243532351) (lf 1286289) (lf 1286289)) (node (lf 100616656707747) (lf 14362001413) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021021) (lf 136354006220952)) (node (node (lf 117108525670547) (lf 3473689) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944579064422562) (lf 14362484822) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208975238779502624) (lf 140202699612367)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 139650191573046) (lf 3959857203) (lf 3959857203)) (lf 1477237858288320580) (lf 15503777959)) (node (node (lf 8191210140627843104918) (lf 3506533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11511056563710617518104) (lf 6107603027) (lf 7449927727))) (node (node (node (lf 1433745) (lf 16980582593) (lf 1433745) (lf 1433745)) (node (lf 26940786663433) (lf 1187847) (lf 26940786663433) (lf 26940786663433)) (lf 35738356244511) (lf 104576584825607806998102042)) (node (node (lf 30238650327059) (lf 3178789) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 193520355442720)) (node (node (lf 981886983952629915) (lf 3375433) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93089501971846011145191444) (lf 128655746220096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129206509478091) (lf 136904835915945)) (node (node (lf 2885984291) (lf 3285391) (lf 2885984291) (lf 2885984291)) (lf 136901614280857) (lf 102762974726248130400632900) (lf 1076488969238724782))))) (node (node (node (node (node (lf 548883) (lf 7315726385) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3457393) (lf 11476967587) (lf 11476967587)) (lf 7084382990303170461848) (lf 121510599237829)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 31339370061833) (lf 11274616839) (lf 31339370061833) (lf 31339370061833)) (lf 69823350956079) (lf 122060556427466)) (node (node (lf 84023517438318590189256710) (lf 3309863) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15906349229) (lf 117657945423896) (lf 15906349229) (lf 15906349229)) (lf 13624729795) (lf 1876131)) (node (node (lf 1946378261) (lf 3539273) (lf 1946378261) (lf 1946378261)) (node (lf 93091568025198314593222676) (lf 119860995244116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 129207314768067) (lf 136355080077480))) (node (node (node (lf 303109) (lf 679987) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 3383707) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105016045559963) (lf 103367511432038939215052822)) (node (node (lf 5570207763) (lf 3227913) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372703) (lf 121510733455517)) (node (node (lf 7896026205551422750854) (lf 3244337) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819243183) (lf 126455112319016) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 13134604257418382180388)) (node (node (lf 14832378013) (lf 3539285) (lf 14832378013) (lf 14832378013)) (node (lf 34638307581975) (lf 128657491050586) (lf 34638307581975) (lf 34638307581975)) (lf 14027432133) (lf 15772246187))) (node (node (node (lf 2751668233) (lf 8523833451) (lf 2751668233) (lf 2751668233)) (node (lf 30239724216359) (lf 11275378728) (lf 30239724216359) (lf 30239724216359)) (lf 11658630518499585654812) (lf 5973401625)) (node (node (lf 46732801122323) (lf 3178773) (lf 46732801122323) (lf 46732801122323)) (node (lf 102816082665643) (lf 12080021521) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 8523604055)) (node (node (lf 119309428007061) (lf 3309881) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362477609) (lf 139650057355316) (lf 4362477609) (lf 4362477609)) (lf 98531217821735768159698950) (lf 13208364209916567142438)) (node (node (lf 86441664369572614550798358) (lf 3375457) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953558581) (lf 2064632) (lf 35737953558581) (lf 35737953558581)) (lf 13893198023) (lf 1135037413930598604))) (node (node (node (lf 1417373) (lf 14093884496544902398014) (lf 1417373) (lf 1417373)) (node (lf 100617059360931) (lf 15301910628) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472861) (lf 52233044189211)) (node (node (lf 117110136348821) (lf 3244315) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703013) (lf 15435874321) (lf 3288703013) (lf 3288703013)) (lf 12953575609) (lf 1004422578034032798)) (node (node (lf 10404368998033204142098) (lf 3506497) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405331) (lf 125356808634426) (lf 3691405331) (lf 3691405331)) (lf 1477237858288304136) (lf 7047274597)) (node (node (lf 35736342732825) (lf 3457383) (lf 35736342732825) (lf 35736342732825)) (lf 106115288719529) (lf 5839151123) (lf 61030076833839)))) (node (node (node (node (lf 1335429) (lf 202317522370608) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 3359091) (lf 1400995) (lf 1400995)) (lf 9150449853405299277976) (lf 120960776315076)) (node (node (lf 1187857) (lf 3260675) (lf 1187857) (lf 1187857)) (node (lf 89464347826477860678582280) (lf 12214255623) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705591) (lf 122060489179290)) (node (node (lf 100615582834835) (lf 3457321) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719399) (lf 128653061865496) (lf 3288719399) (lf 3288719399)) (lf 5704818755) (lf 1925315)) (node (node (lf 4093911069) (lf 3293515) (lf 4093911069) (lf 4093911069)) (node (lf 103915996881045) (lf 16644735060) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 61030076604459))) (node (node (node (lf 1351813) (lf 7852433461) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 3506559) (lf 125906229436579) (lf 125906229436579)) (lf 104466222637210) (lf 119311441649815)) (node (node (lf 3422773267) (lf 3244301) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034107016) (lf 15704342535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309471) (lf 139103053717661)) (node (node (lf 48930482233365) (lf 3424565) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (lf 8412670172895966150788) (lf 15906676933)) (node (node (lf 8117414157133615939732) (lf 3473751) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93696104730989123407757334) (lf 126459138850916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15906611405) (lf 7315742797))) (node (node (node (lf 237585) (lf 8255266875) (lf 237585) (lf 237585)) (node (lf 56628003266595) (lf 12214902838) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187757) (lf 729113)) (node (node (lf 46732801187861) (lf 3162391) (lf 46732801187861) (lf 46732801187861)) (node (lf 129205167038635) (lf 12482723857) (lf 129205167038635) (lf 129205167038635)) (lf 35738356228129) (lf 69825364451415)) (node (node (lf 7969822186296669536392) (lf 3473723) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783081) (lf 117659958689846) (lf 106114751783081) (lf 106114751783081)) (lf 963883583311200390) (lf 16040927463)) (node (node (lf 14966595743) (lf 3490145) (lf 14966595743) (lf 14966595743)) (lf 35737953558553) (lf 16040714439) (lf 1957999))) (node (node (node (lf 253969) (lf 17114718431) (lf 253969) (lf 253969)) (node (lf 8486285992611741450374) (lf 15704563818) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401697964) (lf 52232909840411)) (node (node (lf 7822230220957885309060) (lf 3522845) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7315234853) (lf 2031633) (lf 7315234853) (lf 7315234853)) (lf 12953559217) (lf 6376104025)) (node (node (lf 120409073885339) (lf 3424579) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638579221) (lf 16912957498) (lf 31339638579221) (lf 31339638579221)) (lf 50033081278531) (lf 7047274537)) (node (node (lf 87045020344130017658339344) (lf 3391851) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136901614297257) (lf 1744981) (lf 140203773485287)))) (node (node (node (node (lf 1597575) (lf 1007733) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 3506547) (lf 29140078338083) (lf 29140078338083)) (lf 34638576115739) (lf 990910679573102740)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (node (lf 128104984289447) (lf 12885426183) (lf 128104984289447) (lf 128104984289447)) (lf 69823216672799) (lf 6241869853)) (node (node (lf 118209782161559) (lf 3244331) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243499) (lf 98967321215016) (lf 4228243499) (lf 4228243499)) (lf 55531042021443) (lf 57731139018789)) (node (node (lf 6241624093) (lf 3457357) (lf 6241624093) (lf 6241624093)) (node (lf 103366241058964) (lf 125358687682646) (lf 103366241058964) (lf 103366241058964)) (lf 6241755205) (lf 13355992207901063725098))) (node (node (node (lf 188423) (lf 7986798679) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 1089543) (lf 125906229502117) (lf 125906229502117)) (lf 1548349) (lf 118761685827734)) (node (node (lf 10403094675) (lf 3162383) (lf 10403094675) (lf 10403094675)) (node (lf 32438613270563) (lf 2064391) (lf 32438613270563) (lf 32438613270563)) (lf 140200551833775) (lf 1135028616763637916)) (node (node (lf 84628054252200188107194376) (lf 3359031) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6912794691) (lf 130307766132901)) (node (node (lf 4228128799) (lf 3391835) (lf 4228128799) (lf 4228128799)) (node (lf 101717107859607) (lf 139653278580836) (lf 101717107859607) (lf 101717107859607)) (lf 6375989323) (lf 7315693645))) (node (node (node (lf 368669) (lf 16980353213) (lf 368669) (lf 368669)) (node (lf 88859811084653856798556166) (lf 12885991488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103916399665309) (lf 136903762026649)) (node (node (lf 99516071190675) (lf 3375385) (lf 99516071190675) (lf 99516071190675)) (node (lf 837765199746654370) (lf 14227767313) (lf 837765199746654370) (lf 837765199746654370)) (lf 35737953509409) (lf 122610245099727)) (node (node (lf 17044376608787) (lf 3277117) (lf 17044376608787) (lf 17044376608787)) (node (lf 864788446912512144) (lf 128655075131446) (lf 864788446912512144) (lf 864788446912512144)) (lf 7047012421) (lf 128108608413863)) (node (node (lf 12819095703) (lf 3391845) (lf 12819095703) (lf 12819095703)) (lf 31339638497305) (lf 14027440272) (lf 7449960495))) (node (node (node (lf 647199) (lf 17114833145) (lf 647199) (lf 647199)) (node (lf 26940786663461) (lf 2064517) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 104576584825608357357961242)) (node (node (lf 30238650343447) (lf 3277089) (lf 30238650343447) (lf 30238650343447)) (node (lf 11611234469) (lf 17046683665) (lf 11611234469) (lf 11611234469)) (lf 4765294659) (lf 193520355475544)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638464533) (lf 119859653066816) (lf 31339638464533) (lf 31339638464533)) (lf 12175328513094859710530) (lf 860201)) (node (node (lf 864779649611399312) (lf 3539307) (lf 864779649611399312) (lf 864779649611399312)) (lf 136902151184565) (lf 48933972254741) (lf 140203773452463)))) (node (node (node (node (lf 873787397950718084) (lf 974931) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 3187075) (lf 55528357437477) (lf 55528357437477)) (lf 94905178124558541550665754) (lf 52232641372183)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 128104447385737) (lf 14362001415) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405487) (lf 6241820701)) (node (node (lf 118209782210711) (lf 3522861) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 13134604257418583777348)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (node (lf 34638441930775) (lf 16913186902) (lf 34638441930775) (lf 34638441930775)) (lf 14027432139) (lf 15906726059))) (node (node (node (lf 1237127) (lf 16712016057) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 1187973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 33539064504365) (lf 5973401685)) (node (node (lf 29138736029715) (lf 3293455) (lf 29138736029715) (lf 29138736029715)) (node (lf 58827831861283) (lf 10200743953) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588751548574) (lf 6376087631)) (node (node (lf 119307817394327) (lf 3506487) (lf 119307817394327) (lf 119307817394327)) (node (lf 3288719401) (lf 126455917625396) (lf 3288719401) (lf 3288719401)) (lf 47834057990211) (lf 57731273252903)) (node (node (lf 6375596059) (lf 3195229) (lf 6375596059) (lf 6375596059)) (node (lf 101167352037526) (lf 139653412798566) (lf 101167352037526) (lf 101167352037526)) (lf 7449862223) (lf 139104127639757))) (node (node (node (lf 1417361) (lf 69826975227999) (lf 1417361) (lf 1417361)) (node (lf 127004935774371) (lf 14362386518) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138605) (lf 136354006204568)) (node (node (lf 117110136283283) (lf 3490073) (lf 117110136283283) (lf 117110136283283)) (node (lf 1417261) (lf 14630469649) (lf 1417261) (lf 1417261)) (lf 11806208975238511067168) (lf 140202699612319)) (node (node (lf 32437673615379) (lf 3375425) (lf 32437673615379) (lf 32437673615379)) (node (lf 3557187619) (lf 105565599039546) (lf 3557187619) (lf 3557187619)) (lf 1477229060987322376) (lf 131407143297191)) (node (node (lf 1318945) (lf 3539301) (lf 1318945) (lf 1318945)) (lf 106115288719541) (lf 5704933443) (lf 8523735119))) (node (node (node (lf 1695889) (lf 17047716032) (lf 1695889) (lf 1695889)) (node (lf 31339370061861) (lf 1105937) (lf 31339370061861) (lf 31339370061861)) (lf 69823350956091) (lf 122610379350219)) (node (node (lf 47830836371475) (lf 3227941) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685025453) (lf 100065759117336) (lf 12685025453) (lf 12685025453)) (lf 11880072519325024026691) (lf 193520221224992)) (node (node (lf 981886983818403986) (lf 3408201) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568025198314593337380) (lf 16644571200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 120410282221763) (lf 136904835899561)) (node (node (lf 2886000675) (lf 3342703) (lf 2886000675) (lf 2886000675)) (lf 106115288604825) (lf 102762089264516544363790356) (lf 1144045712696787118))))) (node (node (node (node (node (lf 548899) (lf 202317522370664) (lf 548899) (lf 548899)) (node (lf 1351843) (lf 3482023) (lf 1351843) (lf 1351843)) (lf 9150449853405433594024) (lf 121510599237781)) (node (node (lf 1695903) (lf 3195139) (lf 1695903) (lf 1695903)) (node (lf 89464347826477860678582308) (lf 11275395112) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956063) (lf 122060556427418)) (node (node (lf 84023517546404981246148614) (lf 3375401) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8707709976289488486564) (lf 119856968712216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630403) (lf 1925351)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 125358553464916) (lf 103916265447589) (lf 103916265447589)) (lf 981897982156300482) (lf 1925227))) (node (node (node (lf 565253) (lf 13651140118578578735154) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 3408255) (lf 95119098552483) (lf 95119098552483)) (lf 103916399583387) (lf 103367511432038389123694614)) (node (node (lf 1812127763) (lf 3293449) (lf 1812127763) (lf 1812127763)) (node (lf 8560081976655523119240) (lf 15301927012) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117047) (lf 139103053766861)) (node (node (lf 1253401) (lf 3309873) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 128654135607336) (lf 16040468655) (lf 16040468655)) (lf 954875284410613892) (lf 15906709733)) (node (node (lf 12684861589) (lf 3359063) (lf 12684861589) (lf 12684861589)) (node (lf 93696104730989123407855654) (lf 16644784218) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832771277) (lf 1071986469458493610))) (node (node (node (lf 79790579942186610048679940) (lf 8523833435) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 12080021509) (lf 56628003282983) (lf 56628003282983)) (lf 11658617006051033448476) (lf 729173)) (node (node (lf 29139004497941) (lf 3195157) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204361732267) (lf 12080783412) (lf 129204361732267) (lf 129204361732267)) (lf 35738356260913) (lf 6376054815)) (node (node (lf 6789122479188201341064) (lf 3359035) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91880723694654925561987088) (lf 102266795671606) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118211393151171) (lf 13208400238713586106406)) (node (node (lf 10805829787) (lf 3408225) (lf 10805829787) (lf 10805829787)) (node (lf 31339772813353) (lf 17047683198) (lf 31339772813353) (lf 31339772813353)) (lf 14966972619) (lf 1135037413930598572))) (node (node (node (lf 1679517) (lf 14093884496544365527102) (lf 1679517) (lf 1679517)) (node (lf 127005875298467) (lf 15435874309) (lf 127005875298467) (lf 127005875298467)) (lf 139100905971885) (lf 51133398278171)) (node (node (lf 6641530511650192507012) (lf 3277083) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094042157) (lf 15436226662) (lf 4094042157) (lf 4094042157)) (lf 12953575601) (lf 1144036915530088606)) (node (node (lf 120407194837147) (lf 3522881) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840803) (lf 126456320278586) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 57731273498665)) (node (node (lf 2214830105) (lf 3506535) (lf 2214830105) (lf 2214830105)) (lf 106115288719513) (lf 6107586627) (lf 69826438291535)))) (node (node (node (node (lf 1597573) (lf 202317522337840) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 3391859) (lf 1351717) (lf 1351717)) (lf 1531963) (lf 120960776315028)) (node (node (lf 139273) (lf 3293443) (lf 139273) (lf 139273)) (node (lf 89464347826477860678565896) (lf 12214919222) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705583) (lf 1810525)) (node (node (lf 118207768879251) (lf 3506473) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259887) (lf 16644243480) (lf 4228259887) (lf 4228259887)) (lf 6778560579) (lf 1925283)) (node (node (lf 6241394717) (lf 3342667) (lf 6241394717) (lf 6241394717)) (node (lf 103366442524836) (lf 16913170516) (lf 103366442524836) (lf 103366442524836)) (lf 5167996997) (lf 13355992209000642732106))) (node (node (node (lf 1613957) (lf 8523800679) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 3539327) (lf 99517413531813) (lf 99517413531813)) (lf 855787295844155546) (lf 122609976533143)) (node (node (lf 5570256915) (lf 3260685) (lf 5570256915) (lf 5570256915)) (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 140200551866551) (lf 1135028616763703500)) (node (node (lf 84628054252200188107210772) (lf 3473717) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226791) (lf 100067638165556) (lf 12819226791) (lf 12819226791)) (lf 1026937276964839556) (lf 15906676901)) (node (node (lf 1302559) (lf 3490135) (lf 1302559) (lf 1302559)) (node (lf 93696104730988573316399126) (lf 128658162139236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8707854109071898132676) (lf 7315742765))) (node (node (node (lf 368657) (lf 8255135803) (lf 368657) (lf 368657)) (node (lf 56628540137507) (lf 12482723845) (lf 56628540137507) (lf 56628540137507)) (lf 106115557187741) (lf 136903762043093)) (node (node (lf 83417800140907063963435012) (lf 3211543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 35738356162593) (lf 69825364451359)) (node (node (lf 7969822190145161576584) (lf 3506491) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751766697) (lf 119858981978166) (lf 106114751766697) (lf 106114751766697)) (lf 1035941177349128326) (lf 15638257863)) (node (node (lf 10671579287) (lf 3514795) (lf 10671579287) (lf 10671579287)) (lf 31339772715033) (lf 16040845519) (lf 7449960551))) (node (node (node (lf 385041) (lf 17114718399) (lf 385041) (lf 385041)) (node (lf 8486322021408760414342) (lf 2031621) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298023808194401697948) (lf 50033349713947)) (node (node (lf 1237015) (lf 3522847) (lf 1237015) (lf 1237015)) (node (lf 7315365933) (lf 2031761) (lf 7315365933) (lf 7315365933)) (lf 12953559201) (lf 6376103969)) (node (node (lf 102815008776339) (lf 3490115) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834773) (lf 139650460008506) (lf 33538661834773) (lf 33538661834773)) (lf 58829979639883) (lf 860261)) (node (node (lf 106113677893785) (lf 3441003) (lf 106113677893785) (lf 106113677893785)) (lf 136901614297241) (lf 51132995625029) (lf 140203773485263)))) (node (node (node (node (lf 1335443) (lf 958547) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 3539315) (lf 55528357404707) (lf 55528357404707)) (lf 34638576050203) (lf 1761367)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (node (lf 128105521160359) (lf 12886007872) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608588390430) (lf 51133398294605)) (node (node (lf 100615985488019) (lf 3260715) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468971) (lf 100066832859176) (lf 7449468971) (lf 7449468971)) (lf 5704884293) (lf 64328745918501)) (node (node (lf 85837127663781805736280084) (lf 3490127) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846777897163456660) (lf 126458199326806) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 13355992209000575352874))) (node (node (node (lf 319495) (lf 7986798647) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 1106053) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738222026805) (lf 122060220711062)) (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (node (lf 58827831877675) (lf 2064519) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 1135028616360984732)) (node (node (lf 84122774184073) (lf 3408183) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (lf 5839118407) (lf 130307497435301)) (node (node (lf 6375612447) (lf 3440987) (lf 6375612447) (lf 6375612447)) (node (lf 105015642742935) (lf 128658296356966) (lf 105015642742935) (lf 105015642742935)) (lf 7449731147) (lf 7315693613))) (node (node (node (lf 630829) (lf 139104060407996) (lf 630829) (lf 630829)) (node (lf 88859811120685952352403462) (lf 14227767301) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021045) (lf 136354006221012)) (node (node (lf 117108257235091) (lf 3408153) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053937981860438178) (lf 14228267092) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208975238779568176) (lf 140202699612375)) (node (node (lf 32437673631771) (lf 3309885) (lf 32437673631771) (lf 32437673631771)) (node (lf 864788446778294416) (lf 16644489270) (lf 864788446778294416) (lf 864788446778294416)) (lf 4765294601) (lf 16040911047)) (node (node (lf 14966579351) (lf 3424613) (lf 14966579351) (lf 14966579351)) (lf 35737953443865) (lf 14027423888) (lf 8523735143))) (node (node (node (lf 9961593105864873607174) (lf 17114833089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 22542605918217) (lf 17046683653) (lf 22542605918217) (lf 22542605918217)) (lf 35738356244535) (lf 104576584825608357357895706)) (node (node (lf 47830836387863) (lf 3457315) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992683) (lf 17046839422) (lf 12684992683) (lf 12684992683)) (lf 5033730115) (lf 1585318752055656480)) (node (node (lf 837756402579759250) (lf 3162439) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661720085) (lf 125357211287616) (lf 33538661720085) (lf 33538661720085)) (lf 12175328519692063703115) (lf 136904835916005)) (node (node (lf 1335331) (lf 3309933) (lf 1335331) (lf 1335331)) (lf 101716973658265) (lf 51132995510293) (lf 1144045712696983758)))) (node (node (node (node (lf 1089541) (lf 974899) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 3219847) (lf 55528894308389) (lf 55528894308389)) (lf 94905178115550791936065562) (lf 103367511432038939215151174)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 128105521225897) (lf 14362402902) (lf 128105521225897) (lf 128105521225897)) (lf 106115691405471) (lf 12839352759550854397980)) (node (node (lf 6715326495144419672198) (lf 3440943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91277957943850287122169894) (lf 117659019165736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 97926681115943859833552900) (lf 13134604257418583777316)) (node (node (lf 14832345243) (lf 3424597) (lf 14832345243) (lf 14832345243)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (lf 13758980293) (lf 130307900137643))) (node (node (node (lf 1368199) (lf 16711884985) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 10200743941) (lf 1368103) (lf 1368103)) (lf 33539064504349) (lf 48934106603545)) (node (node (lf 46730922074131) (lf 3326223) (lf 46730922074131) (lf 46730922074131)) (node (lf 10994520702001000833058) (lf 10201735192) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751483038) (lf 8523604059)) (node (node (lf 119307280507017) (lf 3522871) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362477615) (lf 128654940913716) (lf 4362477615) (lf 4362477615)) (lf 56630151012419) (lf 61029808136231)) (node (node (lf 4228112407) (lf 3277149) (lf 4228112407) (lf 4228112407)) (node (lf 855785096552431766) (lf 16644915306) (lf 855785096552431766) (lf 855785096552431766)) (lf 12322920488879339946054) (lf 139104127639725))) (node (node (node (lf 1679505) (lf 69826438225983) (lf 1679505) (lf 1679505)) (node (lf 100617059377319) (lf 14630469637) (lf 100617059377319) (lf 100617059377319)) (lf 106115557138589) (lf 1794139)) (node (node (lf 99516339658901) (lf 3522841) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703019) (lf 14630920282) (lf 3288703019) (lf 3288703019)) (lf 11806208974138999439392) (lf 140202699579599)) (node (node (lf 50031738740763) (lf 3408193) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 116560715481146) (lf 3557187603) (lf 3557187603)) (lf 1477237857080344584) (lf 1071984270166769830)) (node (node (lf 2214846493) (lf 3359079) (lf 2214846493) (lf 2214846493)) (lf 101717107974313) (lf 5704933395) (lf 8523735087))) (node (node (node (lf 1302663) (lf 17047683264) (lf 1302663) (lf 1302663)) (node (lf 26940786647049) (lf 1187975) (lf 26940786647049) (lf 26940786647049)) (lf 35738356211759) (lf 122610379350171)) (node (node (lf 47832446984211) (lf 3162407) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906250925) (lf 102264782405656) (lf 15906250925) (lf 15906250925)) (lf 13356277955) (lf 1892581)) (node (node (lf 981886983952621714) (lf 3424585) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93091568025198314593337364) (lf 16913006656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 129207314784459) (lf 136355080093924)) (node (node (lf 3422871587) (lf 3375473) (lf 3422871587) (lf 3422871587)) (lf 136902151184553) (lf 102762974726248130400632852) (lf 1144045712428351662))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x339623a8483192a292a2aecc4b0aba32f24c1c345051d157668a8a5b17f628fc1fd8653108603bc2ae8a4b192a30f423a8c5b19c915763b080ef004a008424188331906290c1a2828f120e243c44f889b1446260c2ae88649a1b038c6864c838ec21df43bd8d0b14c6299c1d287d71906336a68ccc3713a5345668a8a5a9a2329dc6888d1787f6194c0718c2d0296183c37081a503e534565fd8a3f1a2729cc6878d118c8e295a687c653147228cc00f80e31866183a686c04b0299342e3b0877d0ef6298c5338cdb0fae27644318899145534260ee814e97f72fec5374d078a761d02676ca33003e21244238845149e297c5358bef191303740ba80b898e30d3427848bf88960e3a2aec02700421572449c077112622fa5fdc64d01de322407c8a4b18e2208c40a8025004600846248a5317f6291c1e983811256225446b8cec97f731245298a391466007c64a83e314e621d453b8849108e21145278a5f14d6115c627858307220e3c68383d717de290c0ba80d9045e2fea683c023004207ac36281351997236444b89c90df531c664480f9149619340778c711996325461e8c4b07ae290c1318a6708ea29cc43a8c5b14ed332e6658a469a0b33a44304c478ec2009c010877b14ce20d46234d0393be28944bd4c718c9a31c46444cf39056336a670c831004e0084483890f113e226c511898310ca18742b04c7198e20084011813511b2225c4e48a7310ea29dc36286fa991319340778a5b191233cc6708a4b1466007c6248a5307a6291c65d8c9514ee21244238845149e297c5358c4f17de1b542c181750d1933ce4118821102a31245298a33004e00940118021003e07ac09a88d711b2225444b892b133a27241c08601148e295c3278c2d0c6a1ae42e586f70d1e183430784ff01ba0074385854e991319340778cf31892294c1e683d31912292c52384751929322665d8a77079a0f5c5258a431912316c5334d01997e17f267fc99d1442271a62dc82f004e00843b48c5a99fb0e0467dc8250c0132d64be8cb499f324b420e8897129533de27f854e99eb20bc3f3886099e7312c52d864d01de009c011802103d604d446c88db112e22644e489810df615762ae86b919e314c431b4cef87c6210a676c1eb026933ae0ba843292232274488490b9436242a674cc5513a5339e19784be99cb299c3aa863499c71dd41474ce1879a312a66fcc6b18693376364886899b7009c012872299af129c63e4c4799ae14ec62389e699b31f5c3a04cd78ec208fc1318a6719ab14ec3a34cd3992e295a668c49b0775333e257842c999b1b14418886499970f4c6254cc990c2331e62a89c4998b00940118021026a0dec661ccb711ad3306197808a997f267c37e8897139132f653b8cbb90ea29ca5fecbfd144532e665b895e92a708fc61e444592a6111265bca21125532d6013802119671d842b24cb192fa32be51089d4995b2f9c4834c3b906630ea46ec9cf11b932ae61b89c499531f843a54ca7926a3296512895c91c328744704ca3994629ca301c8650b7a218a2fec5fd102e180a45bc07702ca22dc471ca1f11c5328e43a8a6e994311442164c9f8fba218264ec4570859325e0138023192d326e29d826314cd3266292806a992f17643004c9587c60eea486c8991219324e36a85830d193246290860c991f1f0c0354c8d98aa24a2645c64f108532261f68c86983b30745114c8784c60ef2642c7771085320e4ea8743190322544f04c7f8d7218ca63ec3dd077531ee1c08933913a24ca63cc46300d531de510892b070131d61ef83bc98e7226c4d14c7183d6312a637c027004a008439189d5112a25f42b08c6d8a6218d2635c60118d32764633ca07134131961c08c63934631864e7893098bf25f462eca211339316e3eb856510c631544bd4c5987f2210a62bcc07125d31565128a2298a7286c5014c518dae18da481c5390e810e1650c890286f70dec40c8384928f227c4a34c4f947228cc25684ab011531361ad802500460dec21b8c4b94a6312643d8a72988f1584622c89b1305310e2a1861f0b7a1d02620c9ab143628a261fc5db14ad30f61f183bc987729dc43b8a72922f239c4fd891698730d641e3824907021d1c4948c37944a277a61ac8290a361c8a619c0e307f621ec42a86ad0d560e5c035822f009605340a881c903e530c606e860e985f11740354c2d8c9e18ca094c359144628a444f88971252257449c837f09b204a41d44c2b86160afa614c7ab0f2127ae51289ea984f1c2c00e4c258b460be40354c238b461a2a610c287183f277c60eca25120d306e162842e9833040407f8c12982f0e9c3a18c159276279650389e49827093c1288bd797ae0022608c0bb0bfd303e25986e110e530362168c0b83b21a1a604c1750d0d301e44c89d8980b03e41d44c039042205428d863d0bf5300612483a697ff269c5fec89f13352fa6004822117d12fee3458bf98d4e01aa5fbc45b17c52fd645b88ab80b2222644488aa97e71f3c3a14bf1910600225f7c70d0e1e00725f6c0cd17d700245f4c059110628744544be7944a24d25f2c9df0e812f8e3df87bd00d52f862c18bdf8db61a125eec44b08592f6e419848d10c52f6641a874097af01dc4438a1f116d2f5645b807697a7045431a4bd190a2184a5e7c0e30c212f365d8876317712f2e5c6863b1735) (ReplayFast.packedGroup 6 0x32f613182aa98f3119463c4cbb8ede2ec265ac5a90a4d328e2d4852c99371dd43b78b2299072e543b18b9698df1dcc5da4c678eda1dcc53486ff14c9313e1ea80450269312e5cf864f172131263b287731649311e35f8ba698671a343428637016e1aa40bb4bf98d522fe2518c461072124ae65d892a8c33194431a455d908e34a2266c98118ce1802265ca07130113262468ccc820f0c4426e400194de00046248a53099620540778027004a00840838a4707a2290c264876110761df4531872313aa22544be85650abe1904298863514b513260778a6f0002132c1e18c4914a6041c52383c514960f445218821103620545fd8a3f0c32296c42186391946132453b899b0d8a227c4d3861f19360ef2083ca6f0002312452984cb078620545fd8a3f01de28e4519801f099a20ec2ae8a5b020e19045258c95187a311c637455d94de000440a84cb18920f0c266876110422fec51f8027004600845188a571a26157430044cb94de00046248a531046205401380250046132c3b08c4b148e0e044958c33125d312e5378001102a312452984cb189620f441d882117f628fc0778a391466009c011801f189e296c320860114ae038c0a68cb50095313e5378001102a312452984cb189620845fd8a3f004e008c5188a571a261802625c761004e00944ce89a11867225444c890913b21c8c53187770efa299c6878a42946300045378bfb147e03bc51c8d1719da29da265c4cb099b29bc0008821103620545fd8a3f004e008c42186390caa194c52b8a5b0c02266c44f89a7194629dc42286c514d6187c29d870714cd132e53780011892294c411881517f628fc012802300420fec2018a4714860e04495889512120d1467143a5847e0ef2000c3a514de000426584cd148e20ac5318a730efa21ec52183d114a5133641d80ef1866295c4148a7314c621d443d877714ee294c5338ce50c8e316a265c3c317f628fc07788430c72195452b882d105234945234001874a29bc00084cd18961d841e88a430efa1dec5318a6719b6275444a8a0114e621d453b87d7105e203c2658d0a899b312c1e18bfb147e186452d88430c7213244ce8895138e29cc43a8a771a3e1b1426686fa8c332fec51f83a18ca6210a000ca47074a29bc0008c4b0786186441d876117f628fc0778a3914660094010801f020e292c61e823f0742290c1a28289121222544ce804b029a038c52b863d192d0e863208c46820f1d841d0839f0796290c3be877b14c6299c29d8cdb1a321d1a000ca6f1896296c53783a50786291c30c883b17f603bc0008a31098a313c5258107192a2334442894107b209cc41d8bfb147e03bc51c8a33003e31be025814f029a06840e581f2989f13143b08bfb147e03bc51c83a10796290c3be8a6319063444637461997f628fc42186390ca6296c6908c4a8abb267444a897d0ac9132631c865519a50e96537855d148e2fec51f83a51026205c416882b14ae298c539865510ea21ec53b8a530c32296c36284c910861df43bb8a4314ce190429d8d0f0c3e347448344c9804a00841f784031496290c2648c3a989b1ea4406461994a62fec51f865501de28e4519801f185a1864421877d0096053c0a681a1039a07ca30cc0ef185a1ae45fd8a3f004a00841f784031496290c69484c9868a288c44f890719c50e9653783a5189615745238bfb147e009401186410c32195452b8c97189a268c44a8a731136271c43a893114ee0dec68f86c509921bea30ccc4f1496190430c884314e621d453b88310ec203bc012802107760ef423a823f1a16290c670828a997728844844c4f8aba291c012802306b20e04494889f144630ec65e46198aba291c5fd8a3f004a008c1f784011496294c1ac8839070224a444f8a0d144632ec53b8d290c32209a61dc6c51a510e96537855d148e2fec51f80ef14b6194c69683a51876295c626889512fa009c0108cb3108531360138025004624ac4ce8cfc9877009c0128023004230b431a88430a62172c3b0856112fa22544958381189a0d6452543a58c8e296c0778a6f14ae30b435c8bfb147e194c696855d148e210c3b080250046008462783591a560e045298929125621e461d889f112a29dc6418a231212290c43283a50515313e52d80ef14de295c6168bfb147e194c31a85cb0a621d84013802114963134495889512fa157a626cc4d149e313c1dd4d2b804a008c1ac83811252227c5118d2a9a5b2fec51f86530aba291c077802500460fbc2008a4b14a60d641c08929113e288c3198d2b8d7232f4694c83309062192693c6c5199a346e620861e9a1b286c4d5455d9a1a15745fd8a3f01de190468d865514ae20a4692ca7314c621d443d8a7714a6339462d86ff14cd346e2ae8d0d0c822fec51f80ef1a2a30cc52b882914e6298c43a887b0eee29dc68d8a5298672fec51f8a391466007c071860f186629ca691cbff0c3d347651289a69a1b312c68e855d1a4220ec3b08bfb147e0fec0778a3914660094010801f196a290c1a2828f121222544ce8c971a1a295a65ac7610efa298c66d8caf1969348665e8bfb147e0fec0778ce51086347e32a8a57192e2ff46664d1d8c82157268ac3fb1085343e01280210ed6260a2aecbfb147e0fec0778a5b0ca6210c68a855d14e621d443d8d0f14ee294c52b882914c61ddc68dca6718b6)) (q (ReplayFast.packedGroup 6 0x373e04b8095022a37361f7814e9b97225403e80790d461ba26e4c7cf0e81371e0778c6c9b8b0d641be4dbb817636ea69ec05b00be1b5c69e86b49137226c4e64dc381de18d26e0c0dd072936fe08a86189b7b101c071840a9b77142c3084d8f9056087c38f489580be016c6c788950dae1ac26dbc7a3086535e64308869109211d44cec42d159d225657b8ad70d721a3c44a489f908a35e244ac6471b5627144e3889f112a288c4ce8db710262054414886115c61f443808aea9b6f36dc57588450fa2218440e882f0bf62b9c28d86ff15c536de6db870115c6146c2fd881d10c21f5c6dcc70715cd36de41085fb0a361c045714db58f521c726d9c6491b6307ac37b4daf81960e026d6c2490e8536ae32386f49903092441387431902283a6d4c4831a52369e1d38da5945224e650d89389b4728a46d0ca1b13c5367e414821f06fa315c61a4d9d945a31cc2fd4d9b822a053a6ccc05b147a045408d80e89b2f062c37b489b9022226c5044d95935e273c49e4d93802e00643884d91935228845074c2794fe28f43848c269b1f2bbc03e807900be016c37588750d6d348e6918d609b1b087c1bd4d8b808a087c4c14d839072360a6c4c3450519361e05d80cb07222b1a6c2c82d1a41360e07c86209af735ec1bf4d81868a20226bfc51b0bf5341657b883115d6211438a8d049afb17642fd4d7b9a3a24a26bcc7d110c134163628d049aef1a8c3424d058f561f44682871e9ae333a438f489990ea2bca392c3ed07791c6e38a8aeb0c7202ec38d8abf1ae22b5c4148aef0ca62b6c2ec851b0c02268444c89d90f561c926b9c46115a535c632a8aee9adb10d442b471b8e362bca6b0c5d90bfd1c6e38d8d3d90ea2bba38dc71b0e26017c02e805b1a7a1f2442b86070d6134f65758af7108a1c6c09387130c7201f403d805f00ba016c51e8aef10f61f2456987d110ae07ac347860701d2005c00c80b505ae1624218868d159e1ae437b8cc7130d34462c4868c8e372bbc09380bb0e2a18e403e805f00b628f438d8adb0c9e352c56b80e91052006405a85891a221c944ec8899134218042fe85db0d1e1a2c56f4d118f562baa38dc12715e6344438d4967945e136444ec89d12cd3446575807d00be016c51e884d10962b3c56f845701da039c3038019016a1624345471b95e62bac31c887b10ea1c6c5698af7144607ac362889f112f271437d48858fc21d0238dc87515ee1f4441886c510c11c56575820f0e2a225446b89e115de34446b68d3d1ac22b0c10f8ac7110a1c6c1c74885841e3584561821f158e2b4c31c805d00b62b3c6b980bb1aea2b6c4428abf0caa04ec56b88290bb2146c300899b113e28346a78acb071e0eec44b8470910b2b4c5618d73017635d456d820f00f601e402e805b07ae35c407780f9071e2b2c2388885077535d631c8653157e07ac02283d7026935ce10783929ae318e46b7c045026135b65778d6d07fe0fd4561821f158d35b66888aef0e2a22544f0820f15d63584561877115d61c5444a8aef140221e457b8d6b8f5635a63e888069acf0d841d44d618132025415182ad047e1d843bd8bf315cd3446577820f013202546888ad31ac22b1c10f8ac307fe359641d82ac9ac30fd41c7846115e534463b78aef0e2a2254500820f15d61eac6b08d111abe2b0a6b1c3e3071d344640e88130c72026404a82ad1aba0fe42018acb158e2afc41c8adb0c9e352c6888ad69ac31eac6af8ac30ef62b9c3e788069abf0d144084d5d813202541f682ac9ab71f843a14d598a321c726abc47707511c5638a8aee9aab1a3c28586129a6f1ea442b49d584921d1a4c0c69d115317742ef8bea8f631ec428e871c8e2b34dc561821f158e27544ce820f15d61c5441f88a915b6193c56b877310523532454c63911522b5c32a8abf0ee60114579839301760e3c2308ad307ae07ac09a88db113226042b24d538f92215a6a8c935144a23526a6c7ab0e3922a641485d90c02220e05d83928e37115c57947159a6e2b0c28d8ad70caa2afc022850f0a32352c56d87190e2a1c6c10f8ac704260874507820f15d618e444188a9159620e46a6838f15e6115c5678d4f909a0d844134d4d87ea35340f58ad29153195403c8a7f07c60e4c1c780dd02423254579889780f601e46a7488590ea12fa441c655157e2b6c31c8a7b1472023440e88250bca00244418885115201640f38d4d157e2b6c107807b00f229fc44b8acb07260e3c06e8121192a2bcc6a7c4e310ea115c25f4897879e03e409988d511b2227c44b893514060eac13a88109a9b0f0c1f183f515962b4c07c834502662044629cc5311b1352e327851b15ad35260f280c7025d221e50f888697eb2fd403b4d478a62188a6a2cd030ab5350e29d8d41900e27fc5f2ca25106a2f9269fc359075134de1078d371a7b20fc5774d3b8f2e1e442c985729a73078c24084dc9a6f026404a82ad10762bba69ac3f9055934ce2ec8ada9a63031c1bf4d2f83d61bea696c43709b134ae45480589a4b087c61a4d138d721afc6894d218bb2347e06585fe9a2f146c38e4d138d0a2b7a688c0cb1a1f31ac38e4bf1910a2fc2685c53b0c3d33f6065837e99db146c672c71d18d217ea671c2b7057a19d4338815b02c215c42b58bea99c3315c38f498788fa219a237ca1d130d11b6237806508d9334e10183b50725) (ReplayFast.packedGroup 6 0x3e45814e87847e0a92742cc411b053a0e17a842a9d031f344394e7f906e093c3a14e7d8fc2218273dc2d3085539e628587229cef08cc45f4e75866e08fc1554e738d7218c2738c6d710e539be0e3819903e139b67328b8c9bab201c4efcdd513bd39ae2f08b848f8f01dc45a88a08f8b1f1403487c69cd30d1c03b88b5124125de50e89769ccf20bc3eb87429ccb21ec5c74e6384c60ee2730cd71113d397e3b88d809cbb0d84246841c9cb72f6c4318e5988fa2d2272bce57106620e45cf4e57969a20c45ad4e55968e20e45b04e53977a20c45cb4ca580ce01943e444bd83aa076461644bb897a021425d49a7879a07ac6c184d9194a269a728c4950da62192727cdd917b5393607c86450c45392e70788629c9307ac0974e478d5a1aac0354e458d861bea721c4eb09c60ee2720c06700d211aa71fc1d9097d38f631d8d7c9c770e4c1c781a701d138e62528111077538de1e5836108ee0e9a672c5db0c8e3392507ca0f104d330601f8cc09c6b00ac01786109c67191c2ed8d7e9c630d6c1ac8b469c5b20b44158b869c4f193c3074e25843e38946c74d919566022a6a7c8391a9e36446c148b5943a22d2712cc5706f9388628085889a331d0468c871c9c33209c6c8861e9beb00ac01786129bd321cc25088809bbf22545774d8780ee040c45d89fb11a535e61ad837c98bf17ec634872297df12bc1e04a2390ea2bda4ecc8351bbd275e4f1861e912b2bcc43a8894933b1d8c28d855b18be17ea44ac68f112a275c579899d0d462b5c4ec8af70d8a215449f89d715ce1f5c4ce88950d8a20d451e8a7f10c235e44248acf02ea2fba4eccae7106a2bac3e7887515ee21143628861144628944e289d89ae70d646024c278ec61c724ebc70713ad267e50d899e93b32bdc3628daa93af2bac57988950d1e21d457b87d1108a20c43628861127f288c51289c5139924d650d89d6912b2b6c44a8aef133a361c31b893f0ca62afc31c8af30d462b5c03c805b147a29fc03e805f0d1e309c57389351c46388408f80e90e0614245718e19186524d644a899d15b62bcc5778d870c6e309c57380ef127e194c55f86390d462b5c51e8a7f0d1e2fbc380811b01662b8c56588291a961d946f48837126a30d410789d9158e0d6406583c9075237d42fe49d995e621541ca493593a627645128a07126a26842fe85fb0196209456383a907860f346b983909c4318dc6138ae70ca62afc31c8ad700f2016c51e8a7f00fa017c7118589023e03a46198e2515c638664148d4b0eca1c5439189d9140e26842fe80cb158e0f8c6ccc4570721309e03e805f184e1c1c7114d8795b62bbc49f8639133a2bcc3518ad714fe01f429885070a9e1c1c37f8aeb15c620a46a5876f0f56156c658871c927f2bbc5798875147a29fc56d889515de2674319893f02362bcc3188bef15d61a8c56b8dcf157e19246cc8af701de215443d8ad303d6386423a83b310860e446c3874f158e2b9c1e9882f1c4204bc70eca2911b3286c46c4e1980f2016c51e8a7f00fa017c70c8e2d085605da49fcaf7112a267456d8aef15e618c4298863300f601e4565883310f62b4c260848310aa24fc42187610e9e38746dc8ae71c1f389c515493f95ee2b2c41980ef0786383c1d4893f12d228bc70e4e0f95960d641b08ac7159e0fec7074e2f8f4a1a32716cbef0a0e34424bfca1b12fd386603d805d147a29fc70c4e2b81ba0e42714c969127d389e4f287409c4b28f453f87050039388e00c80b71a2138866dc8e1f908a218a70eca3d14fe36e44318849108a2b3c5758bef02ea1a3470dc7a5086536e63eb87d11b7137a64ce807b00ba28f453f84751bd22bdc2468483159e2b4c228842d085605d470cc20d17de0b5a707c07914fe047c05b842c933b016c02f86b1133a2bba6f8c21f0701377e30f874113c727944d649ab9c0a258a4cecaf313562b8c6f88adf112a016c51e805f10aa21d443d8af715a6211c35f899d15b630b470789e30c6214c470b8ae70a9214a430880b30272377c1f180e69c2f1d8c4178cd91b4621924cecaf315be21d457b86bf10f62b4c42a868f133a273632086f4933b178435f8847138e273451089cf136a28b433a8ccd02a6267270acda310c1278e70786311086278c4178e1493c71d842988adf0d7e211c4328a291436278c66c8e158e9e2b9a709c3450f5620424d5c9ab15e5384623a83b8933b11d423e899c935726ac5774e0f88ea01e402d847d159e10b40bc80b70c6538363e88dd9113d382e1a28e099456381e4078e05940e28124d5cdf115be2254347887514fe01f437f87030a9e18c456d86411355380e3b48e018c8237fe29d855a98c334f430f49a3934631841bf4dfd88fa218a6fdc7d70a7637e668d88609bef03e41e68d83090636541d44df597ce266a6f9c3a918320e9a45cc8b900ed37c656f805b00be1ac435a86390d1e2bbc3278adb10ea26ae57b88310d76178437a89c9139a286c4e789ab145a187c44f853b1b7336e45754def998e1bda6f6c9cf139937ae00c81751a2137a644c8aee9bcf1eac38f4de583d6360c6e5c6f71a7b34744e2489595e634f444a807d00f21a8c3724d3d9a7a372c5794de38fae21826f0cda30e91377e03c8a7f027202cc08f4ddd8fae376e4308dd9900e375e5118dd5944a27fa6e9c0e302a1374642183e910f9))) (q (q (ReplayFast.packedGroup 6 0x18d2768c1d702453b3e2e1809a9d9b07ac37c4d5b905e356a765ce771cb238944178b529d9311f42468b489cb321947128e589d8f389444f8b549d831f3c3c74ea783a605da38dc71b15c539de5ae8d29168d3896419848d10c933de5898b2d0c9a33b6022856299b32d9c5a98361091a106a4eacb2d177a2d6c41b89d49953173c3ff8ca1810a1baa373c02d00560e4a371c6e7010e1b8a55dc08300fe1baa55bc1d702412ace41088230c4236541d54aaf8c9a2c3a555c77117612a9e103838e809702540254aa380960542100c3610482084c15e83ab040224ea54fca9b162e0f3457c4a9b87ae0f2c57e4a9781c2183a549cb0701f22d3a547c61103521832545c11b077529fe00b8a7e950f2e6c3218b0e8c37186c1d54237840a08da541cafb07de2cba53fc0dd14fb0e4c1c88301047119f62c2857f0cfa14a43064a7586b629861e88a3d843e0df251bc4770796135a512c837144928ce0f583d709bd08de17a8236944b0d8423b83cb04920e9c510cca709ad287e3b38e24943b20a46764a1b8ec6336250cc82f1951007652e801c942329645084a0f94aa283a506ca4d1419281e53a8a0693f729c44fd49cf94f2273a4e1ca6d138526f652489bc937329044dc49b594d226d24d9ca65136526be52289ae933329444cc499794c2265a50bc49b1941022e51e808a932b28f44ca49939476264a01dc029007500c651a803092b7007c4ad4a15805a39da509c32119ed012e014804a809300a40244047811e00cc023408b946e022a00ac0150115004e009808a80230044045401d953e0072508ca9b0039283e54b801c941b2a3c00e4a07956e00724fdcab30039273e55d801c93872abc00e49bd951600724dcca83003926d6555801c93672a9c00e49af950e00724ccca930039265e551801c932b29fc00e499394fa0072040c081003901fe03f801c8083010400e403f807e007201dc03b003900c6018801c92b728cc00e40838106007201ec03d003901664ad80588013256c0044077938601da447c9c3111d26364e1898c914f270c45348af93f622ba448c9fb112122364fd888c9117286444548fd943223f2468ca1911a1232650c88c8914b28644524991943e26f24c4ca1f1311244e50f8912918f287c46348ff943a23fa466ca1d1199246e50d891a91d7286c47540b1943602c24b7ca21141d23be51088ee89fb288427e48c39442230a0cbca21032d25b651089b4929328844a448f9944a23e24b4ca2513650bc64b482f0918325a446041c592d2071245ec969117922ce4b488b292a325a44a848df92d2237a2dfc9cf0b7d23a64e788e892d7273c4dc491f939e26ba2cdca070b3508065038200904f285c413491d942a209a48dca11104d23e6506882691ef284c41345eb933217aa2dfc9970b7d166e4ca859a91df26442cd48ed9326166a27ec96b09f923ae4b684fc91d325bc27e431f923e0c7a178c91d05e1230e48d82f0840323dc10048c191f208020e2c8ef0389065e4748196917b23b40cb48bb91d6065a058c8c1016122ce46180b080ef22f403b48af917601da02cc8b300b122b64568058912322bc02c400991220022447c88f0011223644680089117222c0044df3906e37ca671c84d19c52676414899c987320dc61c4129879204a26fbc8391bed367e3b98d9e9b5320cc6d44e259056389262fc82918bd33b63b28cec988720d46214c19806a3062609c03718253a3e4198ea69ca320cc7284e4d9072393266cc82f19b135261e98d48930f21244c344c990921322733c7631ccd38e61f38e389b1f1d9c6c747b190521ec2082c035020907b604881ec81a3008c0684bdb90922f6a1a3c093068d088e0128222844b00941124109806a0422081c0350205095601b825484a700dc1294257806e095a2a2c0390a89011e0108046819f008c0674e7785ea3a3a6e7c3f5117d33de04c8ec0996b0fc473b4ca38ca6373a615c04119ed175e0178cb48bab00bc651409b813617522a6c0410a99154602085508a9f01042a7452b805e14aa025c03b0095174e04d85d686af026c2e940e78056039a074c02b01d103ae01580ea86a302641a8435581320d520fac09906ad025e04b81f4809300ec02442df85be30aa0f8c09703e1047e01e811e824300f40904123807a048a135c03f04d5049601e81248a4f00bc29340ed805603b21a9c09906a507ce04b81f284df00fc1374271807e09c2136c03f04d914b6017852c8a5300bc294452f805e14ba11ec02d047908e60168238847700b411d4237805a08da737c0971cdd3a460158e909c43167c7104ec58efa210a6a3c3ad075208fc4128d470ebd3b0e114822f05ad3b0617983529d7f07ac1e984d89d7b06ac35b8ebb80d211ca75ccdd710c53ade2c185d09d6b331c37d49f1940e27c2759c79f0d1524b650d892c93db28844f64eb183a610b2757c0bd025d3ab6166842a916b22d403b4eab85f20b5a28fc5630aca13d428f4ea9863a0c6c1d34ea7892a3a9636588649d47064c1bf48b180b2270c4584ea18d9a178430f4e9f80860cdc1564e9d8df628165028a0713953a6e1ac883901f20f241d58d950c493a664518887910e0022444c34700b222244914973943225ca74bc0bb06fd3a564128d829d271eac5c54e91816a066c0754e8f840a08f2746c2d708553a2e6eb88089d13) (ReplayFast.packedGroup 6 0x1ae408a86370a622ac4537899f203225fc36486cb0cbe21241ad9053138e25243ef877517aa156c471851702ca22ac21e841ca03b1b1435c884906b6252c80e843f083a2f145878b9b02a60454343868d0c6e1a9c28285c50a9e1c1c2c4501d939225844a586c90d96197c424835b20a610dc1e884d7083a0cec5588bd511c6059480e8c632031414e36486cb15621f7c829502b96fa40ac58750578d8a2c3c5cd8fd388ea3d541f38fd2a0a722d482950558c660454587505391e23d8a78fc7df1e3d4146248848f17a93ca61b08f28a09f07ac26c504d958e004400a80131379412e0dc80a702c941261d58b5aa08f070c3618bd4a08b1d9c391418983121072495c21b1f7a0ba4495828ea087004c4d750418996156a81fc6d90daa128c6c8503d802627ea819cb5720662c3a055c6250c3e02ac081503b813e1794310503984360e0a81bc8f3206b07b437d50338d721b147b48b9aa063193c32a8b049d5f008c0108bfb02613316247848d09220d6c36486c50dde22bc5ea8cc511ce234c45582e3083e05947fe8eaea05f2d2c581901f170540b608a814ca0570f9c80a50299262237409850279af23ef41088beaa04b17940538620a047148c306502191ce059280fc6531ecd40761ad8faf06fe03140b2501b84223ffa80cc5df018a17fa80bc9e511ed405623a86c51eaa2e6a809d0090d921bd2804c8b520122f52808c7d71679403e3e88b3ea01b032409a500b8a62156a804cd2b1fae221a803c98917a94016171841ea0071b147da50019f26347c7ffc5dd0bbe221a7fec0a702113fee49784cb0c92011428d85649e6321243bb8bbb0fae092479888629ff322d45ea88b9111634ac7c98fd69e0f12447834ff7925232dc62a8ccd10ca2e7435c86530c663fd408a8b589feb24dc51383a910ca03bc63f4ff392120a1a7f8c4371f713fbe2ec8b9e9fdb2e0423b8b5a9347268c6b04feb91f2274c38f4fe982ca10727f3cfe504ce18dc36a8fa89fcb099c2a58fa89fc7146c3004fe1811e024c1474fdf82a61a1a7eec77318693f6e188831b050d3f6645a8bd51a563e4c28e85fc9faf177428885fa9fab0d6c5588aed1faa24a45f3894707523c14053841c9fab0d6c7d7837f018a2ac45768f051faa24da782c3a91d523c140824fd59292107445b841a9fa711f45be4fd196fa3f3e514892d1f5e0d6c7a68a2f113a289c4a4847d086e3ecc20e841b1af20dfc0fd80c502ca2ac44728fbb1115328e5658abf19462b6a7e6c51b0e413f2e52a8be31f813f263e88b989f8f1f5c5bc491782ca245c1604fc58fae3dfa7e1c7d1175d3f063e88b7a9f7f146c2fe4fbd887a086c6bc4fbb8bba246a7dcc0cb1d7e3ede65c837e8ad311f42b488649f6b17643104fb3886e078c26c4fab81f22be22b4ca29125a3ebc513894906b611f421b8fab083a106c6bc837f014207ec0b288e511ce23f44458891044a145434d85690f6a23ba7d8c5d912353ebe1ad843f1f5b03341bf4fab945e22745138949145224b41ad847d086e107420d837f09ae02840b2830b1ddd3ea600a8011007d3e9e3c885930f2d3e9647189130582107c05081649f4701142b24fa18f6a201a7cfc7bb1c413e7610f87209e5728bc44e8a27129228a4496835b08fa10dc79549c180b2270434f48b7862e22da7cdc5c71c413e667ca841c9f2f1f445ed4f9592a228ba7c9c69d0d3622aa7c8c3810be717cc3914f8f8fae2f6a7c6c211043622a27c5c4cb11b53e2662b83809f0f0f54632c0cb18ca347a7c2c1ed0df13e0e2ee85df17e13e0634d86f49eff2ddc3bb8b789efb1a446714f7b8c9a1bd268fc6491a3d3de635c8f7781de30b27bac7a910213dce2f4888a93f301644fc4f7189ea1512706c7ab1c193dbe5728aa917e93db60f581329ed728cc51b8b1307de2d6a2a9c5530de936ee6578cb70e4636ec1c04f698ca23d9e08a86329ecb179c4b74f6383da1bf27b0c24704862f5a7afc43706fd3d76328860c9eb714c46df4f598d261bd27abc34509ad3d5608a83ba9ea70d145194f518492356a7a7c5e90bce057c5eb4f4d804600941c04f4b8c763c4e7898a2c9e9333fc2fd4f478fa22efa7a2c94b136e338c20d4f438fae3d066648daa9e7f34f44e64f3d8bb237ea79dcc4110c13ce634885fe9e6f333475f8f35913a28ba799ce25091a0f1c1248f319b4a39da797c53b13b13cb61a283d109ad3cae1bf841d1d7e13640c180a10362059406888c911c93ca624683a89e4f1f84792c96f1e47289c4304f218f5e22aa78fc33d101d3c76248848f17e93c6e068888d11953c660b08bea9e2f024437d4f15972a1aec5d04adf95be00540088013132d3c4e6f686f4944b0d145124f118bee0e0a787c96913d6338c3c84f0d972220c45c14f0b976a20c45ca4f099092213c5d54f07891e361a782c8d111713c0e7128f0192de289a77fc1ed112223d277ec00912f13bee1ad896e9df31a6c28e85fa9def2ce435d8b369deb2e1435d8b829de71a4437a4ef1933e26da777c8e317a93bb64c485749dd717843104ee99dce396253ac43714e93b9e424884716c53b964248e589dc33b84771c6bf0d8a2e4a770cb9f0d762eaa73bc361074d396672c8e769dbf0b1c3d34edd8dbe1b8400a4edb8ee22c6a76ccb6916f611dc20e4ed781ca117c1c84ed581f21892769c041007a)) (q (ReplayFast.packedGroup 6 0x2d5c1f38fb517363d5408a84a31fce0ef2802ca29125a032c1c0821f1eb71bfc5d84d978bfa180434d8f8c818f22ec514897f125a21241ad840f1b2e1ae435f8b29178a2e9c06386a3200a1a1c09383d520d2419430986390a1642126cbc8bb10920d6c6cb8b29174e421c8448bb91e663d6c5ab508d8682203a7adcb0f144e28a46d088490ed61f5c4b785e10e823d6c5cd5089a10e2c3c514893906b621fc8448b9b0ca2423402584e916ae12341d480ef0c6618d42e585490dd207340a480d721271c2c4fd44e98ca20f9c08a84e91ea942363288b2907860f1c5ab81151eaa012c274c4e9029d42268448ba69e0f1a5478350899092289c1ad85e112dd421e5948a29125a0f547de81271a622e9c5768a6f06b61dd4557897387aa17b45168ded145225fc49680451eb23e8c37a88ad0a161a3c4b986130a3e37c605d8df0a0f711f483cc4371d7d41562e586e89b2f2f1432f85ed117628a44bf8939125a0d6c3518b2914de2ac45769087161e41545ab848d078e0ea41d380ef048a1dd46cb8b9b0ca21864307860d0a6202ec285855f04ee0e026cbc775145224b41e38fbd1e5628b46f68a2b1c0a04043208d97211a40d43ee907aa0ab22ec5949087161e28b46f68a2b1c0a28a46d0840f20aa2e6c83c8bb90ed61f5c844853b101e09e43a450898ed62bb4537865f0bda1904514892d1f7a28b46f68a2b1c0a365c8464f2b90920f447955079a0aa2e6c5768a6f1652197c2f69079211227344078807068216644e090918c82423e4e6818f0df5423640386f5211716644e04d97945a37b4514892d06b610fc7518d9706fd42263e8905ca10f22ec5768a6f1652197c2f68a2d1bda28a44bf892d024e0f546988fbd155e1bd43ba8fa30b2a270283cc7751651415635186510c1e035c070860d1bea3da436a81150c6a13fc83c8040a0771eb44034f0782b619d245dc8491176415202bc84910ca124424788610fba22bc47a847d03da17848288989118e227c712835b1e0e407402b843d04360e0c068800502c240ec2ba89a912da19ea783c5e10922123c45788f520a211f44249035115627244e386931a1a25b433a862102c23c1a842c7751f45420e0228560a10341a4345507f83a61a2a83ec1ed20f722bc47a50799d4e1a2c83bc70f1c4141d67d190738b2a1bd2838c50b1f4541be13283b8a0d3066c05a80e6917722ec424835b081e1ae435f8b29178a2e9c5388aef0d461a143438153018e218c802906716fa1f445df857f0b0a31e442b905317c614a40cd8612a0cf0d6c21b8ebf083a417e4a4895ea00b1afc5d386c517361ae48198b0f078e19448328cb71fe9031e35c86bf174e1a8c34381530d8a2e6c5768ab10d922124246847d10be41448198b5716fa049c1ea8775200a031c31c863320ce183a802c35b087a0d047de892f125238144a390051011031e3ba86a315da2bbc5388a6f20d224bc4988e0511ba417c06381e7189d417e45588070b1a417a834c3d5024e1a8c3438aed15de29c45378d311156163463c80450eea215c3d48807140625fc834506d843e2eca7b8c0450ac63dc42b2506b807200cc2b150698ac61594298850b0c6e184c833c11b0336039a832c6a31bea183430786870d0a02ec0cd80b502ee14042cf837f010e01e421a858917c6215a751c35b1d45418e7b48b72a0bf31e469b48b786b60dfc20e841b018a06f445b48bb9176311c82f8b8ca0c31a445d3505f90920d6c5d390578c8e176c7798cc59236272245dc8bb198a415a829c7bb10ad3a8e21f8ea2a03b24c47eacded0df533166628b2899f33e4c5ea4cc59faa2e3457683d50d921b2c35c868f0cbe21241ad8a6f15621a1c0a98cc510c61f7c5ea8f93087a33e47de4cc5956229bc34d869d07aa1bb4364884910be41447c9843d1f7a24bc4948931068238144a388dd198a20327eacb8d0cbe3f4c57686c50d921b2c4248a6f15622d5c24683c717b63f5421e8f930fbe2f527e9c6ef0d8a1ae4347884906b62c3c5cd868702a63a440258fd3203a2df421b841d128e25741e884d8a03b04541f381471f0f13a47aa48bb91762d5c8298bda9adf22d447881ed0c8e1bf44e4899f1272406478248bb8cbe407445d8b29171a0f544248865092221841ad8649019635bc5378ab10fba4144471905f087a086c7de8f871252177c7ff8947056a107c02a8164a0bf2ac453783d50c92032c6b786f51392267c496900104220e0245dcb2911762e32698c35b087e34c245dc3d5109219240658d6f1176414c4314ff186b63fc2829c7d70fa2414a82ec707177d406e1ad82111ffe40047fec8f9133535be048808f0dfa04d446c89c89177032c1ea86c906b629bc55890511176267c4968d1f20360e0245dc6c90d96123c55888b911a2032c32483d50d8a0e646b7843f03ce3ebc45d89311ffa23740974d6f8d721b2c2478a6f15621b145cd89c9019619241ea901311ae032c32483d5024e416c0778d6ea0b71974319501386b6317465b90191f7a0e041089012a03b40745945059808e158a80ed01d20af212482ac861113e1f5c829cbbf0e0e2ee280ecb8d0d722124141905710c60a065768280850718e482a8bca85031b1435c835b203a24b44bf8b0f1736045431b853120a610fc0668faf07060a0c1408562a0a7414c262887ea0a740743628b9b161e) (q (ReplayFast.packedGroup 6 0xfbc4218ad31f8a087c0258fcf017603841c18fcb1b3710d442b868f139a1be46cd8b729f9f05440a681dd022a1bec3208b729f3f03444628f6517e137c66fa80c710920d6c6f8847d086e0f441a2886509ae1ae435f8ee112c22c1c61689391ed203bc1d48b4e9be3031c43d88491be13cae23e88649beb031c43d8df5145e227483d8b750d7e2b441ea8a29125a3ef4698835b1e9a25ce326877512e537d61ea887b1bea21241ad886510c6180c35f86cb15422b745ba843720f6419c3ef8961115e24b44738d3106fe02f40b24df590f6212423e8df196ea1afc0c4c89f202a2182096c0c70bda0d6c32f812d1bea3e7c5148a27145628b4795892d127225fc7028ded16fe3f3c5888655080206245ac83c7075203bc421804b1e6205346f88bb2831319544a48a7315e2197c2f6884906b61dd484a8ea3211a012c81c8807211610fc0c45039939a1be45ce8d9b83ba366a7e7c65f07aa34c47de8ea314e62bc42f687751f9e193c5ce86c521323dea7e7cfcf0d1e19340228f7b0ac61ae436285310c622e727e7c60d0a1619347d14f9f9092218c751c7d11f9d37d6096865f018e17b4424835b10f61a8c6fa8863145228ac5168f2b126a24b449c8e051bda1dd47518b010caa183c30680bb1f3e2d241e383a707020dfc13a84351a6e20227cfc50b0caa0fbc421909720720e0c21a88570f521ccc7ce8b769d471dd45688a530cbe17b41ad840f07aa34c47de8ea30c9e2dcc362909913993a8e1ea81270d46183c3069065017641a41c0837f0d16087c21a85c716ee3e7c42b4df58d46031c43d865f0bda21241ad840f1d46418c6fa8a291e5624b45698b01169219541e3860f017603841bf8fcb1ad937d63518df510ca333435c90310d0a1a1c307860d0a0241a407080d702ee021c83b807ea0c7197c2f68849081e41d47959062a0eb1a8c4328ccd0d7240c4343860f20d2038406b83ef1fa705dc0e881cf07753a8e063887b20c61a8c32f85ed10923cac833886502a61ae4343412d818e11d4246847d1fa628a45158a2d125a38146f6812d07860f5484d8b5916221dd483a8ea3212b1ae436290949d4740e41ad8ea3087e0e0c0c9909c9d470f54588865514e62bc41ad8ea307aa2c4432a8b7f0786203c37c833704fa07742788435070602ec02581509d47197c2f6868f2132183c05d8ea2a0eb217c83a509b87aa11f41ad887b0d462c043ba86550c1e02ec8319039070610d4844c857210b1ea4403503984fa203a751c35b087a40e2096c0c71fa628b46f68a2b1c0a289c4a48a2912fe24b423e848d08ea42245bf8b5905061dd409686b90d8a217c5ce90851ed22c42096c47d16fe2bc41ad848f092211d432f85ed109204b483a8ea3213610fc1bf909d83161be284dcfbd06b63d347c28807101e1be4479833703ba22ac27887ad086a0dfc6bc82111f493a8e7de835b1e9a3a8c84cd08b100d41d6588848d16b22bc455a847d091e124423a87dd116a23c47aa8b9d0c8240d68479034825b11f45bf8af11f7a0d6c7a684750bda34c483a880f100e0cdc84586f50df2077409684f1086a0dfa83acaf1156a1f7482888ab0c9a1dd483a508988fa0d6c43d86a31d924224580865507de183c30688430176425e1bf8381086a087c42b873316ed4226351877506b6418c40387a910ae10d41bf80bb0c1e184c31c9070a0c71f4480a4fd388fa123442490891fa61ae4362885f20c621ec5ac8b11212b407c5ce506390922c048318e5aa11311f424684751092049c7e986b90d8a217c8428b7f16e61a8c83f5085824e21ec1418b59173a193c61686311086046c298876120fe1a8435280e70c2213fc29487770c9a01142b183b9177625ec11f8c370e9141fe71390690d0d3f4e4308fd3113e40563eb8b7b200b1c1c5bc4fd390f63f4644f8fcf8fae2f04623c707177522ee83f868485070fa4140c87b16b1031e45d8a291b42031c5948b8d1f9e0f0c1e383d107aa2d5c5be8b0f1fa21ae43628c47202a3f4c5cd82830502401484a4fd1961e2df45c68a291b423f445dc87d7210a42545e55085961e2df45dc87d7145236846869095173617646854fd1971a28b46f68fd1174e40fe3488daa9fa32c3c5be900517963f42815c69d019a3582802caef211240fc7aa4fd1961e2e345168ded145234345cd8fb501de012c32b8d090df53f3e06388bb171a289c424835b1f9e2e9c2ed896e9f9f031c5c686471176031c1ad8b29178a2e34514892d1f7a212432f8fd1210a1b2c3649005161e1b145cd86b91f9e2bb45588a6f1b42421c5ab8fd320560a0484a9089822a0f9c5778a711eaa18dc71c83bd09463f92843c6c90d9624b47d78fbd1272267c1ad848d074e09041228bd51f264064804500595da2ac45378a291b4224b44cf80cb200a0e045dc82110ed61f5c8008bd5048e1d0a842cb2910922e3432f8fd1145224b47d78da106b642145dc8f330fae2d5c8438b0f212a42245cd509587ce2ca45dc876b022a0e943a150899092289c2ec8efaa10f2bb45588a6f145a37b4514892d133e032c324837f070210d410f8d97176217bc68f8f270d1e414c5df45ef8bde1bd2842cb29171a0d6c8028647161e2e344248b290cbe3f3c7e88a29125a3ebc7de8aed15de29c45378a2d1bda343449c835b1b563e4c37d88f303da06bc24881b30752) (ReplayFast.packedGroup 6 0x28b46f6827d207e2c8213ecb1b109211f44328a2f113a41ec57c8a29150a290c560865f04fa2c7c142865307860f1458b901f022a1b64025814d029e06840f9428586b610dc424847d10ca289c4a4841b145e2274514892d1af23ecc170856884fb0d6c7d8412d818e015c595840f025a1ae435f86c516422c7c351864f185a1a1c30781cf016e41a40708176825b17b402b80c7165621ec58d847d150a290c42488651452289c5168a2f125a34346f6889d20f62be432a812d164209f458b83ef00963f2c58f8f691eaa045431a84bd20a909f61ad8849086e11f44a4841d02c2056c20d83c51b520dfc0fe8f9e825b28bc44e907b15f219541ad8849086e11f45138949083a054c351868b0d0e183c30685010b8e035c710870f135d015e063805704fa2e3c096887c85070fbc1d0412d94e62bc455a812d1452267c46c892d12fe0a0c3238775050a2c4484a8b59078e421a142c64706b60f540658d311f46313c1c085170dde3e3468f4283945a37b45158e051452343449c84c514e62bc41ad828316221004751804b0c8e1dd46d58f81101e1bec34e834103ba22ac81b849103663ed45ce8653029e04541428b5889d3176430f4283945a37b4514892d133e29cc5788ab510920d6c1ea80cb0c9234c42f7412d898a29cc5788ab510920d6c09686cb0d921b141418b11212a2d6424683c717b63fdc3ef8fbd1f5e2f547c98d6e85071b1436486cb14e62bc455a88490c920a0c43187df0fae25e2141c6490d921b2c5398af1156a123c42f90510eea25ca096c4c514e62bc455a884906b62194712886108ea12442478b5905061f7445788f50c8e04b45888f5509d22e7219ec117077509f6424835b10f609f419e847d086e0f441a284d712c2257c4ae892d129231541bf8d791f7a107443288630c06061410881bd0d7e1f7c3e88aa115ba3e945ea433d96e20cf45ba48f1945a37b46d5433d8d7e21241ad905684fb0cf44788a2f113a3f3c514893906b62dc4580827d0d721b145b9901f0ca618cc7648b4901de0a161e383a884fb28b46f68a2b1c0a28a4686897f125a0d6c6fa8d9707860f1c5a48f630c8e1dd46d5880f100e1a3c142827d0f52215c2b284351e213d8e5808a9515a21f743ef804b0c8e36ac37d869d03ba41f40d98fb516e63cc608a8653029d365e5688a53145a37b45158e05144e25245148d0d127224b4424835b1f7a3ebc6cb86470eea36ac37d88070d1e3e4c3d4903710ae06c421a841c9b2f2c0454a8ad114a61f743ef8d970096191c37d81dd03663ed41d48b731692373608a86531b9937d658084750922123c76483ef1e622b4452986470eea36ac407869d068237d2798cb01152a2b443ee88af11ea3d545b9863b206937d67c990369b2f2f544578f9311ea3e12478c65f10920d6c6cb86b90d961b2436288f108fa10dc1e8834510c6135c3ef87d112c2257c49689491f7a0dfc6bc841d083602840c28211122d23c6424835b16e2294c5688a9516022dcc80f86531d92396c5a486330fbe0f1c07788b517aa3fd41d488f1196e24f43238fbd1f5e37b47c98f629b2f21241ad840f10ca218472c84750922123c23e87dd16e22b4454a8b01116a0fbc3238f5511e22dcc274c5d9198a40d219ec84906b60f542748a29145628b4517899f125a38146f6889d1f7a34c47a6907b16e22b4454a80cb070208448008d970d961b245ea87df067a366e3ba880e9b2f032c1ea892d1e9a2a54568899f0c9217be1c08d970bde246a274c3d510920d6c6cd8865199a218c30186cb0fbe1f5c6fa892d12fe3ef46988f4d09d23fc453a8b890dfe2e1a274cb7115a22a5432488b51a561dd42744df59092258483d8b7114a62b4454a864912f3224c5ea80450eea25e46fa892f09963e8c2b1850d0a8937d606583d506b63ef480d83809be321443424d9b8922123c23e8b7114a62b4454a86490eea04b4364885f20a225ce4b987750c92032c1ea89c91406203c1a08f930dfa079c80988ab12fa13a2096c775008a19241ea884910c21f74828812d12e724b44bf8df109d3145c7d1412d8eea27245018dab1f260d04495881080af21241ad85ed025a366c55a8a7317521afc02b8b7f08fa10dc1e888651452289c517892d129222746bc837f083a41ec108815b02c23e7a02bc12d1b362ea435f80c70bda25cc58886550802015c5148a2d125a24e46868ded00963f2c5ce84e910862d6424683c71e6241b46fa4fcb8bc2190431086fb1a1303bc6844df5962229cc578835b1f7a0e047e580bb075205440a68b5903ba045437d86411739015e063812d1b362ea44b98b1108021afc5398af1156a17b44248e2510ca2d6423a8f55173a178432080571e0e423c4b489c492e71afc5398af106b60f546fa8a29125a34c47de89729beb1afc4248fd110c137c61ea8d311f7a22aa6cdc0c71bea37c4517889d1b363f3e23e8f33886e3cb26cdc5ed10f628a44968a2d1bda28ac702893910920d6c5ba8a5315a22c0435f86551b363b245a483c707520e9c7998fbd16f2012c3ba8fcb04ea3f144074fcb81de0d6c1c08d790176027c21f814901a2077446586f90d2622427e2c7d10e0e2dea6cdc6550d7e3684496887b07de210c3b08fc50096203c4038fcf0f5202ec7e58d9b07053f2e3b0821f04ea3dfc3a4853b0a622f4c5b94fc58caa))))) (q (q (q (ReplayFast.packedGroup 6 0x7340f950d78d8a3b92685c8351a1543563e78bd8a1a7088438f50d187f6433e0718390a19b20d431190cb93c61d1a864c8350a761db40228747218f340c2b150c5849203e441a853b0eda011472689ad1362243446f8e29051a04cc26783aca18715042a18bd6a183119c234806aa17f38a44134f6b8bb218fc7b550bd82da1a2a85dc6430d863b5285cc42d05ee10ca85bc31303fa0afa85ac42d08620cac75550b38ee21f4438e90b19cbe411e6578a00a07320ac81c9046a15f24d438f50ad87c630f41dc80b3095a0482855c4af085542a681c871ca14f0d7448d4be984322fa2852c82f1cce218c11f8e10a1470d744b750a187c60ee20e1c0391156070a631c37f18c617fa84fc3f3117d427636f87f310e5426e0e7811ea1331c2438589c2838716e40e18bd4a12f0ea418c83aaa12b178c2998622a11f098c1f682a8817b02f41af837e9933183c30881ab193130be76b8c2ea11b004c00a803ca11700ac0178614a10f18d42e58c2aa0ef023c2b250758bb619d2836c0b301cd37e63ee85371bf1419e46f89b0a0cb0cfc26b4cfd87a633f2831c4ff0a51415e3b890469f1b0f447c650499b42341a823c21f1bcd4106430889f0fae2eda81ccc0711ed40de7028806a06b024c40750279092123c80dc7df10c5323e3e08c8ea02b3f8410f8ae0a027145c2ad50019402201a7f8c039006a188a34bc6970bf53e36424847d1eae3cd44324f7187a22df27abc4371ead3dae06586009c1f19347b840ab81562d144248b151686383c43d8b3308fa0d143ba8f6b1f0b38244314f6b968a1f443eb8b3f0e0e2cf2798c3d703d61372707c0ab168133de1248e7695471edc404492b84861d0a378c60d0c0714042cf852884ef41a4309421188fa413a055c057165a2bd455c8a7717923e1443d8b81086e0f441a280ab04222ed410f8a750ee224bc65b8e05121a257c1478287146e28cc26f8f6b09ae010c18c8b5b162607740f48f3110222e7c3da87b71156411a108c0ab0d722cb443d8b81068a0f4421b8af5157229dc1ad8211125e24a44988cb71c0a2f9c68e8c7312be28dc51984df1ed6135c5ad8b1303ba07a40db86ef0de211e40258f310eea20447708b9f0d86411c45c88d104ee2e4480c90011c7a040c28b86231156155c49542778d72103c7c686550d461a1c06b80e1029e073c0bb421181562cb443d8b81068a0f4421b835b06fe35e405d82110c722a8c4b0893912fe09dc2f8c647172109de35c8b2d12e61844770850b0c6230b429880ef0eea157c67b82771ed24122108cb2d10f62e041e884371af208441ad837f01763ef405586b915ea2ae453b8f8d17223ebc30180c516263fc44b0895d127240042f8899f06b60dfc0628faf109a3eec70790270a2e17ea800c5d9173e194c80f863316b603bc6ab4ff1965a0d1457a8ab914ee137c26b8aa3036e1bbc23c8653173e1dd43619047201222ac44389a10a2e14cc8204f8d8d722cb41a28f8d0d463b8432786311546184429889610a1625fc3ba855a81572cb443d8b81068a0f4421b80ab176a087c53a8771125e24a465b8c07121a34744af828f050e28dc51984df1ed6135c021823f16b62c4c0ee84751e620efc5cf80ef0c823fc27fbc8a511593fc67da86211722178432a87231756142c6cbc6a30c1902ae596887b17020d141e884371b2e2e440558929196e34744af8a371466137c7b58b5b1626077402586471e622e7c2ec861f0a763e9637f8bbc8157365c5c8864710f62e046cb8b91015617c63808bc281572cb41e8843706b60dfc3018b130be20d1442680ab11f227146d540ab909a2cb41e884371af208441ad837f018a02ec3018b131f5e3ef457a8ab914ee1a6c7078d2b12ba28dc26f8aa312de078c32989a901562e7a2f8c0bb165a0d141e884370bb217c45cf86530dea3f445514d97965a21ec5c0834507a210dc6cb86391f4a32dc4af8a371466137c7b58b5b16260774025814f0c8204545cf4fa59b2e18e4596887b17020d141e8843706b60dfc05d89731e122eac7d2868f154625744b28ded1fe207a437c4ff187a210dc6bc821106b60dfc7f88fca95472cb457b8a3309be3dac58981dd15453fc62f68ab914ee17a42f3888d119619340684fa59c4e19045cf4d97965a21ec5c0834507a210dc6cb8929196e34744af8a371466137c7b58b5b1626077432a884300961ddc0a78bbd01de04545cf853b0c49365e2f68b2d10f62e041a283d1086e2ae453b835b06fe02ec7c6868f0d463c245d58fa503d2365c26f8fd1913a27427d2cfa51f96271437a4fcb86b623e27d2c3d1086e35e4108835b06fe0d142f485e7111a232c37a80d113a222745194f9f818e156a7c6c3450c26183c32a8b1314661dd44b0897f20e13e1602b8bc69ec71bd40db86fc9e23165c4034ea38bb617ea707c5f111f137d629985689b2f07a40c986f6815723345f88533015535be05d861299eb027c0824a438dfe1e0a4bcc6510c1d25ce351860e91eb167c345460387aa33f22f7c7e70a72383c67a45698bc6187a13ec761108504b66868626818f34744bd4057818e21241ad805716562b04542887b163611f421b812d163a09f435c86bf0d921b1458f828515f2194c80f8633162e03bc1e28ff5075232dc4a48e291f5e22dc5178862850b0f4c7f8427d90f62c6c23e884910ca) (ReplayFast.packedGroup 6 0x22c5208061005600a4007800d001624f449c891f12c228a45038c3b108e265c8a28a590c763ed407791670291041e2f98a5d22ca29e4362913d14aa29342418839011629041ac83c5147628d40158029003e18e48bc8a710caa296441685d9038e24dc49e893918ba32dc48f8ded12c228a488f8fb522b23e048b8886901de0404455814717aa077408341c7949a0d642f98a5d0116290489e8a5522f2459453c9177090620e41e28061005600a41d480ef028e07740f981c7227628bc44e9154a27744f403091790056022c5208029149a0d642f98a5d107229541e2916514f2120c1d480ef028e07cc0e381dd01fe0e9c8ad8a710caa29642ec882d0c7245dc3628a3b146a003c006801f0016132443489991d5210b48aa843512c224b4686837d22b2187c0fc913aa2cf07748b381f2a2f3003c006800b13f645e431c85f314ba459453c86c5227a295452684831072022c5208359078a003c006800b0caa100c4208a59135e20b42ec8c6722f60e9c1248a690dfe299428d821f22fa1f344348a2922ff24d4391517d8ebe14c43838e19108a29b28bdc93d1272247c5148d0b0c3e21a453485310f9a1d7a8bcc5f314ba459453c913d14aa29342418839011629041ac83c5001e0034005823f074e24e45148c3b108a29c44e184030e0e09ba8bbd1790396022c5208029005607548bb5179a27a17cc0458a4100c200ac014800b03e604948bbc149028e20fc8ae5175868a203a8b4ca4d0be6297441c808b14820d6489e8a55078a01840158029075203bc8b481488437110410d837ca2e712c4215517188820df48b7c2e509ad0b0e4608441058545a60ee81f30396459e0e391548be7022c520800f001a002c8b385f2a2ab44f452a8a4d078a003c006800b09b234b421a91548be744f40458a410be6044c03080290056052486c8632a20f194430845f381162904007800d001617cc8b48a108be744f452a8a4d22ca29e4241883300c207cc0458a4106b20f140158029001e003400585f3108a270c8ae86530e02441c0a4870714ca100c07789b5135e0ea43b3821f126e30e66578c348be7022c8b7800b001a003c89e8a55149a459453c8483106601840f9808b14820d641e2802b0052052407783a9126e24e4514886510c61ae44fd8caf227a022c5209107105a29e4526883306b2003c006800b080618c44d7853112de1f444e187010e0e29944da821f0ece17cc61c516f9482003c006800b22cd45b643a8472a2d70b442194ff79fee011a8b4c6511c6945968b29150a2cf194c4fd516590ea29c28b1c3330981458616884b10865457e16b8430a2bb003c006800b13f5456e41c8359078a120408083a89f5b20b42218faca2b31b4429b861e9a5b0f1423b8d2ca2af1f4470f5155885a26628a9c02b0052002c0a681511a4307240924c7f8ef6210a045c00f001a002c4fd800f001a002c503800b001e0034690801d0116454c86e8a590c92032c89e8a5503d629341e28a55001e0034005883b107e440c4d78345189e137446e89648117293443a8a79106644f452a8a4d078a002c007800d1a42007486e8a59105a454c1ac8fb90886110443a8a790c92032c0f5915501de03d4078808b22ae31fc37b5157905a29341ac913d14aa0f1451d8a35003e27244e289d1133e24b449c8c55113a0e041d38cdd09ba07e419f9008811728ec51a800f001a007c00586911f26265c31a86330b961ae436c808b06122f5437d8cc719b9454e89e8a5522a629328aac00b001e0034690801d21ba296432480cb227a29540f58a4d06b20f1409788d517ce0ea48a9c48321c9348689e8a55149a0d64007800d0016190c6908a11228a265c2f086bb1bee4392690ca4d01f2190c41c913d14aa07ac1ac83c51476007c41680cb0bb204bc46b88d518ba32dc5f38d1d1a420dfc1d490971f6a188c34d869d0882070a8a8c00f001a002c5034fbf8c963efa7fdc0cb105a3fea8a7c1311aa20eaa8a6c53b1d353f7610f8fdca29702840b1514986520b5a8a3c833092a03d41d45145805e00ac8a1c6a30c25450635f884710ca19d489fc47502a610b24aac89112a944f6007800d001644e44fd513b8a662f5a89cc00b001a003c89bc87b140d44d627b8572a26738a41d551318202188281cc771207144be228842aa25b11841ca512b90f229c2894c44b0855449e3e78c80a24b17140454fb388f63eca891c84909223a92890c5db0bfd33763ee8cdc831b13740c684d6a23f447c26c818f0316358288fc1950322358288ec7a91ad9446e19f8ea9101137e63688df8a2331aec4e6511784be128c1df511586360bb45fa511389060e9a6fec8491bf944460f386fca21f03bc0ee8146a21b3e0c47d8222a21731144b2510992fe1592883c061005600a40a8814d220b044c0f94ffb843e3fec1c0510380c600a4016910185520ab41918352a05b00ac014902ca05340a41c050ff868a28da87ec53b21a935ee41685d90c7e032c6bd8d82a1f718fc6fb50f9843e1dc41a290af12c2135a87bc839180943d60a8814d039207ca879c5d91a1634f46d550f18c7607ac69090ef99fe1bda876cc5d138e2732875c51b21d3087c62f50e7801600340078875140d439643a8a78a1c718ec2ec8d8317fe347a870c1f3038e436434350df8b8e1a2a86ec64f1c69436e7e884d8a1b3)) (q (ReplayFast.packedGroup 6 0x3400590e714aa00a4045802f005628448ae83ef1372184c0f5868f0a76281c8a289970bc21aec6e5861e94e3057c23d81c494b31d9c29d851b210528d6045800f001a002c4d790e714aa00a40168a35137a29c41f790dd1372296400fc1eb0196007c46b8c4e94930fbc4fd4a3b8a9e18da00fca6d14ca087c4158caf196e363c822837b07020bbc221801e943f10dc1ad8a1e8b2f165c5244a358016003c00680290116165e1f189fa803f29b45328a3b003e165c28a8a351a55439e014808b001e00340058a7987d227ea528c11d078101862f08060948b1294090402994e2002c006800f226e00a251aca35003e0d7c1ae8bf08053003c006800b005227ea373c33709ad04f607783a480c31b3431040298052439c53c40298016003400786e7137a29b45328a5114b200ac0148a4514ba44945208061027a20ec0a391030ede03bc4d79003135232bc692406180c200ac01490f4a24b291452e86c514aa07ac37d8a5114b2291452e86c5001a002c00786e7137a29b4532882914aa43c434e81eb019620c4045802d147628d400f89c9138a27444cf88d918aa227409780ef01ee0eec23a8ebf09ba3374220833f1fb12916007800d00161b9c4de808b14a2296452a802d14da299403189b9019607ac89289c913a223646d0889d025e03bc1dd83bd08ea08fc26e8e67068a29a489e8a44a24b2954007800b001a018c4dc81eb0dfa1bec045800b001a003c5288a590d22265c3478a5500c626e40f586e7137a032c01686b90d0e1a1489c88db12c604bc83d80ef13320eec31b81730956449289cc00f0016003403189b914da299426589e5227220ec881851b0ede3e8c4d7513994da2994007800d0016210c31885310e9e286c4da4a51801e00340058a5522ba459453c8a511372437452e81eb0d8a21f48a289970df61784418808b139227146868c550c424294077912b88ea0eea852c8470d9a2192816c5e10d76188209ec08b00c204f40f981cb077500b6007800d001600b450889fb0786003c006800b0dce26f452889b907a644e45074a518caa38d2031d02d011500b61e18a6d14ca022c007800d001629c437389bd22a22784513806314f200b44dc83d507a62914507913d136a399c3eb823f214a0ee4424849b133100b60318a7922a2289c4d48a710786022c007800d001644ac23a802d093629444248ccd003a40b6329902c805b0034005800f07861b9c4de808b00c200ac0148a5507a229148b4802ca2570f0c04583bb01de04548018a5c80c70034005800f078629c437389bd225629541e883d3148a290489e89b522f2022c030802b005212dc01683b703e6051a016c063005200b47b682a2a2f329b4532876501160eec1dc80ef022a08fc52e85d922ef14ec8665169876e051c0e581f2a2a30034005800f078629c437389bd22a226bc1e89137141d454653883c3001e00340059151226e440a801c831200545465368a65001e002c0068c5d195e20a41e18a3b146a007c3b0851b186a1c7417687b50dce26f410c83750bfa2604300513d811600a4016908f8ef6423a89dc7ef0db621ca3aec75d0c6d3db619283529d530f9c08a8cd094db003c005800d14e21bfc4da91510e0229b4017802d0f9e3db439c87a9227621ec52a91031d5226ba89dc02d005e3db439c87a90e0229b4007800b001a29c437f89b50f9e022c1f683e9135e2954754c76b068a3aa44044f6d801a29c437f877d001e002c4d7876122a21c0453689b50f9e21ec52a83451d52203a7abc82f01553aa6006800b001e29c489d89bd07a21bfc7b684750e0229b44da87cf011627fc5058c55113a3d5c4cc84af14f23aa44178862a1cb0cbc1364f6da27a29548a8870114da29c4045802f001e0034005802d136a1f3c8b487390f523db487283ed2205439611f800f001600344da87cf135e0d143b58809140636846ad90e49edb0034005800f227626f404583b907820f0c1f783ed01de26e44d783450ed6202450188d91eda38d452c8649019639227b6c639008a3db28b4d1510e0229b4007800b001a26d489e8a710efa26bc52a8761011645a441e83b8a2d30d1411f87cf10ea29e46ad916793be203a8aacc4f11ba243a8a9c33104d944ee045802b005a0f8c1c94ea9801e003400588450e02270a633c31918cd351e0ff81f906f9319e18684d68117003c006800b011627ea526c3650bbe25ba083c3851249022e0458a49005600b41c9883f020d17ce41c89391a1a351a0a4c4570729041e0458a49227a2954526802b001e0034005802d020e11dc4cc839508ae281a083c149020d071e31f8d828293022c52483c30dcd041e007800d001627ec083808b149244f452a802b001e0034005802d07260fe41fd89af137238d46338a59008a192c4b28ded12c225fc46c81eb026a3e8c2fb86fc820f022c524913d14aa00ac007800d001600b45388393072a0fec21a904f1371022e89e8a55149a459453c8483020e071c0458a2f113a45a2045c10701162904014802b149a0d642f98a5d107244f452a83c522ca29e424181c7075203bc0a481dd22b6454c3628a3b146a003c006801f001630ec4348815108e3aa48b48a07132e25844b29145125a37b452c863b14e2391437b840317aa26bc10d8f92838f041c8bb85f314ba459453c86c5227a295452684831072) (ReplayFast.packedGroup 6 0x379a02dcadb15ce01e41b5853b00f62bcc44a805d00b6215c43a887b15ee11ac6dc8a1b0d8a368c7be407b95ce1c3c02e836b0e2608f4565807b0f52363c56190c104e220ec6ae407980be225456587131a6646e456b89db188a20ac31c851b00f22afc3298adb0ab62bcc29d8ae70e0e21d4682407980be225456587131a6646e456b851b13ba24cc4ed8c4518e6274c61b882b06d618e403d807900fa032c30088250bb2176c56d8adf0ab63e8c2988ac3132a1c1c6a9871507052656573899515d61eac511499595ce1c4c565807b00ba1c3c3868995047a430411f82711cce046c6288af6a37346b43094d3393b6311463989d3186e0dac3898acb0c72017438d87070e1e2b9c11e8d330c9e195456d8abf106a14ec3a38563047e01148608ac29a67016c1b580bb105618e456b80ed0a36194c69986009597225402f8acb15ae18342818529112a2b2c56b860d0a06183c03d807900fa017c37f87010e0a2b9c2a78aeb0b1226543b487cf016a035c059868b157e18d456f8adb0bc21aec8c44def8dd218ca651c1eb1bdd2b2e6518ae310522b2c3b791b7a36236e48da4a238ede20a48d88af30fae288a8dac89915ed345e414876f1a2d46ce6dc889f10c22bac4248f7d159d2b2e6518ae3112a01ec03c807d0f521eac5798aeb10f621d442b87070e1e1c345698af7086a2b9c4ca882f1b722b2c50d89e5145637f45678f7d0d721afc6048ade9efb1c1c573882f0e1e1c344ca807b00f201f44308869108e11d456f81751c361a2a565c82f0a6214ec56d86310c6a1ae408d810f15962afc24183cd03d6259c4344ca3912a29ec046807b00f228e403e805f0e021c0c5758589194620544098817103220b45798ac710f621d45698af71a26227c5138a2b129225b470291b30f52215c21a8457159e11f420e841b02a61a2c7be8adea3671bfc573870115d61f3c3b488069947328c5794d6d82ea1a2a651cca3108621ec43a8ad315ee35b48d98ac29adb0f0c38286ff112a026404a807b00f201f41f683f908062b2c138904d157e120c1ac82a71f721cbc6b651b38dfe2b9c3b4882f0e022bac3e787050e06265404e8a7b011a28e41a2880f140627fc6d08c55110a1d0c44f85350a721b2c7b04ca38dfe2b9c3808aeb0f9e22543b087270efa2b0c579887b10ea215c5698af7086a0d14417880f1406282c6d0889d0e8643f45198249194546c628d8807208e1c728d7cda310c546b62818528a3571da48c451a98a0638d26efc96f126e30126a9c05d0dfe1c1c6ef843500be354c57951a78bc23c0485251599a3a31548ac87dd234b208443051a382a2053c0598124a343038c307519f88ca2f8a670c773043e338453a519d88ae10aa8cdc7ab0f1d186e41c88250c3546665a38b6f1ea22da28cbc3bd21ca0eea8cac82f1c3d28de23b8361146e417c20d519187260e3c0d39190a3270e3c22ac45308aa01aa8c8c30500d527f644989fc861f0c3c80d518f8ef631628c6cc370e81361631f8d84a31725ac51651898c8a3cba68bc7ab1a2d461e36c81710d0d4616327860ca30716b40d5806a9ee7179c7b95181902a1eb42b5878e9e1f212c787517d9596004c0088015141945ee01380250e4145e65268363111545a606e80e502f1437e86f8686a2cb18ec41680cd227233fc6b0515d957e004c00a8011137145461ac8839105638628a2c359078a0e9a89ec69b011544e60f4869d0ded44960ea8120a207069c07350e78f9e2cfa86eccf710720e9c1d4824901f22c2a67bcb9716c220dc67b50c181320254846c2a710820a8a617c34317e915a627a85688017002c617508b80164302841c00b2119323e0058c8e9933002c64c4fe580163f927d4c00b1f513f9e0058fe68103002c0404abb80162aea03fc00b00fd00f6005803c8107002c041403f801600fa769c00b1da5010600580409c8f002c7234e3b801638ea63cc00b18f12fe60058bf8984b002c612406b801601aa5f1c00b17c52fde0058bf69fbb06ac0cf842e9c6b16ac2944d458ed214ec6a290d49b97211c36688609b17168c2c44be980162fa2635c2fd06a52fa63278ed294db06740bb4a6985ea0b52532c1a503e129760cf817894ab0e441ca83f9047129264b18e051021290643d89fa946b139464e45978da6121c434408b8d8a1bd2031c51d0a2a2fa2016c6230b721882015c2471fb61d0a014c21d04262faa00fc21906ba0e02007c0f9025d00360658a548017003c006800b13f600a400f808b001e003400586490c76290400e83ef00c500a600f800f001a002c50886391c69007e045800f001a002c014801f1492290200fc08b0052003c006800b0b2e002c007800d003e29a40168a350056242c4fd800b001e00345368a65227a26bc3b88d8a937b073c090402b9392002c007800d137a284451a8a07228a265c014915d21ba297435d81eb005529e6366889e946b002c007800d011600a453c8a0e937b032c5368a65005a003c006800b137a26bc51a8a559056146c6358fdc946b29b4532821f105620941c0892f180e3f724dec00f001a002c04589bd0051007e014808b001e0034005801f137b0fb44fd402f8bc21aec30f402b8dee1a3c41f908a803f003c006800b13f600ac007800d001626bc8738a55005200b404583e307de26f400f89b8805728d452e8835001e))) (q (q (ReplayFast.packedGroup 6 0x221c0618159116548d608d83c0a467006409052318fea21ca873c1cf21cd48be3658bd4a45b07640e88686a45705b421848fb91fe23ea914c5190ab5452e33c8671037a452a913c48d06c20eba085c10b00fd48961578790a447097415452218fc2344a90fcb3106c22cba90ec5a10b11486e31d86bb0de9355e1e28d56a4332d9410f8b18a42f0f141e88b16a42b1a34342819f02ed484e03286b6a1cf02dc0bb50838ede146c323855a97db016c00890828b83439c59e45a78ec61d022cec5dd04322fb21abc3570d1a1a140cf85a70d6d0d5e2e0859d06ad484680b8dc8a41f19240f590ef1a3d483612f83b89c93032c1e98e48a2a3069c23942c3878a0d6431d85d90ec6454441388f712de482c2a18541126627944d4847708fe12047da88b900ee03fc60c888b12321d0c10c87cf05860df2905c5d90c76386441385430a8238a46f952098c7617643b1853b0a363e7c685520780b6004c00a8011140d481619282aaa4070cc47d4c05b1f5147e602d86e11dba004c008917d007e00f41e05179903e45e28d8c8292361449e3b59126a1f320ac87c50d784e6480a7fdc3d51ff5431632290c4a1671eac8595057898a435a02bc36b00ad3c9e4178f2694470f345114d7b86b235ea6b9c3c91ae51ece3d991f8910b20ac82b47f9905e22123fbc05b033601aa359c7f701121fe2357c6af00ce1aca6ddc82b1b7546c63b791b0a24f20dc89350f987a243e2901c8590155269e32189a6a40320ac3914ffb8ee63fea014c0250051018e0128062a18b0f2c86250f1905a43c2861c0392185435e41890d698cb20b4632405790b2015a793c8451e4d3d8601b8f609d8f212476351ff8f9e46aa8dcc8292371288e4188a2294b318fc52c50af905642ba8fec8352091432632290c8a1c720b48714d7b879235ea142c82d050941f6048907c956720e45594f6f94ce3dba772c40f1dc9396e4248e5aa3b320c48ec46d390621b4a6d7c82d1b5d3cae4248f2aa22720cc8894d73907235ca50fc3d1143d47ee3208e4484370f4410d50a79056429a85dc839217547e641590d2a14720ac8514d1f905a347a783c84f1e0d47de3238f80a3eb212c7b24ed590723b5287ec76921f946563f09194a14b20c485240619062018200fc82b003d406641690189f5f20b47d74e259092389253ac82b14e939764248e5ca22f0f9488b51f38b8a2bda8d4c72d235129a61028a68a13702dc84d50998e0e42628f8c05b0026004400a89b4a3df016c0098011002a283a4dec0b7137947b659482631771330602d8cc09f53004c7d451eb971e2f246a98b9ca3d3237c4d244a787ba129c1dc51e788ea218a8f2c0bb0721478e00b822d1c7537161e28dc4a3c3135437d518d905e14ec2ad918d12f5477e663808a9a2b194c68a51dd808a0f5c14751db8ed21f3c6ea90fca3b31b1444f51d7895e0ee28eac11507c20ef28e9c01701cd33e63ed8cf8a3a338ec38a8017232d473e32981509ad31dd46b451cd81960f241bf51cb890604a469451c981c6471e1fb83929a6b08cc69a51c58466470e1f8838ea383389c0598c2c8c37186c6c15133a26627a2838c97f20e246128dfc2050471255622b8856888f255422351bd8f8e011a8ddc0e3072946e6657871ca36f096c1dc4d6788ee359a74cc047018a3a628dac017040638ea8d9c359075527f60fc871e8fd727f43f550c18fba203a801c92906f93df600c80e69d73368c4344e1d8ee601141eb81eb068a1bec4e489cb121625fc702828f1f461c644084db985d20bbc26f4d758b321bf26b2c6c90df5357635f88609aa718ec8014d4b840608e2699c82b015534663db8d2a9a270f2c41984830ece09243a189e913ca38a451591131046218a682ccaf185f28044084c058fa23ae472f4bd9855a0aac101823c8abb1afc2ae4af78a0a153a579c33f17aa3e4c37e4aef816e1a1a575cd0d145230ea573cf9311452256419848303d60f3444a889695c70d641bf4adb86362f5256bc5e10d9a342a569c53b17b12b3e19f8c2e959730f426046d381ee1b4c3104ac787ca398a561c22d07292afe3ba8983808a0f5c4c14a7b8b7a201a51cc20f0e3d288e2418c04932b16143424899868a137a44acc5517ce21944118c0480b7016c577471b89aa204238ac393016638ea04cc5070a9d025617484d6811b1ea44008857086a135a03ec7cf0f56346203dc175086101e61f283ba80bf035c32d405ba36a016c57186ff15ce1c0457587cf0ed2017c03e87030b122b2c31c889514f6023451c882f108a344c43085ef145228ac5168da11c0a37b487e8d5b2076201c40786f50df62b6c57987af061a063c329887b11562afc56981e117a901762ec8f2e80b71dbc579805b15b601745738835112a21d457b8db90d8a46cc8248a2880bb016c56d87131596225402f87070e3646e456b88291132341202dcacb0c9e2b5c414805b15ce1c1c57587ab236d016e565864f15ae016c563805d13a6315451188950f522bcc42b887b10ea115c5698af7159e36e44178dfc80bb2b2c3278ad71052352c02d8ac7112a026404a871d0e461ea41078af310ae21ec41f883b10ea115c5698393055a2bdc56780bb158636e44178dfd1c3a35d202dc7131596026404a805d06d620ac03c807b0e0e1c3c02d823d1a961c8c10f8ac3107e359203dcaeb0e2a) (ReplayFast.packedGroup 6 0x3ae0a6814f034203aa9bccb6716f22cf483c8b0aa6df4dbc5cd53378e0a4cda9bbcc7910ad4dd622f937387ba0e3a9b8cb610bb22d7a9b7c83517714db65d78b95175a4dae29d87f8a6d32cfc10f8b26a68f4d1c9a68b9ea6cf21145e0536587e6433a9afc7e1177d4ce6382870b21be109442b933926be1b543879352a51f0fe49475363972a43f45d6536187f20e3a9afc01b0d0a15e4294402b86b200aa9aecbc90d8a2e729adc6c517294d663628b96a69f4d3c5cf5357977a2de45cb8b25176e2c2c8ec93559e6a4a429a9cbc9173a2f045dd9351a34a43f29a7cbc3177a47fc589534d905e394a9a5cce923b14d265c8863b173d4d1e41a8e52a68b1b145cd5343869e0c1a9a0cce90e394cfe42b845110fd4cf6212885717894cee4aa8bc4a6731c1436d86850af246b299bc01b0a554cd699a863b0c862c0a99acb830c922c12999c89d13b94cc69988839106e2e5a998cb4d106a2d4a997c42510ad4cb6385877ea6572d5c41c8b9aa653116c03553278fae1f4484c89b4a64b304c1d3503d802240f2915c45524554c8e19784c0a44f20cc91353218f5642a298fc1511d8a012a145c21f07a20a2a98ec9ed13c14c6e37f93198c6a18cc98bc5cb01314c5612387e50e854036009900ca627146c6578c5d0f62167661a90190bfa16742fd4d0f9052343a30dc9a9126e186a988d0df1c421a2a987cd7d0bf6176c5c952238452488a986c7ed10e54c2e08c8636a61319448d053078ca24c04071860f0b52391c8459305845e0e5a7fbc1e903d63fda24bc07712b2125a981c95909314c0607191069e33056c78c52ff8dc24bfa506c70b0e1228326bfc81d102635fa97fc6df1f514bf6086840ca16322143d590b0a5f7074c21981bf05ee0b5a97ccb2b25ef33b45884d6f8d1e35ba95bc269256d4bd601f83c0a5e74bb421952f18d22347a977c11507ce0efa976c32907814bae281860ca5d3097c1e052e7896a12dc00a52e58c222a3c07352e39dba4b8612f83bea5bb0fac96e4eab841a3aaa956c0150a8e4ab296fc28516154b7625b8111077d4b6e2a48040a56f0f0491a92b694a312dc52852c78a96129425192c6a5b30f9464352d7893610b296ac11b256d4b4e87785fea01b004400a89ce83cb079480652d1823618da967c4a519820f742518bed07794b1e00992c6a59b23f4456475d8dc204743ae52cba44a10aa964c3df1cc54b1e2a4854b00220102962c0150022004c00e52c387be321a960d2770e9e18da7f2c2691fca18da95fc68f1a6d4af615582a905f60d4a95dc3df24194ae6292860ca56f1c2c384803ca56b38ec074806504714ace71a8612a5630bec1a852af84d212d41dc52ad9dba18da0ccc147033207ca955c6df0c6d4aa6257887291f707e418982e111f54a9e66486f8a54b17644188e18a5471e9c10682d4a543037c1c8445f88be1174035529f9c4e46140d385ab00d54a76343868502da15fc03548fb84aa23ec112529b89ae32e41be52998c9e18c2756c4591d594a5e1ef9190a52b21344258b629e931a4428d8f4924354a4e25a92309c2b1f8470a8d5aa5230d14798528f84520e3a946c87b17394a2e23b841aa51310c40e88178889f113c226806aa50f215c942c45b2507116403552818ad62fd26dec38f1b7a0e528b7c49b07710256177809485d70bac8b7527f87960d8c1209112a4fb289c4a48e5ca4f705e403581d108b249e6164842aa33f146c2ad405b80b6467a8c1c05b2305464602d9190a327016c8c9400b80b6002a845c05b2115323e02d8c8e9933016c64c4fe580b63f927f3c05b1fcd004e02d80128023016c008401580b6005276ec05b1db9391e02d8e4698f3016c63c4bf980b62fe2612c05b1849012602d804880d7016c0354be380b62f8a5fbc05b17ed2976218842b03a2297293bc05b1f52004400a801300821d7a93ac05b0d4a1a8403552738bc21aec685527181c649be0d2860ea4ab0f84071925482af22b40ab88b8a4db0c0411e4a61903e204c530526b87d63d52934c3d30179499e38192658e0a27ea931c303072940f602d80152079364602d86db0dba3642930c05b24c21b8436f8010a4c3016c37086df00263b744fd525f8b5616b4309525d906e30dc4f1525b9032204c92cc4830751392e40988150fae1da47255257906e372460a83a888ab016c22a525580b6433c1c9800b0602494e0d58470a4a30c141818396a49f1c2438589aea49b016c0358bf90afa1a12821c05b002a410a8bcc5c91d631a346288685098f067c87344458166047a0dfc1d91d6100ae1e38249106e1d9c415821f0e46274c4ee8c3717ce244449987430e8e0e9c1d5802b050e0df41c085bb037e0b9c2638191116a11127cfcf9f0c4524261a28f3116220fec3b884d7086a06345788ab514e60924867838f171e083c41482871212241c6578c3717ce1c7c3918747074e1ed43db84f5115a208c8bc524b802e30f41f180b314f949263208d0aa48f20bc43492459b461d0a75cc82f0fae3ae473352438d421a2a920c48310d137de41188210d8a37da91fcbc9108e2ea291ecba7108e2f1a551c343154548ee91d87a6a1e718ec879523b8e1e0cac16a523983520e428d2c9e51456279c48f87d71062190436291a51a1548de3628dfa93c709243b68746916714ec322883521fa278c31241599156)) (q (ReplayFast.packedGroup 6 0xb6419a546596ca11f45bb54638c0614a42d48684a8c32db423e8b7ea8bf2da423e8b7aa8bb087c5a145d58d461752a2dc01102ed3e167c294598fae1f445db5457895a12ac903544da532513431a545586560c94183515f8956457aa29cb8d276e504c5d88d4d177d514638e8caf14022022a27c6c51731513636a8beca82b13040ec9414a8471c3ca114eb78db61fbc75b544b8dae18c2a04d3b3178e2efc5948bb928122d5aa24c2c913f5130e39484c2a86f2d1459e9437166d45365a38b1916de2cc45b38b6115fe092436286412299511e9c78bc8a88b329c948540d80321614a0654439b5651067bd8b02a77b2dbc5c893bd168950fe5c88b451702483c589543d971a2f1c4788864a8772d7c5c88057166950e65c18b91171250de29d8e4aa8672e2ca198b90a86b2e345b58b9b168217646be835b1ff950ce8ca8b88a86306a40d58394a85f0f7c1c9542d97822e7487e8bbaa8570f841c9542983aa0744a11542796da2dfc5a19425886e5062a11c0b900fd506e2d4941a8987130ca10c5a92359507e22f8390a837180ca0d8528a83b1a8c5e2541b80325032a0ccb6d16b22dfc5dd8a251655505e2d48528a81b50343465415810e0744710868ca827276c6398b8d1afa2e6a859cb2521662eb2a07ccaf273150360cf81d102ed130e39484c2a66f302450348f588aa0e52261d40d0986215c22c845b084a23d403544c3a81a4cdca0984c3245a180ca0785cf240d504ea0684c30666180ca075337a45a50342619337132a302434380810106109442b9206a81f1e9c214868aa81b1ca4a0684c3245a4f34a0980190022173ca075413a45a180c34581772823019c8d6540f8c06503c294540d8986180ca06540f80d248eaa06c3331dbe48eaa05c175140d50269df94079b464652a02cc091a661a12a01c0110b8e35b2a00cd6d13f5002e1ee800b071d4ffe5148da127fb2f045ac8bbb1ea22caa9fdcb8f105a2d0a9fcc6370c62194c84d519996ce466458c53f7a73a2f1a9fac5d30ba14fce5b680571685403e8078b448a03167c2808526a7bf18cc9ef8630a7e31f5c5b34cf7969a33dc58f53ef88be0e52261c72909854fb65b58b4106b610729f5c0dd01b611b4183806aa7c72f0c5cf8bbd27bb14ec2ec87cf13b14f6e38a83bca7b33abc51f48b397162e0c5a58b8911662c0a9e8cb7321fa2de29e1c35b086e10729e0d3a116da2e3c5a193bd905a02aa9d0cbc9105e2eea827c0890971130e99b922d09864c440ba842510ae34cc342904f093a12849f1850315754e7e1179360a09f4f0c2619337262205d46998685084a215c916904f273e4ef4260539f89624f02827c4af178a140c5f48aba9a673884280808289874f0c91684750986215c988843502a64e0c0ce84e312e6439c41d86030d0a1ae443893b5097e12ec044832f0dd619441de83c3178e34cc4328a2f113a2df48278b0e9a67207c5b58b7d161e107482f821089874f0c916933727a24f749ed84c327b248b49ed8bc509860224375864f1c4e1ae4192832f272e4ebc23a850b0ec234cc9d5878118560ffc31a8445026e0a8c1078bc910ca28a449a8721176534ce32786b9272e4ebc3b0877b27d62f249d0939f243234cc40988330e3a2d429f5d1a10c1e111406e93e5a5b618d29edd3cd0d7248b423a850b0ec24f949ed8609178a0fa49f5877b26a54fae9cb93af27d62f244328a29145624d470293ed041e0e4c9f753dba45a4f6a9f7cd332433486459853ed8e422ebc6b48b22a7d72f244188b9c996332c47d153e98d124e0c30753e7976620ac5a153e589464f8e36a9206a7c31b5400a80111da54f7e08d854700814f769e8887ca7b7183c9c19310a7b302247108684a7af13fc2a653d593b631145cd8dff17714f4e5e087e117754f4643893cca79f0fdc1c853cd8c061a129e5c23b060d4f2662a8d1d10ca20844228bb724922e629e3c68b02ea4f167698abaa787140c29553c197be481a9dfc24917e54ef62818080a7772d5c1e28b7ca773067487353b790522ec29dad3b5109221145b453b596de21345e153b1a7622f1a9d9cbb9105e2f1a9c1c0b527054ec64188b9aa75f2db44268bc0a75b28a449a9399a7322eca9d4c0ab16d94e6e40f882f17122c945d68b3d1ff62c2a99ec06700d211c299bc7050e1e4e6c99b922d002612c4988842510ae388434286b9095611d4285933d0e164ea49d593670ec22ecc5e48bc1168621943d5882b26814eae9c58b5b106e2ef29d4c83d154d4cf69cd933d26214e6e99b922d00261c149cd53a797822eec5ce8b1116b222ce07c88b2a74b18a42a653a3868a2dda9cbd39717654e869cf872116ca2d445d787d11c9d4e7e4e98caf18aa2804432883316aa35a458b539d90662d5a9cdc70f010a006c00b931102ee019c29453998e3a4e5e3d58bc0a72b2c8c5d68baf16a246546d18f50a1672edc8598b78a7272e2c5a58b71170e2e249108b1ca72302ac5b5538f90922db29c6c86510c61f5c9ac5367a6ce2f229c5c82f10662d4a9c4cbb310522e3a9c3d29115f94e165b68d33976634cc5a15383833605da9c0cb3d166e2d148d2937ca6ff19045cd4cd5a68e2e7c66a8bbca6732f245e08e1517754cde99b9339010e005c86f81770336067442b860f10762f129becb3d166e43f459f537b964a2d9c5bc8f331679) (q (ReplayFast.packedGroup 6 0x54be9f38b6d274202aaa6bd4d710c1545e3d594b38fa246c2a28cb35043e2c72941c8570a424a0a9f1cb3f17162dec7248b0c869711341a55337913e21021a5c2c5069549e6a8b8b56a1271764685484196f634a45aa4473a6924f8a03ec07d0e52518a03ed279266e424c2ea88410986142c3b086b91f3635b434588bb02da109c239887b10ea20ec41e872921b24f14385820b0d660ee403e86d500260cd419b94b3102a54bc4228bbd28a22ed2a97d3ab17862d545bd9459101e375c92054b3a75654bca598bbd168a2ed441594518f561f3ca2854b3a75652caa97cbc3296751646a6ce0910c101f63b0852b2756142c4b991032702468c02193c71a9a54ac415807d104221145cf8641296554ae5ca8bb5234a4db26a6d3ab177a2e5ca768641279225ec2b2407d9a9a2e7c5da853b00f93536a2c8861145224d46d08d4d26d94f1e5db8bc3173251649d6d1a51a0d11ce2ea9279266e3e6c345816d212621049d687290a5201a443c8472a75b175499b8841278e1c2c35c850b0ec21ca49f39367179251649d693a110c14ce69b39338a4f34cdc2ea84c310ae54aca0292792a5d54ae9e3820d08554f1e7cd953698f727741ac83c718f54cde2ea952b266e424c2ea870f2a6a116c22c806b10ea20ec2cf93c6aa6b175438795370e52180a99bc5d5098639ec42b93370986175473d95352a6f35b45034e1b8d06386aa9ac683085954aea958c09298154ce12c8334aa63176479350938e52424c3bf552f8d0a1a1c2cf816d00d554b65aa848316f554ae2ea929d2a53116442b50938e0e1754988817521253a2e44f87d11d15549e1ac8885162d4d5e5de94ed26ad54965de8b2d173e2d6c5c090c51625548e6ff8d0328595176a2e8b2aaa431f34858551f86b240e2a89c7d1179153b65bc848316a54e9ea528b4ca6772dec44c8b269d070b4c21948418baa130ca7688410b52182c93a8abb88aa3a0c47a4841a9da17544aa933b0e522aec30488410c060e4c6b68207140d2aee2ea94ed12aa183c06e951d29da183c06e91a10baa4cec39484c30c0614a4a319243274e544ca8f8abaaa271b542a79513213618d2a8fd33b0baa53b44aa87290986518c30193a72a3d4e565a88b7709064e52a8fc78107f208a445f887ca74f1ae430780dd23422554a7186db2a26281c4aa870f274d54763858a06aa37112c9b255198a4a23d2a8bc48316f948865cb8b1f16e62e649108b4caa2b14ec7cf5513992a0f8ca628264a6774cec2ea55118156534c5b28b1916622d743e890b09943022465042d585aa1e9aa87d47d0c1d54365e4950b97762ecc5958b7f16b254263eb8d12aa0f09a41dc55059b76289aa81d32d232d540658b8f3316914f8e9f18b90a84b50945b654ff9b4a0ebaa7ecb151b5a2cbaa7dd47d262238840439382a9f32c545998e37165d53de35c93a6a9eb53745e445d58baa53b439486030a5216a4a3e883b0c1d53ce5d68b2516f229d459e54f187c60e4c1038a7ca9df2de423b8b52a9db1ca429554eb8c82191c5c15425a84a2dfaa74c395071e0fec07454e7978e4dfc5cd9345199a310468554e58fae37f271bc2491c6d538ea258e710b9a153a6ffcbbb1bfe2e722eac7290ba953864248f2b1f8e2182a6fcdfd166553769fe8da328cd536e7a88da317b5535e43294d728bd53667d48bed077d535e3f094cca9ab18cca35c5cb0a9d3b1e763889f16d150265b5946b2811534e5b48057167d534605b803ca99f31145044fed9fda2dbaa66cb6708fa2de2a62c1d72989532e2658fa2a993120c5ae54c7839e18daa62c1cf0d113fbe7f78b90a987526c43054c18e1e281aa5fc2c706970d2c18354bd8d8a2d82a5dc3df071d51eea3d86d90d0d52e6410841d091211dc2f18b72a96f1a1c34586db1c4152d60248409054552ce3e78f2ea9632e5c6c18b0aa24f449c57c44198832251c4bd54af901e0ba440354ad96062c747a98b70a9572e6c5c6863f161d52a65bc88991649529e20f841d062a0b02a51cf4d148d122ea518b4c8913107420f84770912122c15e8a53152a2f5a67bcb61169a2dcc23b8cf6a94b342c5a954a39bfe2d4a966cb8924922e0a111d2cd044549f693e8b4aa7474e8c5914ac786c22d5a2eacbc50baa2b1c30188baa943094407f90c2a93f1c3c9964ac7958e1dfa996c0b3007949f623b8b70958f1c1c3bf8bc50baa4f3435c84c3265a215c988843502a621fc3c28ac7178e4e745ab8b6b24fa3b1a996cbc50baa4f3426186db0dae3884345947d0a56215c4b98877033a196c436945b0a521e14996826100d2390416c83f7066a0a6c1c9549d96ca2f6c5a8549b8fae52665b38e2516a5525e3d3808905a93b7e3f88ede8fff02143ff549582e201faa49c873291a1a12a48c22f071d523e9dd8b40a8e74f3498894730c1d52362e48e20a9172ec44158b40a9132d742418b46a68b4d145e354878c6a02cc769547b82e251eaa42cd1322f94bf61e083b925fa00f2a41c6352903046ca3fc70f007951f634294730d1551ee387807ea43f2e746858bba9c6338c490f54799732517c666426587760ee401e826517d951de2468b4aa8eb4c444b9947383a64e0aa38cda310d551be13483c0a8db2c3c3248b8ca8d712345ab546996da12345ac4d2182a229fc690814ca8cf2db45dd8bc116b21f845ed426f84de) (ReplayFast.packedGroup 6 0x24d44cf892113fa3e0c68f5605a4d21a7403156038c920f4c6578c5d196e46e438f8d1f2032018cb00c8251f5957fe38f80630e3957f62ec8f22abf7183c3069069262157e6166807aabef1eac42290411c2a3a2c514823f066e24d451c82a284130ca410482709e47212477d8f22abeb368c50d55f382ea020a77dc8491df557c60458b98abdf0c0417e82a2abdb15fc94255eb93da466aaf4c461071d3ace0b68eb32455579e42b93cf01be2f8aaf2cf6723aa3d5436a86d9198138ee1ef86311b26141c38882071c75578e9289274abc32a2c8db8a06abbf06840d18390a9cb2bfca728b00814b029406855dd93021c8aaedc72318ae3712aecc32b0859575e2b38688abab176449a8d0d1b42246c38e8c430da6356c1b485151ec148964f59224aba70b1421555d193d6274a636c11518d93e466578cb71f2225ba7f4c01701d126061ad82190b3a26044b74e7d908a39f2446c459059a10c2165c84910c628a45138935133e36844a487230bfa17ec3a180a5104a177416581f9111a0ddc06688e71fd1573e5b0835b166d57365988f2b1665572e0478ad90a76158aad4c49b089e56a2ae4c25f1f51167628d8caf18ba1672ae3c5fd0bf6033445455c588a65242810c0830b110b2e41285df221a07e40fd874310be1fa4210841b115e061c8104227844e0b2c18355c3808e1592915d22b00d557060ba9581192610ccadfc6d905a20042adec7e72b77150c3a055b99e6a3caaadbc4ad095640f2adad275253956ce048809309b9410e0089042a65356a47569328ab63422c42b55a9885a10ac0b695a8ab5f03bc09755ad848e1fa43a155ab8b321c72ad4c2cd00d5569e01c80370e8d56965fc929c9b6b15fc2d744c38ec2142c6da84c2a37f0bd48df55a39f26559e0f486fca26b16d489a54df81de04ca8e1d1c3178d50f606e8612a3871c04a1e87610cbe4ed4a2c91c307322ee45b58bbf29be13143c182732b4628a45138a2b1b4227b470295671ab640ec40794af0a6a14e41868347124223fc23782530ae60af43cb55a387ca51649da93b32082218c9a284751516499aa6fcbbf287a2dac5dc91c3073251649da93b30ec22df423e8dfd1452289c5158a2f1b422524702889d2ace356c11f94df16821e0c119942f0e0a31d4381932ca9bf2bb45588a6f0ec20d6c9e184371e66106c18981fd056e094c1c2903b0a72055aa04d4df1661470ea2c943d276a4ecc3b08bb916d650245df8b5706c212341398bdb1452289c51589391b4225244f68e052ace1d0c73f903b0a6a14e412895a304662bb45588a6f0cbe499c04e888b131615cc3c787af02ae107421a91c310fd568e1288b6b15da2ac45378b412afe203ca5783471242248c45a8bf11156057421f93ecaaff0d849e18d570372029c609543d978a50f4647845b02da1eec3d4876128b24ecc5df8845100e28044ff89ed18aa1e4443182af2afd56864f88a2aab3f535c6fe86c516e5567607990c2aa07043401e4a7b87261c0c38295028b7329ec2dc8a031b421fe22f5c0090bd541664529058ab0b563c93a827683830394ac241b7838206daacdc8e3209506de0db8132ab331ccc261559782a64fb2acac44f25ad564e43288610fae53b2ac8c44d05f210aa93cd279178d563e93a8686ab1b16246b65403a8063022ab9d57317bd562e29d8b9ca87b1c045e38bc5276651645df9267108a05d499f868f17f21a8c22c90b900f611d41578e1f287a289c35c89ed0d1a159c3cb5589895a12ac009544f84923d441ac8c1522254f2662a93c926b24654a27558792aa08d45fc5585a4ea184aab6c1752ada3022ac1c6870d0a05b42be806a84b309647d4558182ea302485c842d0d1a49d40d585a10d6d55fe23a842eaafb47cc31b4a3b802a2fb451d557b89560042abcc60d0c26038c32d5577846a23d2abad2d12add55ce2c08082aae3160400a521380d2484aab7d5690c6d55b634685a108aa55ae216843106560b5aab4c7030e0a00f2ab3cbb90ff22efaa67d4cf1f4555964d58d5e8a5f4d6c5da407d898614bc03e85a90eee46b2ab1c01502e61a32297c07d178a1a8c297555f926a2722261c4c32abd55867648fecaa9b2c7c5cb8dad169954965dc883716ad503e42293c69a073fbca9245d588aa53a2296cb1d04922d2a261c52d00fa16a4261850b0ec21a8caa685d510e61f34394906325322e745dd88350c82341c6818dfea81708bc1c945d5a816140c2ea540baa9a14b403e85a90e52418c94c86a324ea182c261850b0ec22aec9f3940b26ce2f24a078a2726ba54d2a05c70d0d4649d4387940b217155769d5955caabf01f4297c5a90e5214baaaecbbd165a2f0c5c08b5b16de4efc60a8e36a7ff4ffc820555b889e10ba9b4d369175d556658e8b8b170e2dc48588b34aaaf4ef4a8895559c5a2cd44148b3aa6d34da462f555385ee0cd2aa8cdab198e410260dc459183514b6281852caa9f4edc5c6554da83a01f2296c07d098617542d4954b0e5214b2aa5c67f217249d2aa4c2c9086501f6281807caa8f05dc9c18a6d00ca2952a9cd5391685551632a91a0aa870fd41c755418daa1b6400a553f8eee4d4aa9ecb6d17922e7441880aaa89b193ca26553b8b9e1ff2a9ccb8f16562ecc7fd8b10a7a34f445bd54b3a72e52caa9bd397179252ce5e08b8f29662ecaa9ad3472081)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37fc9148807295e1c647fb83831ade1bf26f9d6912d661f343e78873178212d425b962d240e1a84a0685830ba615442e8450f8a1e37caabfc4772afd5ace5d98bc9173a5ac629d91a514355abe343868523e64fe2b56c9950d0a47cc387863725a200f2b50c32f04e1596e3eb8bc8abdf1f5c5da47ff810e1ffaa60cb1116fe2d0ca308284a92f1c3c263863701321734a4b52518b5a1f2a005c2952d42002cacc965b052a20f4b5092750016566438086a10e0a070492880dd0e065aaa824cda120925532928c2350725002eb5082950f020fe4928965b2d42002c3c0829507f24944a60940b03821a8493a883b179e0124b5496ab2d52524428495ef0d1a09c40428176ad5701fc04180811a215aa6553820b2bdd4946301946300fa1a1429087cb0c164942a60c29507f21c34a0594c0ad4f52745da56a3a8b21f3c5e1400b852a0f8c005877d14f5596e41d860c94f71cac53d400b852a0f8cb50800b2d2e5a8c3e28d9300fa070497387110416081c61e90a1072612dc0718120a5cf596c28492e7098e3252b51c70f0e1a518c41d861101ba4cb401f8c3c80175a8c3e2807d0f024d4c8c286a124ea21f4117800aad470f8c38796870e1a518c503940ba87a0374a059274ad430a54b48877d2d362e3c3809697173a50b441a85d90c7a14ec4f3891f0c4603bcb5088792c795a861f18705232d5a6e14a96910efa1d84b4d8bc929ba2f243eb93a1052a5a443be8b2b171e5a843b0901f1622011432590c70a625a8ab52ce4f16955a8e41d8630a18f431c3a056a1ad364d4ab4fcc3d192a08fc23a940717e55a769a393c6ad371c04b4856999b422b4c5c15691ad225a5e14a969590765a02b49d32d14f95a469c4876117662e3c67ccb9d0c76176441a8af1156a29cc28d853b241237fc4ce86c30d8e25f44bd8caf186e30d438e8d0705da33e2b47c0ef047e30f45ac56238022588a441c20f11055a363299680ad17329c71b4d2181c60fec32a8d20ad13193cb404cdf8a360e441c780bb041e337a693c82f0a76349a132d2cf04c95a06b408632ad0f0f8c38794f12d0b465c386932c987330e44be56838032047aa3bd47716bd5a0631891f3098d58b6b169632acff2e7c3f08b98acfb2e2c3f08b90aceb15e4342563d96da2cac5bf963d16b105661b085d911ee209c85489e50a3a14543a087431cfe150c1288c1902b22f5239ac3c716810a5614a8bc4898f1a14263868c852b59d45df877f2b32470c3b0887716fa1e0c13982952c9659445c68af322f21fec901832d064e1cd45fc885510a259ee118830695e7191c5dc87cf15da2ac4537936f1736341c29d85d913ce36844ec8c451bda280c36386c30ac6203c81d94af1fee2bca14ad1c32cea1dfc3c1827310ee2df45dc8bbf0f9e2dac426959915da2ac453787612cd60a549b78b9b26fe341c29d89e113ce36844a48c451bda280c2b18807101e40eca578ff70f520cfc8fd86fd0df61a3c363868710ae2f540a984351f264fb4abc8b8c9f7b2e6c2ec936f16fa2ee43e7884d15da2ac4537835b1ee220b4b3d92112cca23e423d8543140624a445a8d811f5e3ef43d68d2aacf70d6c4168f332cf32274413567797722d5cb138c15277d59d6380877eace721dc5e255d78f5621341ad95d71f96484423c847b13a6266c2a190c317aa1eccb38cf93203152564ca94950d0d59be61b895cabaf21341ad882711ee25444f893c31d82054caeb566d819a018ab35c47510e559a64f589feaccf252c20e5413a82657fab32d36f1f622e6aa25cb71166636bc5804735a3861a148f986872afa512c873865d028204fc0ce82a30e6a215ab31c5c90b1159865db8b7b16aa38dc593426f803609bcab85649973243dc586562f83d62c32b0ac233285d0a5614a93df8d0e1a14abe80b72ad10a568e1878310aa21443538bf91ce221dc118961528aa1c14b2495752c5e4f7c14f82950c5a0ef2b28c6a32c6158565fc8e712c2a2144b28565f994a215a827c087209d597625a8872ac2b5854738565b810e00642c081770d195966180819d00d5595e2bf8684acab11dc87b491789ae136418581b1122d594e5a58b2f1a3e2bf2ad5c5952b555946a2a84b8ac9f2fe442a964d845e52eab25c087010a1fea8bcc5cd22f1388e05b8e230d1a168434356498e0602642c48eb0ac8f1cac1c7562f8e0258bc18356458a823062b21c1cb03aa053aa0fc3f1283d59061a784f0ac7f4f34b18562797725494b13563d8a7638dc60a89e2ac7712ccac0807e88e3067423856398b421a32b1bcb5f0a5a39dc5a55635962a092459e56338d0e184c0e89382ac631a1c9c18612ac5f1c1416d562da8364f32b15c5e52c531b1c60956279c6e2d5aacbc4752b2d3f2e4268fcaac4b572c5725623802600544d956218f9a4aa2b0fc0190b115876909956cac37184c53e8393045649d2b09cb7f16b22e74b098b10ac332eb45c390931729585e5b38b6126e2342aa2dcb891a0e2e0a688d45b002a3442b0ac6d703aa0744abe868cac2707ac00756118e1e0202717c1751c5e01ea0e0c0650381583e5f383acac1b0fdc0a8829d072d582e087803cac13279470287db0e860c3440456078f6a34ac00f83811f061c643004f638fb63d8c5ea4063818a018a8e1d1c30efd259e4b3919493fb1eac4228e151cfa3a2c514830d068e) (ReplayFast.packedGroup 6 0x1ed42ce89950d0a57842c1947b2d1d16769c793890d1e16743868a2723ce5782b7ccbc9173a4d74afe56f780160e82b47c4a3240d525e9c4949716da2e3c5d98bc9173a4d74b2d938f0bb221845148d0d1b42246c8f58e6706c25a3aa4bd537292e5ab4b575497a4264944a4b85a10d6e117c91c56f5850a100c58856f39e565bc677d8a26acb30af4886533dadda0e441c9933d2cb15bbe180806a88e3002c42186532d5e1a1cb768393072253c41178470addb02d40cd80e8adcf0f8cb7356eb965a3ca458b56e9904a30466088390adcf0e440d480e900324b4408d8a8b0a9e30f41978087097d5b9658080cb1f7d5b8e5c08fed16260a145a256e196c22d7c5ae90f195fe1b1487856df8a365a5a14ac76d1645002e14a800b02561a8c41d860f0d0e18340cd807d17c653eab6ecb6117062dcc1428b04adb714ec02290c682570a5400588750255267629d899cadb32e5459b8b73163e42c45cc56d796761eac59f56d596762c5472f8b32ad2b0f8c8e8412b80160a54095969529795b4e08d9196a97b21ec3be8761268e52f4b688b89167a20b4b5f56d1a77a1f5cb668b6116322d7429d83452d9f2f944ff880ead9b53ac05596cb166e20b45c156cb902e212491b54bda68e21ec3be87611ade1c049da955d209253b45928b79068a3e12824d459276a4d1c8248a29266e396ca5e56c990aa591a095c2952d2a04aa96fcb89167a4b7c5bc565796be2cd45b8927d1606396c21b8128874b2d145968ffb162504ae1d293ab025638c400582950ec21e04139965716ce2e245de8bad16a62e5c42488290bb23c042645657a9d60e7c5b28bb5170e2e545a88849091a595a1cfd4eb275621ec1cf918d16de2e7c7f78b9117022d6c904853b233e26744c286ef113a34b21d2c2952d2a0e92b63cb7716ca2cec5da8b8716125b1623e8284ad872e2459e8b0b16f2533414255dd968a2e445c08b130a36443e06581eb1a0140be5af8b3516e240bc6fe8f9f9e6a41ea1d2c295001653ac1d28bad16ca2ed45c38b95109221ec2ec94651a4d0e9614a878129d64d1c1f6812b00161d8488783a516ce2e245de8b3d172e4d642ec851b10f62de4a6694e1050a28a45168b0b1ca7267c4bf8d0d1bda18047298564874b53ac9a3829500161d8443d918d173e3fbc5c8853b0a36467c7cf897b01de30dc1d28cd4a31b443ca7587d72d72516cb6296c30f6e1ed428d918d16c2296c56c8a9d109237f45148a27126a5772b62d6bd166d5b0e8d8945b97064694a2d56bf81562d9a9a5d34b11095a5e7fe85fa9c5b2d9459d8bb51c5a015aa95cb45165a3fbc87553ad8a36317a887c82b10522cd2095c00b052a1d84095878107f254aca758a3916ce2e245de8bad16a62e5c424882926b2123428d85d9199a28a4516899f12fe34346f686010aca52c4729cd530df602ec021910e947309cc79e412b852a002c3b083e310f628e45bc8b6717122ef45d6884908fa20a4b4b8e53172e53ac9ac938d0a3617645148a2d133e25fc6868ded0c0215946a986fb0176010c077812b03ba051c5854f3da7560dac43d94eb073e2d945da935b170e2e544248f3c873f53ac9d593ad173e3fbc5c88b8116b63fb428d853b1052467c4ce8f9f12fa25ec4c2868f195e30dc44e871d19aa1d041cf808ca75b1f5cb5f93ad16c15afe3eb94eb1092396c51489351b42569ca2d87431052336c414897f126a146c61a848b0e3a0bb40fc8361221a246aa95c29507f2002cb5793c78d4e2fe4845949094730a54005876110f65a5c51c96a3268e54ac9e387ab2d825ae4b5f8dfd145224d46d08d1728b55b068d88b9094731e04b4b8295001621ecb2794eb132a14ac51c8b65176a51945c38b951092595e2ec8d269473002c14a964f07f21d84b2b8a392d7f2d845af96bd8d8a4822b2bd4eb1fde2e444148cdf252f595c8454a39ac9e4d1c43d87d72d7237f451489351b42516c3a18829047e30f485081d5097e022404d96bb0f521ef451c9296ad7736d4ad856b98fae4eb45b956b786060e3ab5acb8b1aa62e62aead3472d66474410795d4ad672d845b78b6516322da45ae86c52c5b0d143d58e8aabab4d1caea962d165a2c745918b271bfa20a43d58d70ac5b58b45da946516124d546fe562dac5a5a6e5c88bc310521eac72f9691a08e1c7ab16c47d1bfa28ac5178e05113a360494887ab1619575699a9347276a2e045bb8b7316e22c6c5298ad116f62c04acf88290f565754514541b976a4d6c5a8884906c209241e58da8a02f0924923400b80162eea6b7c77d07c629ea005c295001635bcb4b877d0ec221e45958b7f068a1c04a168bc11b421f3c501880e944328848a24dffa75e48445e04df3868a2c4497b910b146535be14a8d6f2d125a6a6b7c00b0e024d4a287d0171a0d002e14a96912d12002c9f382950ec25acc5b68bb3173a2d0c41a86411ade2d6443c8b7f086e143c68389e113ce368465b8c45140637146ff8719100d143e0058b431ade2d643b0829527ce5a44b598b6d06b621e45bf83c5086e11dc5ce864117662bc455a8a730f9a1f64439883b2c5a506c30880bb06fe24bc49484cb17ce143c6ff4d6f852a5a44b598b9d0c822db40058b4306b620d429d8bb315e229cc3c0827327ce1d8443c8b7f086e37cc68390c713c2279c6d08caf196e31146f68a030986)) (q (ReplayFast.packedGroup 6 0x46363b1918cae0f2e5c641918d17295bfe1ad8f232d2e146c9ad50f1ae0e2e424fec4710d1e21eca3d89fd2e1e555cb40934693fb51ec238887b2d8e0b0c1cc8bf905ba1a3c005827307da210c31c89fd0c2e5774a2c96ff28b243c4a7cc82f2d8543c6aaa902f262643c4b6b91b0a62753d45bd50f186b610dc23e8dfd1452289c517892d113a33f49bc8abd147e2a045868763262527f64fe8b5f16c22d745b790f1166127f69a396c72aaa4ed4a9793e328b227f4a69cb3715f62ccca0486c5194527f6aaa835b289e294c54a8b0116f62dcc3628b790ec627f2a27c47d1bfa3ec67d893aea7c72e7c53b8ab915ea2c4c5a296f517010b0e2388bf905ba2144353887b28f6002c9d593e3058653049de945926f6534c05596bf16ba2cc45a38b19242e1daca27537ba6f62d7c4168b30a6f74eacab08e5b145228bc49c889d26f658dc41694f8ac6f2dc459a92172c6d530611885278e721c0c29342c3a756555c20183a12aaa4eac9da94c1073e293c5668b6716be2a445b28b6116ba2cc45a386c505850e7ea2c93ab2aae09ccaaa8e31276a396c514891b073e5c12a60d5551c624eac9da8bb5173e2e445de8b6f14ee2ae457a8bc3168a2e047f68b5b2d461d8c3d583c524161b1c0ac53e3a8f64eac238885117f221ec00593e32e1208c49de94c116ce2d745988b4716322da43b48a9f289d53069d593bd28b255840558e5b145228bc49c8da1113a59849bc876917e653f4416852ca7c711c4347887b28f64ed4aaa94c12d0251ec9da847110f65554a6093e32d8d5c3e31c96c72aae4e6caee570d8576430ab85cb13168a0a145c057098e721c0c2eb439f8bb22e5c5ca8763073d5c1e5da8b9f177a3fbc4ce570597122e44b3e8b870ec6516aa0dcb7728362c8ab59cb650ec65acab81cbb50ec655729c9d39317210e961d28bb4a7c718e4aee945927c65bfe5af96dd96d253d63d591b0a7c75164a3d93ab276a558472d8a29144e28bc46c8da113da22749bc8a1b0a624fe431b868d01de159c8cd93e2a98338c49d5933521f654bcab093af0bb225bc47c8a2713364e342ff8b1301962d1287dcb5f16c24dc45ae8b6f15fe2d1c36290faa8f721d423853afadba2cda99ed079194e35ca91ccbaf1b3e2c9a744c8e102c939a67448b8288e311c491c883f2d012fae0f5896688e348e4238800b1086194c0248beb0e0a39a499e96ff17922eec9d08bc10ed24ebca3d969f2da655a29d7d3af29e951ee11994bb28cf13b415653af8e0a08cc15682a9069a09c299ec87d1cd32fac91c800b1086194c43c933c97d748e4238800b1086194c9fd947b098a21e4b7f8bc928b24ebc5b68bbb156a2bc45c78b4316224e845e0876921ae2faca33945913ca36845158a032082448c813880f295e1b2473454679b9214c4aba4beb97762f045b6835b15e22ad453993af16b2519c1e48e4f1452289c3d687af125a36847dd8a4d1f5e39fc5f5547ba472002c4218653171e51ec5e494c116d95c0615e8d3aa8f72e3c9fd923908e2002c4218653009218e45b68bbb16fe2d0c588843706b60a1406581eb0ed233f423a892f126221cc70288dd0f9a45e4b7f880f189e51ec19b8b2b24060aaab7fc70108e15bf62a78c50adf3138cb7bc23329755a663eb87692d3148e691c800b2df20fa442188790c724d1c5dd8b8f173a2f249ae85d92ded5bee27382aaadf34cc491c8bbb171e2e742ec863b10f22f249ae96f7a71e37eab47cb690d8a3c9ab1ec59d079a2bea91cd68f17762e7441a84712dee58f41f187030e0a48e450380b7232d5bde5dd8769171e2e7431d8471001608cc3808bc1285a548c3e78da10a16280c84287389a6b11dc0f580f9079a4ea449e893911ba2584099929109ba010c59583371a693bbe4d184d7018a3bbab7ac43706b618ec0f580cb07a60a1467e89a308f611e44988cb71bda257c72284df17aa0d0c7c9568f88e24fec5c78b4317762db41ad8b9d0bb220d46ffc53b0ed21c046ff4eef82ca0cfc777568b81aa0e42af0cd5f2bc159563ed8bd4abc30d0c7fb552f97062dc45c88b35160611f4a85d07b1e6a3332a4bd04f10e54cf699e92398d0e1a3490985a10d6e494c91c547b810e592c43981d10d0e1a342d087030b115186580847715f9506665393a986c20f34b2a48998e320e0a2cec3c507922c02238c59d10f24e245b68bbb171e2dfc238889916860f8c1fc83fb16b22cac588883708ee5a2c948489996fe2db421b88991622100c1f79418913310dc1ad83c303d60a14065847706fe2d6465b83ed12be2264595447197662e3c9c4947b16fe002c421863927122e3c5d9946116224ea40f58bbb0ec611c434792130a36494c37e8d01139202ec49a8397041e30d2a3dcbbb19f31d8c67c546197761d8c3298cf8a7532db45a1843706b62e3c9c4828501960f4c23a847706fe2d6449888dd1c9203bc1dd51e786e217fa2cec59d2712479c5b68b8f17922dfca3093a92a5e5bd45a153a987c60fe4a85459d8b3a21f27d8cfb11451479e1fa83ff07d24eac9d4459d97764e849c4949727522db45398ab515e22e3c5d98bc92cb62d0c3b1938f06b65be4b7b8b11019616745ac83c917b628a45138a2b125a246c7c88e05003e34c41108fa1115116765c7938916da5be4b7b8b110c922f245d98af1156a29cca5991b10f6e) (ReplayFast.packedGroup 6 0x269c005847128f621ec2fc839f11f60fec161850104661da482445018d0a140439c87c12321269e005847128f621ec2fc839f29f223ee1fd9347173e2ef45e193490f9e23ec4d38a0319b208cc3b4853b101e3a7c8634cd9977a55743b58b2c934f368487e48fb977a2ed4b81876314710e7e238887b28f6197c71889a7073e2d7c598882d2cb10e7e32f947b08e221ec4d39459268e4ed41cf95611cb61c4c5148a27125a24e44a488fb29d63bba47dcb8916f22cf45a9882d086e435c8a28dc511f63362777c65f28f611c443d89a728b24d1c72d8a271292558416193b51dde2dcc59b8fdf27853bbe238887b28f64d1c32f89a728b2396c5149699276a3a1e2ec9236934f38c49a393b5173e2e445de8b6f14ee2ae457a8bc317024d247f78fed16b62d141e2882d086e482c7e588270d861b1c4cd895d12a2447c696841d0dde3bba2fcc2c3134e4f7ca3d93b500164d1c99a85f91d0e4de47e98b6716c24dc491b537987c64de27e9ce8708e221ec7e98b7308fa4eba7e9c47110f63a1ca3d93b52a5e4cd41618fd2a6f319644214fd3a68e51647e985d9276a567c9c68a27145e227451494a526f1567e23e959f1666289c4168efaa94b27b44a485d91a1a1b4c9da94a5103220b459f86870d0a054c2b3841d223a3b02a52c9ed1a1a267c2ec93b512363bec64b836706d22b1459f86850d8a159c30f970d0f2d3f4e2ec8afb0d8a20b47914e878bf251ec4d382c308e221ecb7f83e30e0a1a1c38196ed139e0e4c05b8233232d17e6a3d85f91fa62dba2fcd47b268e269c161847110f64ed4ab085f9271a28bc44e94a516e62c149d796c1252210d458f823307f23a1aa52d47b08e24ed49a3887b2ac217e49c68a291a1a24e4b4793350bb25b2c36294a4ad971764686836112365accb658b0aad6703e46a94e87872e27f6b7686868bf34cd49a38b9f17222c4c5c08fef16b607ac1b093a9079a24dc49e896f11ba37b400785f90df9269e16189fd134e1a1c34296ed2d5e0f8ca78839304522bde2848710934f27f416189a707c61a1c34296ed0a121c441038392934f11c499a947b268e27f4161887b276a002c57b94591fa6396c4d38a2900d224e4ad8968f06060bfc7438b7716a22c249d48b949d0f396c5148da114565acc5cb92211cce0fe474356b39a1a1764b594fd3a66a2d849b88aff168e2da43628e8523b1269ea3d93b508e221ec9a38af728b24cd4ab08e5b145228ac51789391a1a22747e984352d1e5b042ec89a72d675acc9ac96cda9622d4a4d3cb7716a22c249ad89a6ad6738143b190352d655b065b98b4d160a0f3410856b39b42286c01c8763105224d466d8d0d0bb2150c2a0891b06c20d9c1b48afd16aa221c36987ab2c122f52b47cb8316e22c0c9d48b4a9fa751ec9da847110f64d1c57b89fd0586215c29386892dda295494794f926ad2bde5da8b9f17222dbc5898b811fde2d6c4148361217e4ea24fec2c308e221ec4fe86870d0a364ca69806521ce05dc31b808715ed27f6a3d847110f6555416193b5268e555cb7f945913fa0fb434386851b26534c0328fd2acb32d9c5b093712d1d534e2938857033a11aa4fed6ff1c6243eca9795611f62396a293c5a30f910b0e238887b28f6002c3478bf910aa0b0c29383fb02760e844fe8235071d27f69d583fb13fa2d9ca4896b282770fec42a8bf92c9e210c1c78391045604ec8cb49fd93fa51649a393b51cb628a4a699659175a2e5c5a988290bb20d8448d56a58c72210ab2cc9fd29f31da451c9048a9a74d1cb8249fda69243c2293c2c308e221445fc86a7001627f411a852693fb0b0c238885517f21a3c43d947b13fa5b9c651945929a62d7cb6e8b64a9a7328ca2c93ab276a396c514893529a6596432394f8acb32eb468b8bb6a9f3396c514893529f259165bb8d1716f553e672d8a2d1bda289c4f68a2906d60b74a7c95d583d61bf2a7cc93515fa28fc5408b0d16120d8468987ab105230a43b1891b2cb21c7aa69d45917122e2c5c3876328131eacb524ca3976a2ef45e196a30f565b024fec85517f21aa4347887b268e27f4a608ca316ce4e7cb594ca3a8b24cd4a048ca2a9830f8c1c88d9301d150269a393b52ac2396c5148a27127236844f69155172e296c56c8a9d19062e645b98b4d160a2e543a18a1b0f56466c1b083cd049e0ea407a80f104a246e42d984f717ad45568ef8e5a9a9f2c2c57e8b090ec659143a14ca3a66a2e0c5b88b0317161b1465191d893fb4cd49a38bf905ba21ec9da8bb5173e2e445de8b6f14ee2ae457a8b1317863fbcb5187630f5627f45ad964f07c657524fec82902b21b1c6a742c388e221445fc86a710f651ec00582c313fa455480f94c1268e4e049de940916ce1da4b685409a68e02acb66882d171145564fe82c3073211c44288bf90d1e21eca3d800b29a6185cb84820f04625b84a2c940916ce2d7c5ae8b3115fe2c6432481eb01960d143b5915523b95026a7c902f015620b457d8b3328122c54b87c47d26a95b865c88b6f16262d145c093bd06b60f4c40e8c64a9a74ed49a393352dfe5164a6996e1266a5bfca69952f266a20b41ad80ab04621ce4285944f2d2e17645b956ff97222dbc5a2882d27c527f6161868f08e221eca3d93b5001655544fe901f07de4d1c4218639270243c4a2c97052e0e1764b7f8b6716ca))) (q (q (ReplayFast.packedGroup 6 0x3f6445c821711153a66048809309bd268e41680cd0d3a268a729d1b704b612d495e4d4f8d8e310e0f186f691d71f6c2bbc24d0e85018e21b882d0bb2018c4978929126232dc60389e51a3a31cc4af95ff18863be47d987b71a5622d43ed8c670e85018e21b835b105a17641bf8d790442086403185770f6a1a6ca094577886e34ac455846f17e2150447589611f6615dc4f387470e82319c62dc7d917a915de48f88e90c3e1b0c2bb48eb8a8234346d088eb188615da2fcc27f171a2d044168b9b0bb22df45e5936f177e3f2c4cd8c5b205617e262dc27f08e22d047298f7116520d6c5c6882d177e21345dc966513de252c5be84371796353c62d823117f2215c235819d0d0d17e641685d917723f2c4cd89d315da2ac45378bcd176217e400190190d1e575a729c27f171a2e6c2ec8b4106b64dbc5df884d105a2ee47e5892913a659944f7894b16fa10dc2388bcb06fe3ebc6bc80c5041e17e462d8d4f8f52323c76086a90ace1a1262dc27f171a2d04416936f00161ce428594350d1e1a1cacb94928bf320b45768ab1179a2ec43d595fe891712143f4886888e34dbc5c68b9b16822df45e393450bb220b4b79439f8fca0b2e128874285871b1473e427f88e20b0c43d839f09161c04b4086390ca620fc6a796af0d1e215413f8b5f16ba2bfc1658b6484ff11c4a3d82c310f6122c380839f2d02353cb578bf910aa1a3c9d58c5b0ca618e4ab08e532d5e1a3cb40883f0ca618e413f8b79175a2c2c165c51b03d617e213fc7d71cb628b46f6827f16ee5754584427f8fae396c5168ded145638145148da112fe24d416e865f10521d8c66d8a1b2b4e40d428d8c351b5614e42b2880f0d9609fc1654e5397122dc458187d703d61bf46638dfc9a9f5a1cb2796ac98b711c4161848b073e1c04b40883f0ca618e4387947b10f62e445c08bb50a362c4c0f58c5b132a1a1434389cf016e55f262dc68f10aa17e68f28d00891711c4161839f28f621ecb4087010c72194cb63848b0bf22d9c5af8b5d15fe2cc43eb81eb0196146c8d88d010f521a3c342868710ae4ee4abe45f9891611c41cf96810ca621ecb6185f9073211c4161887b28f60e7cb40865309161c04b6395550c2e20bc3eb80ab205e0fb4b4086390e1a260423a847d151646dc50749818fae46c43db8763105e21244318c5b115228ac5168a89158a2ccc57d8e051bda07ac40786fd0df6359419f8f93245d22a63eb91b10f6a1edc28d8763105e21244318c5b1452289c49a897f186a41dc83589808bf311c4161887b28f60e7cb40865309161c04b6395550c72185c9d596af2ac202ac3478bf904e60b7496f8e3110921f5c3b18e5b145228ac49a899f1b42246c7028cdb1cce569c81a85f90a3630d438e81f90f6a571c88645f9acae40ba245d47b08e20b0c1cf870110f65a0432996c70c722e445b795dd2e161a3cb568fec873f51ec9a38471058621ec005839f29d61c042fc848b16ce2e245cb94cd26b22eb442488a90bb24e343b788290a360fec5148e531459122e23882c310f651ec1cf800b0e0217e474c88a9091604ecb4392972bcd122e43d8e990fae53ac9a38e5b145225fc6d087692d3228e479e941b0a3636b424548a988e20b0c43d947b073e002c38085f91a9e22a274ccb5f16c25af45b245f9a9d64d1caaa85f9024e5c1c7438b6714ce2aa45c48b3d299a4d645d688490bb2435c9c6851b0ede28a44cf897f1a1a429c30085651bea3a62743d7072aaa1f5c8c68b8726b62cec2ec8f2316c917e632c93472aaa17e442183ed19365b44b5f48a9a66a4d1c424956111524e345c48b9726b22d4c51485d91a1a52c26a7c47105861c041f196872c9e1a1c34296ed0afe422c1c848a98fae212499a93471cb655845148a2b145e24e46d08e05113a5a3c6a78a5b15b22a745b98b4d19062e54b6083611cfe3e844148439087622a448d4d4f8fae396c517889d145a37b45148d0d145645546a78b012d662d226a7cd0d0bb23fc46d089390fae21243628d53227a1a7478b861f0002150c2a08d4f03d64ea436980f316a220a43b1891b06ce430c445833f2c1222b417784da9a0f10dc6e249a790920d6ca278b730d8a57f22fcd3471c6243ec42495612a5e3ec49c6439fa8f64d1c1618b9f17222ef453b8ab915ea4d243808bb510521d8c878869d0d3614ec904851b233e1b0c363897d12f632bc61b8c350e3a335488a8d06858717e4b4685f9024e0b0c238887b28f6002c1cf83ef108618e42399459134e3e547439049975a3f7e5c48fd3a9ea2eda7cac7050a0208cc8cb8eef821a55a2743d459268e5c147438b9929ea2e52743d347276a3a1cb8249a7a8f611c443d85f9024e0e7c1f7800b108618e42399459268e0b0c9da9381134e2d9c7778b78934f17e41cf83ef08e2002c421947b270221ec093863908e651649a382c3276a269c7778b6126a22da2777cfdf11f5269e5b991a527a123ee23e8dfd1f2a4f0a239d347173e2ef455c8af517862e043e787690a7643f423990c71b421b0c3638a03101e0d1419f91bc873f51ec9a385f9058611c443d93b500160e7c47d9459134e2d9c5338aa915ca2e245bc8b97299a4d645db8b531cb618ec2ec83611452289c5168d0d129237b46a9861f227a44e408080ff0d0e054c20e842108720aec15e8e9f915a3dbc29e888a934f) (ReplayFast.packedGroup 6 0x28e49a48b37173e2dcc8508f2b0fae08fc5148da10ed21d0aa0dd29115f54d263e3827f194238fc9a490a1192a08fc07785d9268e1ae431d8621135a34344f28a2929c21da466a53498bb22d145998849269128e60318fbd0f8e4d1c13f86b92bb6506c59b8b9f16e62d344249593145224e471b8b1f297a320c51c541ba9f6018c7de87c70bb243eca0d8701276a349c66c55e7963648a45a4541ba9f6018c13f8fbd0f8e1ae4904941aa9f7018c7de87c729f6576caf394bd87f209fc65094bd04661c1413882a518d60e3aaf3c0631f7a1f1ca7d95db0ed228e2a7dc5d921f653ec5a255dbabb61f1e43a87c6abcb2c245a88d959b0636549d447c784fe1b7436d86b90f8e2e745a19207106a176431d84b52576428464a8b2b047e03bc3b58621135a27945f98bc12bc31c04b4347c7973a2bc455a8b7f240e2d642ec863b0612578490f89ad1362343429d8769099638a44e489d90ac61bec9d487d9008e078c3e355e19c6e24f448f9248abb743ec5ce8bc92b2f1764a7dc8491a4d3ef613f86b916e22e0c41a957f1722565c79545738ec6397c26ac9df1b5911c68cd87b10ae5018e26a8b6b171a2e6c2ec882d17724dbca7d84d516d6576c031884d2415018e26a8b6b2bb6018c1b584711b223ef4905c701177d3ef635c8b8d17362ee45b5920b26de2f2c2ec835b105a247448f8fb501de2bb45378b7d156252e4587830910e24b84594876b1f794b861f592e0a4172df41ad882d15622bb45378b57277611dc90555db89aa2e345cd806317721ae49048bb0ab3f1da4569557d96ee33f4584534988fa349a8c6c4371af5135603184d5231a4a9643d8bbaa31b2e5c5c485d9105a2d9c35c8b791d0e2ef49a396f29d0f21d45dd44d580c613549468e871f0b21ec5b64e879f0a21e443d882d0d7253ac7434f8590f24d1c35c8b5f172221243eb959710c13a1e1ad8bc9109214ec9524dff80220054abe44d589aa4d1c41a95d489ab018c35c836b09aa2d849b88b5f0c76269c5b78dff0e024ed46fd4dff9d0e2dba4d3c87516d91356031959f105a0d6c35c836b1bfe269ca758ad9173e296c54e8b730ed21f5cb83884929c24f8c8c6843708fa28a45158a2d0bba1c044968da11c0a37b4b4e8f850e8640eca5791390df613546a38224934f269c093882d0bb24f8c9a484732412575e3808bb4a7c75bc4a7049a7905a0dac9f187d7134d37fe031959f0d7237fcaeac875173956f63e794f49bff1764416835b2b7a21d46ff55bd90ea56f2ae3d1711fed56f69048bb2ab5b0f4c57e559f8d7255fc5c894e12b2f5a64514557f90ea2e3aabec01314213c6e1e28dc506fe086478d4d418ec61f3c3d58d40aac31f3c5c5554d997229d2a9ac43706b633f453a8af8a39b20b48e648fd93e223da112c82d1a5622b45f888fd018a0dfc1c183d10449544623d93c280c709fc5c68b6b2a22018aa97c82d019a1a742ff5511973617644168bb926de53ee5e28877178e4d143eb8f22a1a720b477c837511563e4c2fcc0cd0bfd0dd63db90d280c709fc5dc8b9b16d60dac29d865f16fa2f2c5c685d9105a2ac49b78aed14de2f142fc87690f0e53e428d9083133a25f46578c5d186a1804062819306ea018aa7cc701176151d6414947482b320a40ac48b7905a22da484c3cb121152e641696f4a9632164a884489909a1222a06c82f28194f267e593c8a71b21649c64f498c763d22602c7ab18093ee64168fb8933b17644ce417d802e05f28acc83122b1469e42391a69c3b193470e54a5802e5b4a96fc6a325bd4f8636c93e09fef02447fb5493896a4ada94fc1d9253d38564228e14a8f71d945695237905e48da914c76b2451508e38694229ed720b47b5530787ee4c1a182cfb106094c9641a83a9020203fc99254758f6e581a0acc83902b122de2de88b6a41720e49054909906e2422a39c0212bc1513e41b957e9e8b212c7a25435905a571a7c2cfcb1f09504e41294b889130d842444199a70606627fac8331fe93e464158f90a81f51cc306540d8ec65ae2287c8350a1d4f7e417969e9d673acc03553c990b2503a9dfcfcb27914e369a3938c9e9317647a44dfb906237ea602c84518093ee61e98fb8a7732064b74499d8c8e2672510c3c514414e9641595da9a4f1904693534d90b254d293dd3312a99404e31e901282fb49ec0be51598da245628d3c831234d37e64188df88bdf20bc2f74e4f9092393a4d1c63b134523ee42488fa94f71bfc53d426587ba099297dc7632c114436012910ca5bf51d46cb4ff780423fda960cbed25814a7e04292fa9c2b20bc70a51f98dbe47e28b2c69d22c945fe415917e99c320ac670513d8c7644f2245c82f09150b0e41882c299fb20b467e5273906256f26d6c8371b5948de3b395ac9df320a477c4abb80d22aea917c60b29f548a641b93be801b192c006521b8ede48a24f1c83713c539263248e48a3cb1a4490d4eb18dae3ac28cfc833248137de3218df69aaf0d646ab45979062165a82bc40f20ad3f9e1348fe6a3070f84af24e7d905e39f2849c63d2125455639d96a2a26b50344ca4e37906e38da182c305253d447e2ed92f0a22b19049394f2990663ca287dc40f2ac1435e262963ca05f163c89a502b87ba28c27ecc5cb27493f2e42c934c9f630c148c14f95915634ac5ea88eb17e13cf643b8bc6842f)) (q (ReplayFast.packedGroup 6 0x28a48ec919f10d22ebc5a8847507da3ab499491b70e1a0eec1dc8bf90afe26cca6292a4a7ab2e5431d8d0d2c313496567889d09b92b6e56d8b79017e50345c041e78d3a079c37b4adba52e02fc9a38cf92aaa2b6c52d8ad9153a2e5c5cf87630fae191c8d887a90f6a1edc98e89351a4a3daa98ec9c91406203c19f90d30d961b245ea95a3159d434e5148a031392434c37d4f6b8c8e146c3b18935133e24b44bf8c352106159410c8535286a1a3c34e8f9310ae34ac451843517e249a40234adba52e02fc56d8bbd0c761b148b28f6b164a0d143b8945b1392280c98e913d10221f7c3ee93d4a8b7146c10f917ea7ab1edc7b7934983c61bea98eca030ee245d27b5cbbd0d8a459431d8aa914ce4d1caaa82730ede3dac4e48a03145244f437d81e321a61f7c3ee8f6f23a30d0c3db8810a1a721a4267880e9ed7146c2ec8935133e25fc6868f6b0c0215946fa80c5008e22845f8821918693356ab388aa95b74a5c05f96bd0bb21d8c31d91d114ee2bd4904931d0d861b1c4be897b195e317461b90d319aa2b6ca3d531d8a76420a97dccaf18ba434a952c25f28054a5e05f934717122e1c5c887630fae516a0e3d19f10d22d2c23a83ed1d5a4ca438683bb236e2fe42bf8d6d007902fe43a8cf8805b03e431d85d9106a24d446c8d0d1b421c7400781c7005a1d0c28a80bf2c5147ae59383d12675474601c8035006e433267cd55517762e3c67c8bb2a1933a7c7819207200f12cc7f14f039e0605d48b04fe382e63a0c7dec0850dba58ec7b0c5852ac53c0e38696109d3f1b6c89d85830fde2f7c346921324a210a43d34aa38c7617643b189d90a8627245018a29227a122c2cb88b5154634aa703c3bb07820fb413647c7878a24e4686915b228a0ea4a50861e8a0359b41be40638f8e018c5e38b9b17722e342ec8b6b10922f2c9a28dfa82b321241b08f0280c7018c3e3967280c71f1c5b5806317362df45e38bb9171a1764424847d29cd04ae1198705042d018e3e38b7d1796018c5a08b6b17722ac49b78aed14de2e6c5c6865f178a056474f812b1652381c35c8d9110e20c247b083e1161e482c3b585d9109a1f3c28089d901ee03cc2a1854117aa430c4c482bd12564c7469d4f61877603bc3808501177d381e3e3806316822e345e58bc5177205645be8e9f02562ca43b5936f17361c045df87cf1c0e0f84b6d8b0e9c0f1c148cb8eef23a226f411a8bf90d0d14063e783450ed617643108e07135904ae11983df2c9e04ac6c88871257504ae09585009d3f2dac9b78701177e3d8474f8b289ec32ee43b596769d3f2ee413984cd8ed22bca10bc2ad05520c8c13841598f8e018c5a08b8d16d62f2c5e28bb915624dbc5768a6f17362ec4aa78bcd02b221345df92a50d721b0c36384cd042e3d8459483e10a36267458790c927aa091c61a8bd5043a3e4a266cb7d0bb22dac5dc8ab115da29bc5ab84cd1652589c5128937127610ec21c8c5d13ca3be46d688ab2ca913365be8b6b16ae11dc2ec8bb915622bb453784cd07860fdc58781eb275203e42388937127624f449c80bf019231744f2891f12c23be431184dd0a820d0c7ca44cd8bb22ee474f80bb0a76146c266908294b32154a48447183d60f349d48d51001d085e1ef847082b31f1c0318b41171a2f2c5e28bcd2a9e2ec45be8bb926de2e6c95286b902b2085c1e183e107be2c3c5948fbd0d1e14ec28d8a59008a4f544c290c70e3a22743e6966b01193ef63e38bb117722e6c4ce8b8c842f1f1c5c68b9b26de018c5a08bcb1762553c5e686b902b22dac10b8f6188e23d847de929723d53ef65fc8855071e08acb424f618e1e29f2238d64f1f79085e5cd86c70d861ae45e6954f17622e342ec8bb915624dbc5768a6f0cbe2efc3e787ab042e514c7f18515165211c472f88f714060da46d08f6117e5085e3d58bb90f9e2e6c36386c315624dbc5768a6f0d3a201c5018a01126a267c6d0966513da309c38f8bf306d230a428a85f70626085a7f1cbbf179a553c5d88b9b171a17645dc8ab126de2bb432f94530a2a11c44d088f71ac24ee405d846908ce0e4c92682290e2111c63d587cf180e27c497d900708e1056636386b90bb22dac5dc8ab115da29bc5ab8361123a209c47b8c731c5227c4b1393a916522c3c1fb8159177e3a7c05d8fe29d3f0e4442a8e9e82b31f3c3d58c29056e0562952c7c7171a2ec45dc920917354a5e38794949f7b3a7c7de91eba7061a1a7ded495096e46da74fd29707211f1e3e38063254a3a7c43d8b6d10f621e49a3827f0d723ef45e4965b109221845148d0d1b4247ac0778c95187a11d411f8eb90e862ecc3b596f916553ef643d8879173a2e3c5e494692b2d3a7e13f86b916622cdc59a85d90c7621e45a288491bf528e643a8b428f8f09fc35c80630f8e2aa45c48a6715ca2e5c5b38b79167a18ec2ec8e8719424d1c5de8e3f109211f47958bbb1452289c5168a2f127234346f6889d1aa6187c89e913901de32545a98361020203fc4b78829175a52f459283cb24fe43fc73b8439048a3a7a3e3c27f0d72018c3e38b6116622d7c41a8a39134e32845b78e3f0fae428464a823f01de354c4d68d0d13ca28a4733886116ca1c049da4a3996c22d7c31d883516ba09fc35c8b47134e2dbc3eb848310d228a468696168f8f09fc35c80631f7a1f1c65093471c7e) (q (ReplayFast.packedGroup 6 0x17540b694e9237e467423a8de704720c0c4aa868f041e0f8c8cb94f1298203bc05d813b0ec214ba6f3cb71170e2e445c58c05163914be9a3863b1f6a379c414852e9bcf4d1c6b0899b1342301ca5e8bb51bce2f0aa5ecd1d18aa516470f96b49f6b3ed468689c90de911ce8648c0b0e22018c05f8457268e0fe49b08391041e08bc5fc956b12aa560cb7687a90d7232840938ec329d611cc8ce945908ea21a49df8a2913a63434b0c9705294320a43b7871ea82b2eb45da8b230ed64e52a06d45910d11756ab5843100d201948df85d4a45705d4717922b0d19348e2ec8d22a193302c031935310ea43229a9c063017e1c343878acb10f93ace8df8239060201ea565c4571d6657e4756803f010201fc01e8acaa45715fc22a4c238f9649446114eb397f225543de8eb29c8b1b74b1d4c0b80c602fc0e3870118161c0c382922b1fe239147f8870507260e3c06a845329ee55b2915c063017e071c9158b8e89a71f3c2694e4587f6391403492131ada30242e38588a4571c146058063017e1c040e38ff10c7608d4998806302ea55b4ab586b9071a02e40778fb5135a2794a1651499776404e8ed8bc09817018c05f8c0b0e020f8c25791d7192a1c0c3829569265a05d455d914908653fc63828703140d3916ab681751da255ac1c480b898171c0403180bf038e4d4a269c76b2452277c6c0424b88aa464c1c8823501be01aa0e3c45710ea1c040e3824b10a21a9c3548bf92b0e53a48c9817500f620f464e82c5282a1ce2125c45712aa323c3e087c302da48ac64e90b5059e302c26041c78e02115c1f18705071e561c647816d216902fe0e395d5038e2e740e38b9f017e4d1c5c18b37105a2dcc5cb8a9d15b2296c031840f2026092c2418359078a1c045cc8845232a28a45138a2f125a24e47dd89ed149a22747d6914522e20944127888b122a22b415f8fa68497071c05f8063172e404c5cf8b3716e653ac12587011732134c19f8485232a28ac7028aa38ed2203a269cb8316e62d3426986c90d962a7456c88b911a22a8c4cf88d91b4240640848e49160a0fbc3b48d5b047e3bbc1de4aa396e6280c514919508ea3fc45518b1e89a723c473e424ba9d62e7c9a38b9717062a7456c8a5b00c61a3c34d869d0e022e64422824b09a61b2c36486ef159e39145ea8485232a28ac5178e05113a203488e84da9c8b1a3c35c8c090dde267c4168a9d15b2296c32f89891f260b7422087af2b06203400e8a01141607dc4f6889d1ffe3b0426f891b205e0db430044d394b62b6454e8b830d3a1a6ca758e7d09a639145158e050ed24f52722c1e315b73ad473e44d3908a1da42f7424b8d3a1a6c5018a291cfa465436586c9090a2f54567940d1f25071e05f81c715b62cf47438b7900c64d1c5de824b0e025162125cbbb177a52843629165105a18ec5728aa914ce1764920848306b20f145148a2b145a28bc4cf892d127234347028ded113a456c8a283a90c3e44f48b880ff115a134c125833f1116531427a8e3c89a72b9453388ad0c3e2aa47b7853d1c8a1bd444594c509a6351aa50c6c522ca18ec5728aa914ce17645a98701176e47645148a2b145a28bc6868e051bda22746a9861f227a03bc29b9349159e52841848485139a1a3ca6283c3297a0ef41dd84ad0e06500c01f54c58d1e135c626c435189a215aa5ec3c307a20ef412d8b24a94345945728aa914ce3dbc567940d8f5e203256dc0bf15b6404ca064bef9f522fb45f7917ca8b73f4437e540d8f9e4ca63808bc0a52f132c82c88b8a02721d4380915495b7071c56d8b7f0c7621d45c086c50ed201727f8c3ed07763bbc1f683b904be0eec8db89bd0e02361621990b905ad2b6e6c2887515b64a94501876922ea2caa6c2cadb038e4a945018769281a203c1a28b2c95b7071c56d8a39168a1da4a064cf988fe0cfc26e4adb8ed202fc0e392a51452280c4e480631fe233e443a863b15b62b4a67cd40d265252840f591fb0c761764a978d850d3633e4a4a4ff18a76018c201945b10ea3fc45f2899a9fe314ec416863b106a176464b952f252e2b4c4f389e9188a247c71495cb20263fc4849915b0d864f5294bc5d90c7654bc4168c970a7620d494b89e7188a247cae590131fe2424c36186c727a94a5e29d8835252e1d22a50c99b186e2b4aa2dd40d28b5525657a8ab914ee4f52a2dc1270c761c04239540d8c761b1402e52418d8a49029eacacf101d4ca658982c30e022c3256dc9e711ba2b6a676c53b19d94a963b491fca52f08fc8eb8b5895b72c4406583d31c92584c07784af07da0eea369c8350a821d020e3c06317121b4c5018a2915b6071a67cc6c70df5071e5b881c7163a2a8e3b59174838f20d455181c7171d2b6e3eb8aa3aafe2e420e3c6c523b2071c5c546d3971255fcb4c8b908b2f2c741e88b4b0a5a0d64889448b901226ac26f40bf817e4d1c2458ac51512291c59e8b37166a2ccc59d8b450ec6176431d90110d8a27642cb89c922722a8a2cbc5410a8618ec2ec8763148e2b146868da11aa6399c077823f18322cbc39283bd162a2a0c91b892b0da65672245c0bf268e33e4aaa8063252e2b6c5da8bad14c62a945708b9516ee4d6caf7863b254a2c8c3b590d3068a1dac31d85d9133e24b46868da10c3e24ac70485430c76165c245886121862f54411901904363e4a952cb9527aa) (ReplayFast.packedGroup 6 0x71c29580bf136a2e245b88b8717222e2cb3e87ab0ec643245a584831bb250ca4dac52b038e02fc4da8e2f1b8d52165db8d13164d51d61e283cb16294d865978b55169242c458b4dc7a756505464d878117d6210ca2c83c307f6388c646848326c21ae4a258a29127236847e994fd0e82371c69f5361890618c4319853101de4d8469f963507594d86a2c893b1272279451485a7249b387c5db4c8da8ea2d524dac52b038e02fc20183a10ec243249d58beb136a115c55393cf26c23b4c06f822f17f249344aa86b9191926d629581c7017e100c1d08beb28b243249d58761136a142428185070c621ae4aa08ecf289628ac7028e91210a330a748cbf90cfe215416284309987215c2d79284936b2faca2c8e2327561d843598711040e083466186b90daa1b64a258013013228ac31a8e0501de26d47488bf90cfe2154428945521713a463b0868b1d2205b40f98151054254cc2129088a8eb2d44ade8b52936b1ae4a258a2912721a0c4da84331c425b5c23a8d3e9c474c4c5bb4d3f878a34fa710cb510f562d52661c6310c664f7c2a7811310aa0224260842a991b1ea44da4beb977a2ed4ade8bc2936b51646ec944a838f14ac05f81c70e061c144da8ed31b162fac0ba8b8916e22cd45c88b8b2cfa388c41788450d721b5436c88611bfe28a45178939113a32346618596991b05d471186d50db237fc59a8b031c422d2c64684831ada3afc2c484350f82215a4dac7050e06071c29580bf0c72194c4da94750d4e1aa45fc85d7250a323c03d883b05ea1ce2a3ac175181235b436a862b0b1202e403380eca4b31aa45fc85d7191e453e11887389c4305d41f6811b151602e425584ad01da1aa4a0149b59386273c50789b50106020403f89b9147607ac35c8ada97d71c1438181c70a5602fc76981751c461ae436a86d900222fac66193ab1b1610144218c8d26361d8439380ef10ae10d47108b45177a2e045ad8b2d16260f141ac82490c8e0114065914e9c43512c5148a2f11b224e444e925928ae120c54f84d9075207ac1ac8afa9b171c0c3828ed3021e4c6a661c1751c5e046c25580b9085a069c0764beb817e14ac38187051da605d471186d50db2004435c81c70efa3b141e183ed080632346b68d8b17d532365fc8855058a01ea5f5d3ab02ea35b442b8e21086a116c39c80ed041e02e40778beb168a2e045ad8b13105a37146618e4897d7512c51488d9191a49641ac8b3d16662cfc57d848317d549665978b491c922bf2646d2591919512ea06947529d94966496893924b2512aa3ad40d1cfa54b2646cb2f16aa2d4c57e8e7d191a36ba711c6310c66388c2e2868ca8af2de458d8b7b2677092470a522b9c0a24ea6dac57d250933ee31886330a0a308e84d868c8a5702fc295870f0e021c345658a072b8205d49158c930db2515c008916305a201ec22a84530afe308c3d3452b817e1c0467d8b8f267614ac6da53df8c6247cc34253c9abba2ed2878c327055533ee3809555017e43c46da8bb327422dfc5dd8b4314e62f245788ab52a1a2cac3b1965b07a238bc58880cb19f538be80f811507de3d5436a9589232d36d69e481751b6a324c21895bf1c5d4f26387870d1da600fc4d789cf141e26d44d98083007a020403f9327107e0ef4a42533b8ca61c343878ed3021e05d46da8633192656fc03d50f18e02555405f90f10a562ecc9d08b7f17762d0c5398bc915e22ad458887632cb64c8e06583d319f719240f5851b236234043da87b70d3a4c744cf892d19f651d26dac855250a15fc6b6452b817e1c04387870d009214ac991883f1da605d4649809b013236d431a863100f6075c1688beca6471c3c386933b279205d4649809b1b6a01ec717842d142a284c36c9323054536d642a928510a636d29e4ced3007e02049a9c83b25794cee1f6870d0e1e45245458175023612b4649928d99820ef28a4c03d007e0ef2573c51b0c8e46c43da87b7263a24d44cf897f186a159410c804715ce50d2878c6530e1a1c3c769810f02ea18d4649854ea193194c80f81150daa320e04c8634817f320c94680be9b4f369c4314fb59ffa347a761cec3237d320e05f8879017e21ec6418b8f17762ecc9ae92089ae32ff46b04c83817e21e405f887b177639b405f887b0e024d1c9b38bc90bb251643628861027728a46869248817f04ecaea813b017e2e72605c23326c102fe09d8b9726a62e64b3f8b9f268e2dcc5c18063017e115c0e38b9519061eac4148c0b169a48842419361232a083c6b84c0b8f56115c42283e327be0e3c077820f0e3e274c4f594bd185211d4157919c95ef2decb17933a82774324605813b10ea4e5c8a445d58f9e2f02297c42715ee1a2a239c365111504ee43e813b1816432403180bf08ae4a3c23994150baa255429787a9177a2e045ad8b2d22aa15ca2eac0170d522fe411594e88a5f302c09d80bf00c6115c947847321924e4ca0a8017268e25543d48ca529d2083c102919d08ea3ed45148935294111ce09d80bf00c6115c1f18aa6827721f49a390c91816018c05f84571b2611cc2ea816d29d246fc11c919d060611d44aa868f1bce18ec09d9415105214bc53e80bb1ac2266c62a8c371f6a2ef45e18b5b24522cb27dac6c5281914be9a38de70c7617641fd93570ed243c49e48d268277302c864934708e6018c05f8d9308ae))))) (q (q (q (ReplayFast.packedGroup 6 0x393c4148a29049e1edc0ac8935221a1c8a4fcc76113f22e245d69499145228ac51686470a3625fc7028ded0df615948fb91d11fed27e64fc9477170e2d7c4248e170a6218d4386810f142127e63c387610fae17ac4248ee508fa28ac5168e051bda27e470b85310c6a043c386803c93f340d45318b510c8e47dc89c8e4f295e27e43dc45eb8fae2d945a386470a36467c86991b1145a25fc3da87b71bda292c2b240afa75655540578b6f1fda2ef45c88b8114ee2ae457a8b5b168a2ed41e285eb0fb22b9c49c897f228a1cfc8414ae7886e191c4b089c91f66135c8fb9139159d17ae21b851b274a088432383c515ea2ae453b91b10f521ed47b589611392280c6968fb3227252547fb8539218d02beaaa80af16ba2dc45bc8b7716663b2427dc647115102beaaa8ae71712295c54c9477170e2d2c59a8b5f1d721f5c42493e3049e23ec70b84fb015e17aa573ce3105d62eb4a4c94cd16a62cf45148a2d145e0f14323851b125a25fc6f6889d0df615948fb95c685d738c43eb8c751dca28a45138a2b145a28bc496893912fe36844a48e051bda227481a82eb1676191c28d91f70aca52bc525cff70df50bae23e88490fae10dc47d841b149634b46ab8dc51cfe0f140f480a705d6245a525c7d716a22a345258ae698eb1f5c5278a91159a2cc45738b64850721f463a8283017e071c13f86d90daa1ae467e86530c5640746b7d08d187933f663a804b0506071c13f86b9017e33f480e83e31ade1e044214d6f87c635bc421501d8c5a40745de8b9117022cb45898b4522aa01140f58649019645d450588df07a204d280ed01d19072dc4599882d1905407680e8b8917162c0c0f5864d15b54076a2c862d276a48744179041145638146e380ab105a45d458a4dc7a2ea2c6267ed183022a0fbca5280ea98eb0fb414180bf038e09fc36c86d50d72371c329862b009240743b0877d19fa31d4846ccc1192940767ab825f240a0efa7abcfa92579371e1f681c705064ed405f827f0db21ae49f08ec51086097c651876128b241244179041145236843a085310c6a046c08a8cfd2c9e4f6c11487112a8e14243454cfd8092328c9da9459209220bc8208a2d1bda5554b638dc72bee3f4c3238b8a99072d747ab8b788507071c13f86b9017e1c0464196870f020a0c67e8b6f17222d141ad83a499fb5b1caaa939b01562d7458c8e1d15fd320e05f81c704fe1b6436a83ed190618acae483bc99070fb405f81c70e0209fc36a86b927c2210c12f8c8319fa1c3c63a870d0236452267ed5552d8e42345b78b9117022c4c5a2835b086e07ac324901d19f94236989908d171247ac5af531396ba2de48f5c849105e47aa846c761243a20bc84691eaa43b53345858b3d050a2d9a8f5c7610fae21845148da10e8214c4864c70d290542364248a4f15222b345b38b3115fe1f5c9914c83822a320a0e3c1c710f918b63b48775164914be05f961d2d5d14ae346921d0d0d07d65e08b4316fe42c459541c78a5602fc0e38d9303ea18e43298ca328b24124297862d2726505464d90c91c4518b605f9459209220bc32986390c5a1ae4a258a2d1fbf37b47ef452f8a56071c05f8d9303ea328ca2c9049105e194c31c86b30a5e326c989908d1c461ae436a862b1c7650cc70a823f0782562425595410e21423664d80bf28b24124417908d23d6371a989cde72ab211d422b94f12dda10b28f5d459219356f45868b270a36533c8ba508d99362ddc5918b09008a07ac1eb9175218e280c29888d929be18da7efd4591c76371c7e995bd19f62c0a7e9d62f0df538ee5bb8baf161233ee0f58ada8c5b02fc32986391b265abc34786a70d522fe467d928501d214c43164cfb991a51644da8dc71fbe1d8c3a08cab19f5371e9898b7099f733ec24190c8991b32345a54cfbac5e1bf24dad459175a2ddc5a884830ed2371a316c65300924fe431b811f010a07542179549157628545098271211914be1f694070c5a14bc36a86d90c563ea4392462d8c5a0264283872504b6020a297c3ed280e194c0248637023a2fb429785090106096c9a9452f8d0a174435385d283eb14ac0e380bf136a07d429786b90db2047c31a85310b4f4eac651944b145228b46d08ded0b4e2e2450d8b868b4f516467d85a71fa533ee5bb8b090c9234ba5f5c7610e824122297c63319f6426c08f868d0d0e021c90e41f5936a071c29586b3017e2fac71d86b927c247aca2c852f03ea0f8caac51eb977a2e045da8b2d178645543b190b12d362d1410796948a5f12ac42183b90ec208fc194919d085610d41da852f16f238545bd452fa8b214bc70a8b3d21622c92297d459176e2cfcb17882f0e8659bc8f543b5975a38545d741f5a8b202fc9f084ab0daa1ae43c08e230132210c31a8e9107c60ed49cd8e0b286621144308a2713da4b2c42b845903ea0cd4106852ea5971ea442992caa8672c3470e8b269c17326c5d78b231c16227a71dc6310a0e3b4c10686330f024f7c4218855076610aa5f5c0bf136a071c29583ed10861d84a0393e10c6214c42838ed3236e11d45f58b89172243245c54beb97d6516471d8e22a7c31b5436c801327c1501e255920c9c77516431893df1c7614c4283868f1da646dc23a8dc71c5e3f4c864d4070ff138be59f962f161a191c28d80cb1a01371e5d68baf105e1fe46d18e1e936b) (ReplayFast.packedGroup 6 0x2bc05f90490daa1b648cc504590f602ba757c0af10f63abc2258cb5251e54dc8e890449d5f02fc057887b07fe39b480e93ab1d5e1ae48e893672a6e2f248208ec50efa1c145148653125a012410b820f23d72d0c5ac835916862d6458891e1879236ba8e8c0bf015e1b6436a887b23331c3c903849d2b82460e3868a06a11b46c45d94eaf815e21ec80e90492a6e02fc1ff96af10f63b143be87050ca60124757849d09ce09c41554eaf817e1c149099581211a047c31b8eaf00814236043808502e601fcab182d70b42556a824c0af10f61c3c822c0bf203a02bc7578a072b8205d424f849d192628ea80ec0af093621ec1f480bf07722a2c66895690416452438695369fbf4e8499c4fd3822a0fbc9468f549dcb2db45bf8b2b1c6e2d62611cbbb18462eca764d5d908613abe2848507190514be3828703017e14bc020956e9c5b1c0c3828a109c2f0d647fd4dc3971e2c44a9c8b4317662cac689c82500193236087863499074fe43464c238eca30d20e3c1c729da2192525c0cb026917ae323864d16050a0e318863323e6308a137c1eb1621071e73e8840815f071c14180af04de17ac5b78fed177a2e045ad8b2d1626511471b45eb815e0a0c641826f2756071c13f86b90bd628a45158a2d145e24d449c897f1c0a37b444e8d130fae14b425d8ec914963ae43b190351052336c7d08aa31b56191c28d8c35295e159437d830d0d3a09d47fb8888990702bc14181c719061c0466c4c8385064eac0e3827f0d7217ac5148939015e02fc1378a2b1c0a28bc44e8da11a26320c1e18c8d038e02bc137827f0d720a0c9d585eb145e2274689883f190532363eb93ab0c5a1c048cc966115461fe4af383450a623232689cb79299a2c949488b0a990709bc05f81c7050602bc13f86b9275617ac5148939145638145168ded1b421f5c64187d7275618b4380883b2332598455187f92bce0d142988a9f191b370cb754c838c5a210c31c87011ed6579c37d917503d62be2296d477170e14b475c4a4b96ee2d4471b8b2289772d7458c8b651a262d1a137c0bf0ca602bc14193ab038e09bc9de8cd907f6210c175c7010f0109be09380af0506071c13f86b9017e197c13787811a2a4eac2f58a29127224d431695571906292c71695550f0e146c05596bf05d64864822426f85064eac0e380af04fe1ae42f58a2b1c0a18b40258ecf017e194c25d86d9191a0fec43e88432b321c1438096c90d665164403880f0f520cdc42b95b108d2119c2d781f304de0544996814e991b0a0c9d581c7015e09fc35c85eb14523684316870127564664a2c937b0155292e5c494772c6d27e61d48f29299117aea4d85ea93033afc58145eb9dca522443445a788060e82057c87d0506071c13f86b913f2169c31c8981015e4ed46518ecb28b228b47ef9048815f1e1c0e3827f0d720a0c4fc85a70c7226040248ecf04e602fc30b865f015e1c3c1fc883b278e085c10785eb177a2e445c08b13176a1d8c0f58c352abe1bea2f5d3ab191a17ac5c4947716e22c0c3eb8beb10d117ae1b58a4b0bd62de45f594988bd720a43b18e1713a6315477285eb16b9385e38f87230f52142cb5d4a4b96161d8c5254c8d975a57bc6468b0893030124389877d0e0231d41398e171cea2604b718b6e930309cc70b8e7527563b1c4c08a2d1bda3daa73acb7116060f345a54c758efa0fe40954981a7563b1c5158e0528b201241398e1713020f0c3b48aa31cea38522d3c9f9050602fc0e3827f0db21ae463a8eaf0b4e14c431a8d93023d3abe13987131d8a0f0c1fc8e17a76a4eac4548ec7145e227470b8b7116062d2c59a8b5f03d634b270bcec7145e22745168ded1456381451488d928b2260470b86491d5e079c78b8f6b0ed240ec5518e1515b652bc18681eb11113dae7e98b7a9c2f24b47188aff16022bec51f8abd15022c3457e94611b5220b421b91711f5a1da481d824f1f76089263ac1c70e021e1c4fc827f1d9e09cc14193ab017e1ae430b865f015e316463a8b6f1fda2ef45c88b8114ee2ae457a8b5b16262ed40f583cd06c2192428d88290df627244e88935127225fc44e8c270752420c26c84dd0f6a03d429c843b159d31d663a8b7116062d2c5af81eb1c4a193475a4c7598ea2de4a4c8b0b03d628b43238fd498eb1d841b587d714961924646882918ea2d7454a8b491dca3b240ac91b114523ae43db8935049e443461a4c758fae1924646876103d617ac4248ee508fa385c51685311bda18d437b909b0d1e1a2c3cd8c74991b2ddca4e8beb83d63ad2525c7d715fe53945408afd1612518452540af815e22a65b78fed2e162e42057d555275602bc5c48b4b0fae595a057d6c72aaa4eac4c08763115219240574981a43a2de2454c98116ba2ccc76488a8930317ac23e898093f3071c13f8ecf04e60a0c9d586b9017e194c20183a11d8a1d844fc93b51946512c6469459145241246d08beb0a6218d40778f6b170e2e2ca048b5e9ed7516471194592756512c5148a2d1bda28ac70289390bd63ca432391e1154533f65b88d3f166927e63b0812704e64eac30b865f0f0e02bc1b5870f13f22e445da8cfd139225fc84185310c6a1c3408789ce99fb191c6d586fb0d1e077463a8be310a6037cb064c7580fa5aea4fcc76113f22d745b88b79152a2d247e38b771dca3b24525c51b248e)) (q (ReplayFast.packedGroup 6 0x3284a7594031b0a1a3c23a94cf1c163c2c7e4952a9c1702fc38386ff271e05d43858e2f1942361423a868f0ef61d4492586b9107a0ef40869445299e53ac70593691c26032ca4a8b3e9c27545c5864757817e0ccc37f938f02ea1dec383870b1c5e18bc6508ec9086a1d5c70984572a6d384ea048e131702485c5a24757817e1bfc9c7874f0ef61c1c71786b923a2115c3ab84751bce20ec31a80ef021e42346f38e0b21f2403c7b08fc0a1f3382c6f38e2326c221a4a198a29292a3a4649c8d3e8eaf02fc37f938f19d60abc0ba90b90e9e1dec3838e2f0d721d5c6b68567107618d40878e911722423699c8b449d23382c748900f1f824f1c7b0d433274a0d64a644e91aab2388c9b094330906211470f95a10f2d382e5bb93c91c151d5e5fc8ebc8c5f13046c243b18dfe1c2c3849099249e273c4d9962d141d0cce05f86ff0e0e1c2c3848e2f0d720ccc29887570b96010493b86eb02ea18bc3148ec90172210c21a80bb0712069c43e8e91078603b46b68fd30806159c70983b1055e33ac23a8de71ec22e045a28bc3165a2ed43d590f89ec3384caaa8f61266e28a4a5e900f211a4f22a5ecf61266e28a44bf94bd144e27b4aaa8e230f1e382c84696d69c27207ca048b91168a2cb46cf8bb48763326caaa83b1201e4f248468a03145254345c08bc31c262cb2a86cf61266d423649a892d12fe0dfca9394bc876355641d88bc329ea2ed21d8cf61266e28a4513897f13da1e5ca5e4333817e1bfc383870b0e1238bc19980890daa173c041875f02ea500c6c2868f0982098c759887d10aa0ec2199d08d19820ccc3af508da11a49dc3af8081065233aa846d53b065a4232a7dc0851b0951167f79444a9ef2dfc2418b58a97b52f45c554e78ede2ed2a04c83316aa53245a853ff9a2e2ed29f1cb9f168a2d6c6b98b12a3a32f248e88b58a7933f0c5da51d1a3a22dfa6f5c1751bd6302275dc0671d7538be05f93e301121c243858707010605d4604868d0b4238bc80bd2130d6e0b5c0d5807a9c5f4f8c05f870b0e12020c0ba868d0b8a17242b386ff1812168434787070112021c9ff847517f24a1403d82f510f6130496883b10ef61d4441e94eb24960ef408693c91c5e3f264188fc89c5f53ac9b494cf1c5e403c7e180cb16022c346028af89c5f388ca048e2f0f56530a1d8c4750ebe0edc1d8826301720e3c42194cf017618e464d901726d35554a6794e70bfe4da44d088311e16301c59b8b1f110a2e62a73c5d91f933f24b6c536999365554a6785ff1342301ca738fc30a361c743d59368a9cf31744e3899b18aa387caf854e58e1602faa6fc7d12985533e7868de6a9430b2421853e3817e1c1ca5093e302ea37aeb1c8dea86670ccc3fe54c3908a530aa64c7d126c1530e3c795a11c3d5306384951ca7ff4ffc43d9581294152f68418baea94302fc37f938ea93b2ecc5ac8b2b2a3e2d0a9f1c0bf0dfe4f8aa4dc7090e1646629ffc0bf27fe1c24385808302ea560460490b917f1474624191d0a933022404395710d09525659a900f29e951165c88b45165a2c4c0068bb4a8134d6c70553ff90fa4dec05f870727c61a9c6f5938ea7c702fc604938ea78f1f445c553c18906369a9d2c7d1074935ee5b88b7317022ccc5a48b010d8a35ea68dc6c51a354e4e1f68e62a71f1c2c3849099139e2844a8b89b2a483388c5b84d1b9a3649029bdc6ff017d4d4e86b95aca6471a340ba90489d5f4bd45f68eaea5eb0fb4a035239adda10c28f5c76b1b0147465e48bb316fe2cac6028bc0a39b0d64780518398d2309a0fac1f5176544363818705010142366758080a0931c0c3828082a08b31ac156429598920a545d65017aa562ed27f1c0f916010b3e60482cf058a560c0404f61904621145c59239167d3abe1f6872519820eea74fc359239928eea2c886289f71c14381956925e909fe04280871ec109662018ec4817f096443c84fb017e096436b827f10ea28ec74f8bb3171e2eecade8bc0947702fc12c86d704fe21d475784fb147612c47818e710a5f4e5c3e6852e9d5f021c60784b31fc6592a297d08d171d13ee05f82590dae09fc38284fb0e0202fc12c86d704fe21d4b5792131d5e0b5c7f8852f1d7a01ea757c8750dae12c4611d5811fe113ee38288750dae12bcac095750e06010212cc4fb015e0964132c87b2a6d096675784fb017e09fc36c86d50d7202bc43d8bc904ca4eac9918ec707fe3b143be8a290ca624b40248c75171e47ac10782a904b2085a132c0af10f602fc757827f0db21b541f48c23294a4f04381826498470fa4762877d0ca618ac024911729b23ea4b7d44fb815e21ec3809389208a3abc13f86b9171e13ec611862d17762f245958b592cb651a480b4c2384e60dac35c93ab17762f245b68ab516b22eccb2d938f28d2530c0ac87632362491c51487b7049e24d48868c2289f71c04057887b208a3abc5a18b8f27122eec5e48b6d176651a427d5045815e21ec05f8eaf04fe1b6436a83e9240e128c545906f23051f2e03380650f9540766d08dac9d5f407475790452092474435c9322a6732d6c1ac83a4a6474d9c9d5862d27fe2f22989c6530c614a365358aad15d22fd290eca63154a2b845fa51d1a08a02fc80e96af2426412405795370e0a1c0c8cc81752b021a3424e85a105ae113c03d5199808200f431b5049a08a) (ReplayFast.packedGroup 6 0x326c0fa8a7f0e1242649278a0d2c3600744dc8a0f13660d141e580bb008a03e43d5881118a604c20fac2c70e16070443c887510763fc40fa42db83820b1c43c865505b631fc54786dd009643648d141f590ea37cc0fa84b310de49dc384808284bb0b1c6f988790ef621d495e825d1a6a3fc600c81752c76048c6048607017134d6384803e8cfb0b6c1638c7f1b2e19f453f94c08cfb365c43c92e52b0211d45bf8b2b17822ecc5888b4325224ccc44242db83820b1c43c8655179e31fc6cb804b05b6590c0fac8730f9a07d216dc1a1234507061638707058e1bfc0e082db0c0619f4644d1ad0d4220fca874a078e12518a33ec603058e1c2c1cc8709235a518c35086db0dba35b40408bee85b70f8c1f683ef0cfa20fc163870b0476365c306861125ca1a8483480b305b61b6c36e8011096a51ba16dc01910f214ac04482db06aa1f149f5467d87c60fbc257883f1b2e1834972954b2b01070616386ff058e19f450381c10c0648bc644860526221a144de887107753226421897325690706163867d140e012464481c10db61b74438950729b10706163870b10f24a4c41d88750f8a35041aa8d35038229fc97391489a6b11b475b958499130b1c42186111a6a322436d86dd156e35bc972467d858e1954642867c9d6f0b6c9e54909921248526a0c263257934d61638843151e184464492e525ce1c2c8a44c8981661d441de4a07895e1c2c1dd92af137a361233ec2c710f219545e78c7f108621d49cb87c500fa183433e8b7f16562ecc5b68ce116852426ab8870b204119f616384af2a961d3443942c7858e1b5c94c864f12125a24257850729c5174e10f843706b64a6a19ec9bd07810b1e2e9870110ea174c6a08b6d173a19045dd853b121221e4163867d07da322419e467d97761da45bf9687140e10dc5a145d390ea2eec3b48b9d0c8214ec41a887916fe24245e0942d2026548c3e78da1272e142c8638a031fe2010c8ba8aa316560cdc3be83ed19120ab41199204867b242443a8d350cfa210c2e9870f067a502c38691488ba7518c3028994867b21e448488751a6a0b1c33e80491ca6561403485d30e1a154475b926f2a3e0cf403f526f896e12d47ab467d8f02322400542c790ea242469a865507de210c3c0800b0db61b74438886d0cfa5364a87825f058e49d269ac399095e3c0c387913b1a6948361e88af8a40b561411882ad05fe1ce27f8c9090caa0fbc42195990c22035c7f8800b0db61b7443894d90e0641bc0404ff1895e13ea644c6db0dba21c490694d8921321d443c890916fe350464486d70c9e4a642988bbb17821f3c5ac883705061da46e48da11406201c8ba939704b22caa644c875121232246a0cf030e1e35047de9206991321d45dd8769173a190429d8b59106e21e45bf8ab515e229cca1690131782279c4f48da1272e1eb43d787cf11ba37b47148a031912431c8ba8b431fee2cac1e2915b0dfa47ec722961303264f52722c65504b13226484870510ea2f3c3818e451fe2048c6444fbd8db6160c346870d2be506860f981a124dd35060438fbc9a6b3ef45f7490990ea21e46a0800b121219545e788430806509a484cd412d123504005887510f22db45dd8b7f16b22c445ce847703d60f3432193a901f24cf449e89391a6a23744b08bb3026624240218b2b240a21cc00583f92a3e0214b2592bd0e1e09c2a8fc873001643c489d85c9284b364c90a50f19eae480c878520580160fe47ea808503a24af4ac796a904e13f5682784b9198248126a0c87510f21b5c36d86dd10e221b47ea8bcf0caa2d0c5dd8b9d240e5094201825910862ecc29d8d41178219f4a8786a524ea4364163829923450b1e16383490669547606b8610979f19548d080e307f6578c32a83fb179e01f44214fd590f221d435c86d716fe2db45ac8b11173a07ac32193a91faa24f2a86cd3d0df54cf65b68b7f16b22c445a1933d173953ce3208470a99f14ecb6754bd8c0646a43d3530d87f25712862d30d16f5277e4ef917493c7278c41290c4a92b53cc5b35409a35201f29b0d4b70c254c365bc91db16e54ad63e2807c99db190c3b58ceca267411c40349e38a7620d412483cf01f244cc4f150178eea2c62759d2b514f9382e5bd8fc129851ff6020803f01021d7c38387fc8eaf02fc13287570dba12cc986870b02e612cca7d47578eae21e4132475784ca02fc70586b90db6405c3bd87770e164d8400c817500223acc7648f0310ea20f43ab839301aa500e9c78bb2a74b50cc5bd538f96fe2cac70e8b10a6c3099470580bf202e1dec3bb87610db642349b0536996e22c745c38e1d16054d8600a8dff23de588c821870713861eac68b90471abd405e1328e0b0db61b5c05f870b202e006400887f509624ce6675832921f315343af5017817e1bfc1328e0b0db602fc80b908d8e12020280bcdff24ee588c3e694f52131382e05f870b1c153f26aef81f29c1702fc70582651be61c240418f6190ea481a717d4f51385382e05f82651be6005c0ba8c0900221a342c1857910ea405a6f9c4b12461281e5bf8df31655099605f8e2f0e161c1c132817303b253ea3abcebb1d7a5632199c709140d099605f83330dfe1c1c1324333817e1bfc71783330ea24e3c3ab8e0b0daa55ec91a4e0b817e1bfc199938f0ef61d443ab924b02ea1d84383870b1c5e))) (q (q (ReplayFast.packedGroup 6 0x746a28c19058a32245e24d4598320b1400e95b51e0635146618ea7a00e40f26f4cb6528f62d826dac5432175361e0b8868c9a8b1c3c7de4d11932a1a1c2a781cf18a109de13b868699871a8c3df952899131a8cb2889950e02518a60cc01d2ce63062629c50b2af1306600e86d726fe017c9b786b9058a29bc5588aed1b222ee45cd8b7d061214ec3b48be50ab6142c6298bc497cb1da429d897b099630dc68e8be51396342c6fa86250fb21bec2f281b303d61d1c60c8d8698a7450c6cb870d0cb6035cb084c2587c20eea16dcc25176d0b1600e8bc5058a017c00e86a30d0e21dc3428b7d23e60b6c9ef86370ca2426c0e780b718a6594462bc6030e0a34ca629c6a30d0a1a1c0b68a0d255212bc8ce948d20d2450a16dcbb90ed22efc3e786a315da2ac49b7937f17360b6c29d90fd0f5e1eb486389e71b4231146f68a030ab62a8c8ba850b067e3fdcabc91430df647ec83486c7024e46f2612cb9928f62eba536c04b028d28362138c2510ad1d4e0f18ace858b0074a0e801d058a2f12341c4b525c10b161628753003a1b5c9bf805f25be21dc32d86830a162e6c5df8d4517711a0eabc861328fa038406b8c8f0e061c1442b8e4120410b1600e8bc50ea63b3c36b801d10e21c141628f9b0a465002162c6130c1a196c07080d7191e0b1466180810d063612484cd9314da597c753475380be007436b84a1977e2ec43d582db97362efc8ed8bb880bf1c1c02f42c7acd2201a02fc6ff00bd097636b80890a96314c968890880bf097402f86d7058e1a143019631230e526a163c05f05b61b5c16387f31bd6526a163c6d71be600746078de924ee1a8c16342db803a507402f86d70d0a1a1c30182db09421d4ca63963e89431b5c25042db8dae1a1c342801d1be630240b9957123320b6c00987f31bd1017e38386ff00be0976351825c93731c2443984b918a60cbc87c414590e6051425a826324ee17143af41458972314c229405f828a017c00e86850c0655e44dc8bc4940f1c24385807e93731a14301868710ee5944a69808700d21c242c447338e6601f23a6cbc123362eca250d63310e5017e00e86ff283a017a229c7f504c226e202fc01d08a6017c5e24453803a364202fc01d028a4b7c32d86db0e12153402f870b0fea020443b875f01ae09841349143193638d442b843516d62efc5d88b2916ae2df43d58d5f135643fa02fc01d283a00746c8870b028a007438486ff2812503c040805f0c250516383814484bb00745e24145803a1c24a0e801d04ba37cc0a286850d0e30240b982db1bd21fcc81e42db8e161d3481088730b464cba162cc8f10ae36d4661425d828a502400e8d91003a1c2c258825d0e1202040ba936100be183212ed2750d421a8c33f82c52ab622020a2c1450dfe281c0a2801d1f361c2c38486ff04ba5002163cc090941051637f82c71be6007422986a31b2e1a1c8a18685181255e443b865b02e605140a1957105b61286385957285b71c2c93b962323de41347ab82db1385114e163801d08a637a43f98df309421a1c0b9903c89431284163801d1bd21fcc6f99275207a05cc85c42c7858e2834385801d0c26183432d80d7211a3642506c4a12a950b1e22982c71b2d114e00e8880858f007432d88810d461b6c36e870b0c26035c436908d24ed00fe53a8c5711090076163801d0dae30b494c854b0a9200fc38381c1898e1624295806721cd00fe16386d7253215242a5864f0e1600fc6f58ed2803b0b1c383801c807f1c1c163401d858e1bfc00e81c1007e180c644403f83820b1c503801d038220f4163870b0c061b6c9eb825d1ada21b4384803f0ebd097635091ac83830b1c2298d970c22070406b94c08383114c30686a10c222a3c12e81c1058e21e45068c531a224b9483480190a55344606e870b0e125aaa506c4531b2e007416388790d721b6c36e94030ef60fe4972886d003200442a6833384c21d7a12ec01d0786070443c84531b2e4e5c12e8bcf0806326c5bf8b5916562ecc5a1945d1abe0d646dd8a0084bb09742298611017621e46cb801d07860704163833307f24b94ac0847516b22e745888b430c8235cc6a896128cfb07a426c43338e16101406e833288a720fc00e425d803a20fc12e42dbaa4226ba0fac8f508a60bd4218401d858e1bfc00e82c710f2180c16d86550c0a22ec34286db009207d216dc84310ea4ad200ec2c70dfe007416381c110f20b6c33e8c531a2231fc5068875272e34d43e68b7f16b22e745d98b6d16221dbc9d4922b100d3fc63b788069a230b6c00e81c110f234446cb861101762dfc5ac8b9d16da53cc5884d3590e60744384852a9a230b6c00e81c110f218e46888613017621d45bf8b59173a2db42388b109a23007443c81c105b61a8c5bf8b59173a2cac5b68b1108ee50649484a0d90f20b1c0e08c532c621a943508a0c98a71fcca4b4a0d9a221fd4918832f107626e63af87090a9919f643c82c705b6012436d86dd03eb07d435c887510f2500a00ec2c70dfe0b6c00e8879058e012436d86dd03ea1c2c4dc8a7f0cf926e60e08ed10dba1b6c43c89b902ea004405c8ec90962036c85c916c93730b1c38588790cfb423436e86db0d72588c8ae91ef1c3a410a12ec60d10e2552a0fac77b18fe21b47ab82610ebe1c247ec401d83820b6c024867d04ba18e4163870b10f2) (ReplayFast.packedGroup 6 0x2dac2ec83610db912a66c88b68853f068c167829f07324aa425787f317de05cc3858d84853f1bfc25484b3059e007414f89b98f9a1fcc008832686933fdc2b2429f803a2aac5c68457059e12a425989b924ee16c4aa7847526562f2c65d8a6f15622bb45cd8bbf16fa2ec41a485d9053e345ca298cdf0d8e277434e869b0dde0f0c6924aab9372007416784a908ea12cc5c692770b624cac5e58cbb14de2ac45768b9b177e2df45d88b4106920a7c68b93bb28a61b1c4ee869d0d361bbc69249b9803a0b3c0d184a90ec22e345e589b90d0e1a3c1a49452937312cc0ba903d12b31c24385808289632aac59444a9834621cc3f987cd0dfe068c6f582cf003a0c9c0b986870d1e32ec5e5945308a72e341a4c51b17610c9e6ff8015002638bcb1142cf803a0b3c05f8707059e068c1a4801d017e02143ab92310e1221d425a84a9011207042958633270620ec329883f00921bfc3858fd5064d0d2600e82cf017e1c1c044801d059e02fc0d187570e1207042958085270602243fa92310dfe21d425a84a90e160d244dc804b107a0664193ca7d1b850b3e5e281a308a62e6c16783270e0e00743f88e71226a0224b40854f0cba3144087947e864f0b3c0d1845317360c9c37f80890e060704b7e4327977e00745c68bb1064e0cb6ade8bb8864f2efc00e8b8d01121c2468b81c113b63144622853121050b3e0d18453173600745c68aed156202140448f031be612c46f582cf10ee2efc4398b4116fa480c196882d064e42ac1e0843501de045458792671c922ec45e688d70f5632bc65b96030e3a581438f4327834612c44398327065a21dc5be8df317723c0c5df80891bd62d5c6f8870513f6256422c87c3060e08c43b490bb165137c66f9801d171a2ee47818bbf2b7a2ec23cdc79b1be1364668b8b6492b32fe4ac144cd8d8e44c2229cbc508a6126643b8b7c88a7185c6c8801d00c6114c6c8801d0c2e2f2c0d18bb9202a0cb43b482cf17723c0c5df8aed1562185c18484cd0d8e1b0c03b8959211a2d042628b291ee20d143e7840f10b242ec5ab8499215610d426b91fd12c142ee1a287cf22ce48a2846cbbf04e62bca266cf0309990b3e22b82cea0e740ec9ea5015896221ca167c2cf0f322fe26c8c01d0c2e068c9188df30dfe553c22985d9096a4cac5b58b5717620d843838bbf0dbb213447c89d31a2d1b6ead98acf115610e426b46d7887222aa0d1c6db0dba068c36b92068f0721e48f746d790ea068c6c846578e0e02fa0d1c01d0dae068c78180630e0e068e0d188792ce6068a229c01d1719068e36d86d7003a068c05f87830cae114a76dcedb16ed195e1a48c9a88a7068c3c181a308a6195a6c9c875272d195e43a8bc088a7068c00e80bf0dae1b6c32b845299c318ec5b04c1b910a2dda32bc34910ea4e5c60d865716fd306e68b8bb28caf32bc5008811068a2caa229c01d03461d5c05f86db0dae1ae45c18b8b16be114c3c186410cad1e0e00e937a8caf1c9c4268b870f56195a393c3e3255d195e5b88b4b06c22e0c41c8b8715322b541a48b1d1abe280c5048d0d1bda37d484886570cff21d49c44657926a246c38f871d0bca41cc01444538dfe2cd45b88b870f56338458e83498ef6114a0d1c6d7003a068c1a480630962195c2038bcc8caf0d2432b4407880e499a32bc6b91772007436b8bcb17362e34266d3dd177d101e0ba8c9d11010d2637f8bb10ede007436b8b7d03461ae45d88349265609a425a83b925760f843c143498d720a7e5df8bb10f562e345cd85d916fa2bb45588a6f1796345c14f89d313b632bc34d869d1a3a37b4500861f054314dc40887530df508de10782168347007436b823700c6007436b86b903461a3c37f829f977e2e6c5d88b8d139a557c68b41a3978a068c438829e83471bfc36b86db08a61b743fa801d0d72012c32b87090a9a1d7c13484070346468c80a41a383e6068cb2f429f8dfe1b6c36b86dd0e161fd411b801d0f0a0a7c130805f0e12215c72085890d1605ac23583492aa50a7e3c282610fea1ae465290d9053e0cd417c82d8853f1e1432b829f05424abc8d18b4116d62e6c5be8b8d16ae4634587423790da12c400e86d70db6220433f8727211a306c00c817519d635b42c494b70b46364c39c823704e62efc5be8bb9099a2e3260dc4b1110242ec33fcbf90cfe306a85dc6d7211a4434250508d8e4e12c436d86d700be006499c501596fa2ec43c1cb291c3a2c3a393cbc50ec2007436b86b90e4e4a1c2c690150f0609cc5df8b7d15e62e3280acbcb0dfe2bb45df8b7d17622e3468b87ab0a36276c6578c451bda28042b286fb28e62042809cd1717291c9e25888530e4e05d42164727a0261c9c6525013991e017c3bf45058a0a1a32803cac5202a2b027decb0916464e8c5198b769a8b1d045dd4d11896a4ba2644c271054914162e285050a553066b258fbc82ef019c2be807f02ed22663518c8f12a91e6625895d2859f0b3c8b9400f83d60f3400742c5ab62422c93141719c82215a02fc7090e16020200ec01d18320b14644805f283a2654343817124c9017e00e941d00be00745dc8bb11912021c3b48d4516d6306416289950d0a3444a318b9b26fe55e429d8b4106b620ac80387cd0f32350ca3d89e113ce2f1465b8c452286215c2ad80bb086a2262803cc190d0e3ef60e888729913)) (q (ReplayFast.packedGroup 6 0x5c909925314aa09fc03d8007003a1d5c05f8c87009606646e1427f87de0fb46e14137800e007405f82cf034626e4439407b90ea001a031cb8b16be2e1c426876f058e466a003cbc500f62dac00e8b8d000e0b3c0d18063026e44ec3f7858319262f843cd847510ee3ac40a9885116822df429887a7086e0d6ca7c82af0832420a09bc06300f6001c16781a3207a04dc383811d0132314209bd03d026e314475881d50b0a09fc73841378e0214c43839525177200745c68bb1179a04dc3e6874113ce311484141378e0e39c489a854e80c701ec00381a300c621dc5738bdf026e314408a88b6826f2efc8bc887717be2ee43e7800b16fa39c423a808716d6213400e85c50a8e1a1434694250ed22fe442885d724b2054c39c8b29046a45d45a08a0112924f0a031c1a3000e0b3c81e80631ce21fec3e68bbf1eb60074a7a8b8c80f7001c16781a300f62f1425792a9003a2e345768ab1026e21dc5df8b7d053e1fcc2e485cd0d0a1a34628868f17f203bc08a8aef161e5bb4aa78bb1179a2aec3d58b411c92580c46b429fa55240f414f81138eba294203dcbc516ae00745c68007059e068c09b887716fa0cb4382811313f61bfc628952501de4c8c2bc85810b924a14810932d1ce201ec0ba810f08ea0b5c58781f5168234fc6a88e488dbb277c6d64113800e1c140d182cf026e007481e8deb0dba4b6c628863102261972196c137177e2ec400e8b8d0f5630cc6288793065a40f4077887716fa2d5c00e8b8d213a256423a8b0f213611141e6868d0d0e15e43478bf903ea2d041ac8e4911ae235462e8be71a3e20741d4479381de21dc5be801d171a12cc607817302261f343468687193a2c3c2b38855168210bc72482af11ae27b43c94c33826e2efc00e8b8d065a152c2a4903d184b05cc295425d810e152c12e85791d612f7e043854b04ba15e46194aefa55217249914ae7a2f2413c7384a6996f245d459249fb8b8a4c8a4d1ccfd169525662a58c51021e256245bc01d0cba5a023d0d083175909fe38787a11b0e4662031c1d503a214146284007803a001c13f870700c5140662e8cb70a0217ea165c7db05951e6e3f78583010e1e6c5f0868d0f4e21549c18a6907291ec65b88b3520f22c0a39ec249051909fe00382cf034604dc75385830e1e1a340ba870d13f504de39e903d04fe12cc3d881368e7b1fbc39e47b182e63a0c03f87a319d51cf62c18bdf2b4a214416687a689e72d541b08b68894327946d64007800e2f12203c0d52c2905163858a7c805321cc25b814517bd001e43b801d059e001c014806303464aa436e85c92646128214fc7fb255100b606a8392801f0bd416b4007805200740318b5716fa0b3c0d186dd000e0f0c9dd83cd07962d045878b2908ae4f3c06a838f045e08a45fc9572800f068c1678029003a018c36e8b9b16ae2efc00389e1177e43f45dc40078b6200740318bb916fa2e6c9b78bcb195e31744f6829f1682115c01689ad136234344f288df139248a45948007179a08cc0a4838f01760fdc0078b0e800f2df400386c7269100b65a08457003a2e342ec8bb916fa1334003876b179a2ca41198149071e02ec1fb8b0f2dda03e40078c9d0c46235423a873d2c1d001e003893b13ca43f2003cb4108ae1f3c5be801d171a001c40a8819276e00b487b83a7161e0924594836984660fdc1c7402d95da2ac432f847508fe467464e92cb11260abc0ba8955131e34ec5fc84f32891001e5a0840f16fa00745c68aed156229bc0168bb1080e11d400381810d3a323c6b0895501762fe411a8148800f1f3c003836506c60da44f48da1113a280c25888071ff21eb419f844709ad001e3e79325074e001400386d304a23fe46d08a03096100b622b87cf15da29bc3d585730e3e2ca4107838f07ee2c3c0f5802d1406201a14fcbb90ed231742d88bb90f9e2df45cd801d171a2bb45588a6f26de2f2c14f89ad136238144f28e29096243541cf8e7f22b6430cb388bd4853f2e6c00e8b8d18ba2f2c2d88bb916fa2ac49b78af3049248a460a85d92a5e20b43e78bf3228a3684501829e8dbb1fec09b903c89630d0c3d7880886d31b4c6098bf2853f40d464b85d9099a11fc5ea88070f5a3c820aec16d191d04de2598872805321dc36e829f003a2f2c5cd8bbf0dfe00745c685d916d62df45768ab114de068c167954f176222dc5a0813709622ca41b4903d0b621fccb35815d00520f0c3d8908b10aa59d23d8c01d19be2e320aec7ab109a1f5415d8d812cd230a2014c7ab068a00a42ec815d17aa1ec44b089351a2d1ec60c686da86d30d143d5884d096e21cc3e68d811402282c4f6889d18522bbc5879291082628ca0aecef918d21ec2014c5d90d8e078c26e896112ca24d46f687b10e3a1c7c6a791390a2a17dc014836902ba03f40584137a59212dc09b48b796d62df400e8b8d059e068c32f803f165222dc1e183d3161e1c24643810d0e1600f245bcb7d086e0d6c4d18aed156229bc13188b7207a4b74a5c8b0e916f2df421b884d15da2ac453785b10fe659aca7a8d1713a6277449a8947126622dc5734137a58604dc5f64aef8222309209bc01d2586593c09b949904522bbc0414137a586098ca1794bb07be1c5409b8c6b05451b7637f86dc95570d146cd43418f5e0d0440446dd803a553c14f932b171a2e6c5df8b571762) (q (ReplayFast.packedGroup 6 0x20ac3d59133184d154e9d5855328b224ec49c89e51452512c35c92990a621d04a76924c8aa751649d58dff140627fc4bf8c55289637ac35c86ed20164a62087c87527561d8443d864f136a18d431880ef021e1ae468c855328b2512c5148a2b127238146ffcdff16ee2cec7178b509bff37fc4034e2f890634fa6ffd6d70f563884a968d3f16f5154e5da8bbd168a20ac5e191550f56201c5018a09126a36846f6871d0e82142c2a98dc38d1e46124dac06910ea4eac3b0887b0c9e14c48318aef230a365c34789b503462ed45de8bc322aa1d043d58dd4936b1c3c6e141a3a75651644da81a31bd737ac6f8c845108e2e926f5c86110c637ac35f8b74834728a45158da11c0a1d040d18bb69bd7120ca968b4f1c421afc74584cf254d370e2838ed29a331c343878ed294b31dec41e864f1a32461452c8c0e9b371afc5d14d198ef620f43be8c9318a234646cd8a5994b2391a6cdc64f10ea21ec3be883d0ef6324c08d811d1b3618c471380e51b86422c6f3d49100d5370e2d5852100fa25548a486e9236e022471f4d9ba0c613fc61580410d5616ac04491b712aa12fa68cc64f0efa1dec6498c511a32361e3078d518d5646b269aca2d1bda3dea692c82b06fd346608d941101cd33f679a907899d725cc35190809927193c8438c2c98a3193c6108c33810e075c61592989843111408f860f00321aac2944c0f8c224b94059801917c330b4a35863497bf03e441c864320592bbe32a951c8be317c45e34ae78f6a34622f8c5f102ee2ed4a738935172225fc5738565177a30d4021882b126a083c10f821904422cb48478b5b0e3a24b44cf8af5157229dc3d487b5179250d43478f9310ae228c21a8e9f008d2b9e5c8882b133e24d457a8ab914ee1cec6138375017e30d43da8bab04321a44a1a4a41886a20ac4cf89350c0217ec1bb868f1a6e3f32506d115175527ee7c38dcc93bf25ec68e9114939f08d403548f39b2a2d6a19cc20f06f507b629a853917ad06ce84886fb036641f40f688f311561edc19c8810938741845c649c1970e1a445d049b997521a445c7495990e24b8a46bcb3b1742176c348920e853b0fbc86880e30caa47244218293053a0ee472188d702a1241663f8263190e1dec09f92bc91af590c7e448d5972251dc6f348b7a7925a9a454c1d70dc922665c88fef0c01213615582a9069e08f23fdcb8d20c21adc2ff479b81aa2902372c6e5000e1baa3c9c6df0c611d765dc8bf3177d1b1e00391c28d873b1c5e346b78bb617645c9434dac8201aa130c261069a0aaa19dc33b08f23cc2340c20f0e45188e0728067211620fc1c8458181ca0fec32a927102a115661e58249184236b22a6cb9f1dc243ca2a3c5db175514be4d08c5d0996271c2b28ff70df902be5c881770be202bc2978baa815f131438380ae8a7b272c4d08b910bfa17ec37e80bb1fde07748e7452f965a539c5da88290bb61a442fd8f49134231745e38b9f0996271c8418fa31b5614c458986b92625131e2388c7f017d11c620183ff07da0fe42388265115111c61fc840307fe2eac5a28b8116262e440f583978d22447c3248cbe85cb2d6c5b78b450c2e10dc23b832c84ab2d6c5c08b13079a07ac07c86171cae2bd455c8a7705ca09545b793a908e2365449b893d127202ec36186c7195e237448f8ded12c204cc3118cf9252213645ea8b2d086a06441fc86db072e35d42ac8557041e08cc3908bb484ab2c4c0f5845704ca1a8c42b825509720fe441f8b2d12e64a4405d896111b204ba25cc39123260394181806a84ab099422b86a310ae2c4c30b85a30b561ef434286130d7209549a742e588ea3fb48ce8c9d08ae09940b686a31132283442b868517c60be465087c91d8616ac1c7883f0c19095605d8255025e419c81642559756099406e870b0e12273a083c1f9061a0b9412a8107068d11b612a8901120a221c03b85e30d8614f430f432d968a4f8c589893912c23afa14fc7ef0fda153a13fc00727ee01ec13f8bc5053e10645c68647000e2f1c9fb86b9177e227c5168ded145638145138949145224b43e88b57178e2bb453784c51b561bec40394af0d1e1a743d48f9310ae4cfc479843508c22dac5a08e5d1d3e06c40f6429f8d722efc5e2832d053e10663b483578dfe2ee214fc639053d0cb635180071b2e25cc96f9311267e066c647429f8bda001c5e3889f145a37b45158e050fa22bb4537865f053e1bd2167cfef099a2e7a163c1b503660ea214fc8070df6063c3d687af138109fe5d88bbf000e2f1c9fb86b91976383212eca2b1c0a068e3d588068333010c2b241779722146c5da416b8f564d0444f407b800e21fa014c3cd161d007600a80110026270a003c01d000e02fc3838007003a02fc37f807b003a14bc0144137a86253a2014c0070052068c043801d1a6a02fa014c01d000e1d5c05f82cf034604dc43c886f005209749604029803a001c05f82cf00f6068c38483570eae04dc43c84b910de066438580292426494c0b585d1010615e434086b70352295405c83b7021a1d7c3bd8dc282d700442958177242900a63e2801d0eae1a1c342938302ee020c2bc816b00d600a4a78846d04fd00a600e8757017e1dec014427f86aa3ada0bbc01102ee16220ccc01d000e1d5c03d80bf059e068c384813710f212e42a685050b8a4e0c90a8685098e) (ReplayFast.packedGroup 6 0x40343eb91a515a500460098011002a0bbc962804100763ea437f89b30ede00744d7877b0ffa1d7c84c80070f9a21e43d58adf100e3d5c50183ed080634348be8bdf22b900760098011002a1bfc4d982ef258a0074018900d000e2b7c35d8e1d0f0500c600e80130022005437f89b305de4b143628e1d226e47ba00ec013002a00441938a110dfe26cc3b782ef258a46f44c9895b22ba007480686c5264e00c403a91590a6e27144ff897b243642446b29175295e3bfa00ec013002a004437f8273036641344d9870710f21fb400e91ef17de00fc4cc403185de4b1436280308fdb0d6417792c51072005400980110dfe26cc003870715be00742f0903883670bbc00a8013002200ec5f68d6f1a4100c6009801500220c9c37f82ef258a4c9c01891d9213100c60098011002a26cc3b782ef258a46f44c9895b006228a45158a2d1a1a38146f69175295e3e8484886f50366224403089bf0d3d0c9e0098011002a1bfc4d9876f05de4b148de899312b600c42f685d91052146c7a48997000e099480689990d8a20c499388491bf221845148a2b145a267c4bf8d0d1c0a37b477c8fa31aa645d40d942ef9da620ec177917d1da6194c8ae8013002a00445f48a11237a0c9c8f880bf15be1a443f69043079e1cfc8d191ee8fdb004c00a80110fda00ec8d18f568fdb20fc76943278022004c00a8be900823ea43fe86ff0ebe1fb43e6832685df004c00a801122923b4c329915d002600540088be914222fb47d48c3d209a032c8de899312b60fa41f691ef208607ac1a280450eea313c46d88d91c0a132c4b089c9102245d42b18a3325221bec6ba82ef063a110c0e14ed38022004c00a8ed295d703e46fb8aeb1aa536762ed8d9d0ab946f60088013002a18e47698641258940e64259038a34721ec9035199992618428c9c5cb0505463630891878b52389a44acb9d1622190c44a4ea39d863a8c5d45179906645ce8e68d28a2db099c71f51058d7e36aa658c51b0ee619246588d16a09f193c1fd858101c6413c0a6815110f644127e4c3fb1b9a3d540e58fc8a2631dc470e8fa3130a25fc44e8a032522217c8ba4d998a362b745508a5f226234045b180bb1b31459e43a8ba8a2b753d43e89151975221d45d5513ba5aa4b0a89ac47d0ede33748919027159e22d469584390f6e292426d51318ede146c68086fd019227244e389c5133e46e462a8d7f0f6e1ed466e9123204e2fd2755c45511ea1fdc2188ec90f3a3aaa886c5a9072a50c430586b08c7f2d6c5cf8b9116262e045b7863f1b2943e61f68ec4a1cf15bc3f1878ea1ab2b740038af4a1771b1435d8b5b000e2d3a846ce270c22421e29286b4a1031a445ac810f1695419e5a98b5b27561f5c35f884710c141864ef8cec8e7f0d143b4804503d61bf44e489cb121625fc7028d890ac61cfc551504f8caa16045e79301234240862d486b4a02b019435a500b97be2c2236bc43b0dad3fbe5e48fed8d7e2ea27ead62f16f5220e4418134912b2c445bf889516b1281e384805f8e16281c02f808324ed38fe53e80b31d652ade1f18ca11c7e428464a82672d26006455b48a9990e1a1c345862b0b8e22a244acbc926ba22527c9cc3b1b4a4ea277ec8df02653a5651489391a1a3a52699cd33278a01fca0293e89c1f28a449c8f28941f1c2c3848a0e89eb01140f588d9127225fc099927f0ac63e8c70780f109ea3bf274ace9514453e1e5ca882917053d7e3488de49eb71b146668c4109d13c867f780070d6d39ae218842b03a2458a35bce6b0d6e2e0a781cfed21f65222549ca9317253b0e28d8bb29a1f146c6874eb7969e120c5ba4eb181ca183a735c6b71cd53a9e5828db116e53a4687d8e7694db0fec7e48a6c9a3347a409a46098c1250a24bac359086e34624b8d23f1792596c43045bb92e225d445a80590b7652ba6f5d0b922a210b21dfcd2909063a4451441198d7e2d3a087c64f10ea21ec08788430b4e31641e183ed02320efc6f5868f0d561a8c42a87070e121c2c8d6861101764cb4a438c2d0a961ae437481bf1c623a9c9da8e71145228b44968ded1ef62bec5848b0115fe20ac7af4e5992ba31544b08939106639647bc89f89d4f2e045898b4516b62dbc0f5864d28b634b26f5c3bf021e169c43a864f10860fb408c804918b221ec8c28e270c0633ac6f58c2109fe152c294806700d2039c8e086e9010a0d4c3ad82a68aa738c47388a29145e24e444e85531066444c1d3848d16b926d64da88330aa539c699b884110662d245a387d1130d308631a863103ae30826f5d1ad00ce01a4073801704790efe37f81198c9e043c42183ed078631642d3887b10ea0efc6f58523192604647138e2f9866111208cd09b01de215438287011da604646ff8ec90c5d37fe9d593b51bfe2e045898b4516b62dbc0f58ca79a5a329c6ab4dffa8b229645148a2f127222744da4deb821e46147238851229d34667db8d2c877f043c2d3864f18b2210c1f683be98a32d9450d8b66936b38c44da4a599cb6522443149b593f2154e5978afd169241ec5a343bf8c9e303c6288c92821f21ec43a864f0efa20f43bd8a59260e043c08a8f691b7e324c2e58a8f1b2e43643748dcd097a0a641df410f8ec221ec43a864f021e391c8c28e270a16324c07080d701de01ac2d5852100fa3b4c3878553176a2ef45a28bc322aa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22cc3808d3491672b2c6088dc110d221d40d1873b268e3b8422b8c0b026e21ec0b480b5191e0e444aa83e30d1e1c0468188b311e2512a6e0c45718222b2c09b80170e0234d405b80b5072235be41f931a9a6b115c218956b00ca35ba0d1cacb10ea21ec43484570346304437f870116f22c2c5de8b89174651640f586490d221afc42386f7138e27144b68c5520ea44fc43341a3834604dc565801710ea21a422b81891a6a35b405d96ed01b210c46b7956b17c61c1c4aa8b0b177a2e245d68ba30d1e07ac32485db10521afc9694d7199fe17fa6b7c06905f21ac44aa4d6d959604dc00b845714aa01a403286b1058934d65088137159621d443d845701ba3704327810f097a53c48df84c10862022405b8dee83472b2c09b887510f621a422b81a316e62e7c5cb86ff14222e5423a8c6501ba0e4438383f907c62e6458f8e57180931965cf8b93108e3b8499a86b717063e1c3488ea7139227144cf8c550bfe219405d8e5717df0f8c1c841a390f6068c6088bef18631bfc5bc4c11826e115c06e8dc1072208d441f8e470c1d2fbe22b8869026e068c00b8bef071e0e4411a96ed0e0255aa5f7c86910ea068c1f186ff17dd068e43a8acb1dc204dc43d886908ae0624508847503462eac5898bb50bc207ac3218c3117221a444148de50dee2d6c4e483e3133e3042618c64301ba0e441f1883f16b6183c3478de4959704dc00c801710ea21ec1328bed181235b4a1e8acb1f35284609b801708ae327405a8abb14a9068e7708c3103460f8c1c88a112159068e99a86b703462c1c5c28aeb169d30c600c801701ba37041c88a5507f20f8c41f806906060bd40fa860f1cd6054c0b7868f098202242c387a718ca30c2661c6431bc93196422883123b2289c517896d113a319459085e10ce931966029291161130c65868ba516aa190c2f08de494234cd435b81a3160e2e145d18aeb169e0f8c1db92c3071e0e448df9238834720c48528a29145a28bc6868ded113a188407791e5160639a45c4929116964b0c58e413790d2115c09b895503462844618839101d25bb4652879d0861313e5f78ee10d6e4cd46278b5b17222eac7af8b12989f313c5c28b4b1cd2211c3eb8030989f313c5a78b510d2242944148d70989f2bac5848b0710523ae442391a70fae0e8c0184bef96162fbc5de4c319422068c09b895508ae0fe45f494e900ce01947554bef972e2e245758b5297d30c0c509c20704712846508813712aa1f0c3dd8457034621a4b7687052ad5284609b89550e5e05220d1c13712aa115c0d18c8f0f82039425c8149107e1cdc30a41a3834604dc4aa8a11142625545f487c90b5618325f4ceb117c5284e43d8a1310d2115c41f883b071e12e40248205237e1ef416b8329055528460c481a3026e25543d4887510f621a422b919d086211d40e88a11072212e48b487bd0b4616ac34291851b2e1ae4650863909822a9c8a490ad0e1208fc9a38be917862ef48ed8b9e97d35164a0693bf145227146d08adf14ba38ea56fcd2f161529763b18742942310c441f860d0c1e16ac3fb41a3826e255422b806900ca0be43e184b9141e20fc8d68d96826f21d443d886908ae1a3c4288bed14ba04dc72386ad261a0b3417a82c9071e443456f83e3107a2fa439c81bf0312141c3849299282a3b849ab943303462e7c3d591da8347505414a81a30a76488209bc137040a0bd456f8bef0e0628425f7cadf01d21c0c52a4bed8d460992508c06503522952434c45707f60e4406a838f219e1d5c06f8a0f040a2b7c17a887b10ea28445f4808510d12fa60bc8ec9098210b256fc083010201fc0084a0f88ae283a53fc8291e91284622b83fb0722037c1c790cf0eae035453f82f5040a452450891bf25ea21a638682d690cf21a440d886694ff115c8ce8431095a05e2508c45707f60e4406a838f045a1c0c8a449d799fe36aa4d9cfcb1bc62e5a311c829076326cc6d5418990ea21ec22b8b8103120fec867875716e22dd434886bf0bb628446d5418990f621d45c08b0115be188c5ba81890d1e25544eb8edb14fe0f8c41f8b491d6230c443d8875170220cc35f8be30762515a53fc457071e0e4453f91bf01ca283e944919c93af115c1fc928f29220e4425c80dd01ca1ef485a8179010a074416b919c8c47115c43d887517022c0456f86a312aa1ea431183f9021e0e4425c80dd0f7a283a311c87b10ea2e045808adf0d4625543d48edb17d22dcc36289d7107e188c53f8be3141f283c86249d78d46255443d88751702115c4b98d9701ba03942d58a0f17c612e4a2b89d697d31a8c4aa91a92309062622b887b10ea2e0458086bf03123dec508c8470d7e271c4e2896d18aa28420c4c87b10ea2e0442386bf1602207469a818895bf2ddc3ab8b7116ea1afc4df4a11a28219d4419882f1062054c5a48b7916e610c41f1913b237e0e3a4ebc3e3169126fe41486911ef626ce67f8e32935f2d5468b8b50933307ac32686fc932f34547e491d50532012a4c9c6bf1e55256e7498b868ffb1f3c8f547ed909625ba17fc2ff06a51e0e64787c30f76116c746432785e60a9a177cbe310ad06ce34885db18c901d6008903c8083218c01fd01d145100ee41a89d70e9100c641880610d9a3cea00ec5e1108e1b346fd4015843e36ea009c6a319864a72008c2ef258a00448f887691ec2) (ReplayFast.packedGroup 6 0x4f1c3eb8500920b1afca2046738eae2e145b889c7138a25b462a855d16960fb497a9141105e01245c4877b1a810b3e3ab86af10aa21d481e81370d1e3b8435b82cf266a50fc482893f16e22e147868b0303d619ca49fcee1224224fc5b9920f160924fe49f8a2d1bda479249fc8311b96429423a893f0732120c871493f927e2d249c98fc6927f483c87783ed1cc61f5c5854905a66a1adc57d8b3916662cdc0f588310ce71bdc4e389c512da31548a042cf8eae1abc43a8ee1207a04dc3478403059e2ce45998b37168a20c449f855d1b964294597901108ea398a167c4030eae1abc43a8ee10d1e0b3c48289b318fe18e43398b83172224fc8ec46738eae1abc43a8e570d6e3b8442a868f105a19cc1ac86ff18c2456c5d04c619096246cb4b89b7145245040bb446f972623c423746739cae2d3c5a68b5b0ce627324d9c905059e1d5c3578875207a1a3c4d98ee118c2353c8798ba316a645245de44c1886210ac0e884c093673b8477c4905859e1d5c35788751dc240f434792f5120a26cc77cd0c5171126ce9a38ee11366353e9a387871dc22e4c5cf884b2aa126ce8798ba3177a4464339ccc714f10b3e3ab86b70d5e21d47708855207a1a3c16792f50ce624144d94c6196e643cc5bc4905880624124d9cee118c243cc5c98b9f108e36ac66389b2992f1f5c6e54c61a68e3b845d18b97177a44647a589c712da4502339cb8b218a14063838b88859f1d5c35788751dc240f434782cf16e22e145a58b83172224fc2ae42cf8eae1abc43a8ee10d1e0b3c5a78b4d16aa3d2c3839066859f1d5c347903d0d5e21d477082cf16ea2e4c5d58ba5127e120c627870717450b3e3ab868f0d5e21d477082cf226d11be5b9855d173d0b3e1ac882d0eae1abc43a8e570d6e0b3c2378b9e859f0d643ab903d0d5e21d435b882d1cae0b3c5c0846f908e25ba167c40f0eae1a3c35788750d6e31744168e3d0c7654bc80c8c9712da395c770915d108e2bd45e18501088211bc33982cf02c6239c4488ef92bad0b3e1678d3d1a9d11be31d858f09ee34ac23785750b6631848f2450195ea2ae41e28c5d105a17fc1ac85012bad4576416835912dd45267a5855ca1c72dcc5998b4921c62c02877cb4f165e2bf42ed920e91af43bc58488d716ed43be8a490ef137e2ce2877c51b229243bc4df8b74a2930ec458350ef819607ac87785fca27f275c68f5137938e36aa890cb3916ea483c58350c5970a2e0c35b94eb223234f468550b5940a1bd2856c35910963ed2826cafb13322cca821c999170140f63ab887b0d5d40e68498b36a03b183c811900d81b601fa7d4c35923c126564ca8c0900fd3d86545870d00fd25c64b88bba9ebf2ef45c08b5b165a38dc5b74f5787c6465c04281d504da42827a4d5df03e13b6e1f18a7a85a70b4c2184de796261f445864bff860608e2553cb13160e00c45824a45976a1afc5d047fb8bb62ea23cdc49f085516ae24f80748537267c75140e987e20a6c0744527978e2e6c0188ba685371c24385879b146103a643d85ab07e203a432e852722760a6c00b801914621de63a79486853711841f8829b071e08a49f2429b88c20fc408f81d5039213c414d838e8a4f149c96192c9205602cc522452790f616ac074877908c20fc4293839101761fea293c0e910f60fc4af487790606214455386850e0e149a553c70704fd1feeaa794ab161e2d5c5cd87fb174e2ffc5ef46c38d222d3a074c0e90e0e11841f88aa710a221dc43d85ab14620e3c37f80bb2dda0c0c384954f216a149c996947d25b2416c35c86c31452267c58789c3174e2e3432491208d874fdc36142619dce2182074c70701d211841f886ff2d6e1f22074c06904c202243de870b05ae168c03385ab10f6214443b83f1146203a405992d91bcd09862d587bd0b4601a443b88511e9221ec1f880492446098416b8de7a956118451896ed086251f474245ab87e2020c2d585ad287a3b6c2308de7071d3b6e79d8edb01c60e340248bc507e21deca334f49a59e4b2279dc3f107220e3c06e8de784520206384807f80fe0202041c3f11dae117c6f340818106020403a4e85978e2c3c5d38b5716d62e6c36685e11d0a389276dc3f10722507c7d885ab0c25059e0b3868a9da721ec5e44eb190525b7a755cb6716f22d4c9d48b0a9d272c1458f8b83001a2e52746cb090ee22be2735cba10ee22c826f7cbb30ee22caa1a8c2f306a1378e91d88729b830f847aa4d99a14a31040304d6d9092213c681cb81000e2dd2632c6e10dbe01d2017c835005d3046430831d10c9143e2f0850e94232d6c5a68e571b9522ce25b807485270dacaaa843706fa0a4ca9a945090d32dd45908a7517410a4eabe8b8683132e545bb95e516c904de22b8137002e0064459818901ba0e4452a883f00d206fe29486108347022426041899166284423a818903461cec5658137002e21d443d886908ae35b405d96ed01663b2469a8c110526130404381bf01324c2a149c45710d221ec43a81371596068c4598189142211d46b680bb0166005cb768d3501b22f8c4aa868f0e76304430b83e3187a5a1c1c7829318b2083c31c8c6517562ed462594e702ee176c62f4c6598ca1afc5838b85174207ac6cc4c659e26313e3eb886698231cec6328c4f07c630f4b43838f0526302e32c8c5891672b2c09b80171822)) (q (ReplayFast.packedGroup 6 0x205c40a86750ce2338c0af81610b6615c48b440df81be0f841c8510da21a215a358c0070d6145a63c887af1f29036606c8394a2bb21d49fd515badda0e42016c02d172255fc5c640fb87c64f6a016d15b145638145c680fb17161f440168b8712b63fc2016c6ff0059456e7368b71171a03ec5c587d1102637f444f8b5f0eae44ae35f8b849ccb476456dcdd71ad1254e43d9388805b2e3c5c6887517222e3c5c4802d163a02fc4a98b84805b00b456d4d4d933207ac33086fa9a37375c44f4adb97122e1c3b180fb12b655849c49555026e2d7c409887510f62e446a68b70805b39945b880fb005a43e431c80bf170a2e2c40b8813171e21d47b08b91113e28a468692cd0efa02fc5c28b890b4e2c0c0f58ada805b00b49fd80fb1716346c2f5887b1c5b2dc45c48b03017e2e140f5912b15b71afc56d4d1b805a4fec5a5877d1712100c1d08b830a761df420183a1170603ec40b88131d8a21ec31c887516e2558468d8b90805b1df41fc812b04660fe4024802d1c5944de4e7838e81f703ec5c74d4d9bb237f2339d1751bae37f207dc0fb0e0e19ca3a9c77b0b4d19ce43d8b7110ea2e444098815017e2e245c287d70ed23d844a988610bde2c745158a2d1c0a37b455188070f521d4c31c85eb04b2555433995b08ea7295c56a8a990dea1bec7ac86950ea503ee07d87012aa9254e3b68813102a21ec7b08b71068a1f5c6a640fb971e1c1c05f8b851712163452b8ad51532205c40a813710f62d7c5b88953169649f443a8b910d7e3b2c5148a27145628bc6d0896d1c0a3c1c3b487d71c96203ca5785ef1cfe14d45678d2b03c629c407d8bf0a1b7436c4cc512b90ea2e424a9cb8f10f62dc409b8b5f0e0e1c04386870f170e01fc43a80bf170a2e245c886bf08fa50e475c811b12a544864098ad31b46372a878c819102e205420e867b12d6253a877c81329850cb65c086170659438e3988612a07b445468689c922313fb63b187d9100d068e04381a28a27221c28988aa9cef0d8485f8e769b9f373c22583f5237e0e44215879b0862126c24e8075016a066cb76909b02f2193c31a8707232530e622a83890c1e16a43084c0b895645aa55bc0e10356183a143c3450ee20a1a4fec65507f6038c0a64629a2ea2e0229ec691175617b45a28b130c921a3c29e877b07f2316489d804906661a1c9fc96ed0a620e4c10786ff0bda2ed40bb94e71872156a199c6d50db218a4878833300e914f629e89fd0ef6302a4fec6ff026e53c455b89fc8c7f021c04484be8a7b3c845cf81370c7d02be5a285ed1702191c7f683fb1a2a1dec3bb804b176a05dc414853d180e345c0578bc29fdb2e045898999139224d437f8bb51a2e3fb231fc63f04aa3b827f6c7071785130e5de84c31722262e05f854d8a9a14563488baa89872e7c5de8769080619544218259176a20ac28a8bbd0a761904285855b12fa25ec6578d1d098600bc5d54515973e365c3068bab1dc21a3c16fcf3f222907fe28a851d004e36842ed8847105e399c3eb8a1b1236569c43081ff144e28ac4b689ed1c0a41d43389035015a16cc4458915131615d43d58e8b1852338c16f4c5f920a197c5b28bb51e12317c7a14905975a20a44824c5f9026317a339c0bf0d1e2a6456a8a57170a2e1c5c48b8f026e21ec43a8f6116be2dc45c887d70bde20bca708a2b254e38140f181e90ce53d8643a86bf17213d2e0778c3c9df320a44cf86911c650b2e41b82ca91af0a6c51c8b448537235c43d829b196a2d0a14dc87b0eae3fb49c48dab0c8e0a6c4e448d78eae398c46b86bf167204dc5d44e63966604dc5bf48d790b21d5c46b813710f9317e417890491af2ce44238dab139227144cf8c551a522cbc32388d710c2219480884752725235e4178d7f167a1abe37f8b3a859f1d5c34786af026e21d442a82cf166a2ce45a285db108e1afc6d589c7138a25b462a867502a64504216882f08ea2cf443385018e0e403a167c5010eae1abc43a903d026e1a3c1678d4f18be235c5ba8b07224219240f58821103a1bdc4e489c511b231547248e6310ca03bc1f6912a91af1d5c34786af026e40f44288501059e21d46a78c5f105a21542ed884713ae347c58085eb1b56235c2fd89c7138a1df4285896d18aa1ce433a8e630e021c14118815322be10b2731cd2921dd353e5c08bab162631864d9911e98bf1afc5ba8b07019624fc5d189b31f7e1bfc5d049b398ba271c4cc493f8d7e2dd45508add14be1b2c36487d701960f4c0f5864913321da468089c91396145c4cf892d1c0a347cb0093d4859f140416787570d5e21d481e868f04e6100c32983a11d8a31fc3b0893f148a317c35f8a5f15ba2a845ba8ba30fae191c28d882f23621edc3da931d0a5e24d44d94c5f905a2e045d58bbd02ee176c719864718be28741108c4f8f6a14ba49fc757127e17c44e48daa927f1d8449f8a5f15ba2a845ba8ba317421f5c323882f0a3646c486987b70f6a24d44cf89b39b4250d461a81f91ccd24fe416884711e224144178c4f2082564c23a870f1ec124161d88bac8a030b3c3ab86af10ea40f43478a9915aa295c5b88b851722211c35f85010806194c1d08ec518fe1d845c38b89105e1f5c2f792a710c2078c0f48a2b1c0a19ce7d093d48a031d5c5c286af10ea2e4435f8847207a21543478905138a19cc62a881d10c2) (ReplayFast.packedGroup 6 0x31344e1823316522df424cd1190717281455542b5805e2f144a98007056a553c016882d168208cc7c384990e02499c39794a502360e1c1c588570172067c0bd86e118311266016802f105a2d04aa7823316522ee43b58c4d12a62f1415a8b6b16ae36b44f48e292c4e12627c3c02f0dfe553a626c02f2a9e31345df87cf06ad313601787012a9d254e017954f178e254c3eb835692a700bcaa7920b005e2f1c4a9802f10fd254e017802d105a2d04aa78235178a118415a84c508922e9c5fc8857005e1cbcaa74449805e00b45b58ab114de2bb441688171026205432f86910d7e1124130467f92d627ca15ac02f2a9e1cbc15a44d18f9e156215ac02f178a00b44168b412a9e08d44aa8bf9174e115c1198b29045a083c37f870124ce1cc45dc8bbf2ad6017405b80b5056a21dc8158bc716ae1afc99d42b5977e1f3c5be887f068a15645ab90ab095e4bb416b405d8ec21dac39c8233165100be016802f271220a402e8875176901760179389005a20a44a99555026e19fca328b77102a01747c388170c7a37e45b28ae1154a298c409935b199a317c5148a27145628b4517869b0d3a34344a48e051bda22746fa86fb03c62b3c15a843909a248743ef94c4856b20644098815083a106c812816511ca239c44582b51121254e0168829005e55549c481370cfe519402e8f870cbe42945168ded1382446233fc02f12a50176017938910f600bc016882900ba2ed45bb9555271204dca328b651026191c33f8beb174243cc347869b0d3a31347958a2b145a28bc7028ded113a1bec0f58b091a2a265c3a9876116a22c8c9d1881107963bde0468aaa989b00bc9c4802d10522ddcaaa813728ca2d945708aa514c6206440988150d721b243658ef70d0e2b3c4318153144e28ac4a48e05189a1072879c02d105200bc4099555271204dc02e8bb516ee19fca3288151dee218c5158a2d1c0a37b4555899916461d4c5844ef78e0e3f0a62fcf131e552fae4c986bf0d223c4a33fc0bf174229144e08c5e80bb19fc017c02f27f621d401793fb005a20b443d8b33005a20b40178ef714563814879805d17d62bec329825922bb2aac58a4ef7a1e60174016882d005e2fac57d8653168a204c40a8ef710c632142008a8309062cca879c02d105a00bc380900e9def00b44168813102a02fc8088d5d16712fae77b802d105a00bc5a28beb0d7e4dec59c4ef78c9600b25f5c02d105a00bc5a293fb10263bdc59c826510f62ccc5f595cc9def00b4348802f27f621ec017802d105a2ccc5a28813102a07ac37b89c518aa218437f90109dcb2cdc77b86c5000e2d1202ec02d105a00bc59b8817102a53ac02e8b450d8a37ec095c6ff167901768ae802f8dfe0174017812b173927ee63a8b2a825700b405f8ba9177626e407dc6bb21e500be017805d1a2a01244fd8b7f0dfe03ec59583f9046604ac156910105fa52ea07dcbbb0ed202fc68a8b1101f6243c6f689b913313b6e003887c93f721e402e89fb14f71bfc5dd49fb8e7602fc4fd402f80ba1ddc0178a7b10f201743be8b2b0eee2eec3b08b7f01f6241c61b805d0eee2eec3be8edb00ba2cac5ac9229265103ee58883d7008a260c6c4820f047e092407d8b5894f702fc5dd89fb979200b440988150e5726e44fd402f805a01743bb80bf17522eec3958b9d0c7a14ec0178d0d139226e488c402f817e2ea40178bba8e571df4025877700ba1d8453d87010e5527ee7f78f428e570fec39589fb1f911cae5dd8bc10f9e2cac5ac872b2452112c6d08b7f14062aaa53dc3fb2c8d1cae5e08b2b17762d64a6e9229179227a443c8e291dc9017609b805d23461ddc3be872b017e012c43d88751f921c0453d51a380ba3454024887b23460f8c8e082332976119c88051c18dfe468c1f1805d237b1c148d3d4a52ad2465a8d1c6ff234544061199100a347017468a887b10ea012409b8701017e31d453d51698dee27244e38da112da27b47839168a327462c33a516b8eea19ca53dc02d102618b4aae945922d61a4453d472b8e5620f48f1472b907a1caa8c0c39f01ea03c40f6472b80ba1c0c3958393265a20ec98d516b90b23c0c0168813102a516451d8a29145628b46d08e051bda29a46d5916b1b5a04628bec8f11d8d45ae0168813102a2c945908e378d7e3d0a53dcb6316ea19cc5904a6d8d223d0a02ec05d07c629ec02e937900ba21ec3828a6d01aa1c0c03f4a6d87c658540258eef192a051c0e58a6c94f71df453d49578e8629a202ec87b00ba255c5b98817005a18ec36288151bf630c202ec95710b204dc781802d102e205437f80bf271a3b845148a2d127234346f6805d0efa53ac9d396171b561a445908e37174501764ab8859102a04dc781938d145638145148da1017e3b848b583fb22fa1c04a2c805d04660964095814307250176016862d14d2017493d517d87f65a928b5c6ff12ae45ac09b933510f61b1440b8813102a21647818ccd1452343430f89390a763aaa8b5cb4d10f645aa224ca27129225b44f68f070ce245d48c0856f089145ae09b8b6112ae123499a8859005a205437f80bf271a3b845c98a2d0d2237b475349578dfe02fc01688750a9a2ef2224c8ab20a222c44ab8819102a112420e815f22d545d640a87af056e1e428b5c819102a34ac4588f1d116a255c15d8449083545a68c088130e82))) (q (q (ReplayFast.packedGroup 6 0x1df42d3887b0dfe235c2ce80f5072e38c408780bf005a0274024870115e606cc10782a7066e24c44eb90f3167a170441b8aa31c0a23da4ebcaf3005a275c8d18aff1616518421b88372cf2135a4ebc1eb0196275c4ba8b6293af07ac57985db0d22447c7da89a5106e22746968b6692632c045998b7516f2447c2ed88371ff9167686b859d166506ce718893116022ccc0d98b74926317ac4eb8a711262207441b8c73244529c657985eb1c6200b44eb8929126231cc90a8477201243cc47c49d7805a29c4683493f817e2bcc2f58859271651649018a591452267c4968bea91af1df42d3804918e90e5e3be85a7021e21ec37f8701171617ac71640f5821e1bfc05f887b0efa169c01682cf026e1c14380807f10ea235c9d5839716e22e2473a8b3514ae2b5454c8b0316962e2c5c28b9106b2120c2ae812910963d846d48a27086a110422183bf04a227b442b80f523f61ea476048d782361c921cbc10f017e04dc1cb887511ae275c6a78a5f15422b745ba8b0717462eac3e78cfb0d961b2449f869b0d3a2b3c5518a0313fe236462a8e4899f72eac5d18b070c9233ec5ba4d4f821e02fc2ed86911096488c9038d4e93af21d408780bf133631544eb8b0716262c2c7eac6bf1cf9235e59c869111ad275e4d288df1336315443a810f017e275c5ba8ba317563926724919501de1c9475b49d78d22353c35f89d69a9f21d46a743979faa2c345d28397167d32fe65f911ea4472c2c5d192f1167936be3c88b8a94e338c46d78b31165e11dc0f58b390d22488c37e86c101ea29c44e84d0795fa2bec6838afea4472bcc718802d294607ac6d790f3158a2a245988b2f16722cfc34886fd1f0e27244e389d1087210ec4cf896d113a17ec26e8cf90a2e47ec56786bd0ce140265798cb712be10dc74c8fb3126223749ec8c731252251c496802d20f24a6c26c841b15022c1c8d18b0d067e0d0c0f482bd0d223d1435e900897d748545f58b0716723ea45a74beb8bb61a445f588332ca548565b18b5f15fe447c5985213ae162dba901cb4924062e045ae8a271f822f6a901c65316022dc462e9203017e2de45ba911f166604dc5ae8d6d10ea1a445c092078d7e48164178f42a40732bc5b886ff0e0e59128fdc56f250147c65c0883116e547be29b855aa3d3193457f51e1967a20d459b51cf90560d6c48e50cb8a76432c68551c99746176c5c451c39742176c5c351c19642176c58e51a39606176c5834c218c6218d461081d7088a18428c0cb4d0bc22d3a8b4cb9f0bc22eaa892c6470a36367270bce17169d33f67818b61160a2cdc5b98b4d19fa34a2479cb6f162623cc5c0510d972a06242f08ba09b3b1a446ce4e1797422c8459c8b071c2e2e12880cb3516e22c745af8b03197329d465c907aa1e72ce42ed8b349d273a4c59b50db96022ccc0068b70a05f2dd423e8b62a04b2ce48528b36a03f2c9c9b58b1e817302e403f411796de0d6c5a2403d822e00f269acb1b162a2c6457c96c516390e961d28b9095e74a545b4884f1749151e2a38b9094872d545bd855d174928961fc839093872d1457d8b3316722cc459b8b2f0d9a36524c6c7ab0ee236044ff8c550d7e219a397c457029210c405a819b141d16d642287710f56360450089ed18520abc505889d13fe31548588b41166216d423a8483165e0d14215843523b228cc59b8afb15063d522dac7710f5636048588b41108a28044f6919b0ace28246f689ff18aa13144338c050d7220c44198b37165e1afc59c901f0d0a1a3c826448b9a2e2cd2224c5b5057e24644c680770d9e40ba209c48724390d5e28d8b02856b42848928c3c81b32d948988b18805f0d140f588150f9e1ff42458a01141627b444e879108264a42016c0d9005e2f14016882d16820d5c23084c5056a553c3808bbf0dfe1c14933839517721b1c05a88770f9e2e9c69a8449178d03660178bc5005a20b45a08357056a553c23085d701b2323a38ac7d11c9d175e39c87030bae215a1abc2b5005e00b44168b41178a553c5be807b13861cbc1ab843508ce40945878a4316520f7c38a804922011c56017802d2a9e2f144168b410e5e0ad403d89c306ae115c8128b7d086a2c3c5218b2907be1c045df93db04c647b438a8b6b0ec2289432e86b90c662bca812d42b01aa499a521c3451bca28ca1abc02d105a00bc5a0872f2a9e01ec4e18b7d056a0e541c780bb07c22c3ca3681eb1a02142c5218356989b11f44c98f351e61306644d8998948700bcaa782b5005a20b45a08a430f521c045df8b7d0e5e0e3c1f08b0f03d651b4a5d8b2900f6270c3fe8a091bda1bf2521c02f005a553c15a882d16821cbca5d8a430e7128963e7802f16fa2c3c0f5946d00f6270c5d38ab114de2bb440b91688e5f00bcaa78bc5005a20b45a0807b056a2d5c60c8c8f144a0e5488687010e722efc37f870524ce2ee405a80d50f9e34d4587872f16d528960178b57005e00b45be882d16822f1422b8b6b08ee10d4aa7807b13860ad437f9267177228945948c4d161e3e1e0f583cd21b537964b28ded1331313606a91c6983300bc016954f178a20b45a082b508d2036606c926692a71aec6f2472f8ec200bc03d89c316fa2ac45378aed10260f344cc89c9127236846b38e7f23021d0215ac02f178a254c43b802d105a00bc5a0954f12a6001c5d382b51736) (ReplayFast.packedGroup 6 0x23ea02fc0e70d464c4430188bb0d0a242435180e7245e25cc30186851c4e22ec37285cf10f6001c31f85b10d724c4432a89bd107e20ec0a9850b085e17b45208709235246b402f83bb10ae027421a8e410726083c2f98bc316d22e645868f9316a917ce0038f030c72197c52086eb21aa2dbc62588f316262d6ca0983cd01f217cc4a546eb9ce2289c51689491bda3c5c375818916ca504c5a846eb945224d43d5876f0e4110be073887b0d46001c5bd8b811f8210bc9178e2716e647645148a2b1b4238149e886ff16ee1eac7f8442f81ce21ec0038b811f822dec3518a41230a450c5b9947d23b2159c5148a271b4227b49e8919b0dfe2dda073c6a3000e2b2c43d80e716f62e042178d0516e647645148da10dd6365c8a1865518ae1bfc9e846eb8d4621ec0738b7b000e2e042178b730d8a47c45658b330a164c440b68ffd1c922dda217c6a310f6001c0738b8116f62b2c599810f0c9e46147138b1b085e02ec0708ffd1a662ddca64882b043e31ec44240e78d4621ec56580071482039c59f8bc30dd619543068973017603847fe8baf10562fb40878b2707a2087c6998b552a5a0d6463b8ff497db039c35186eb0caa18344b980e11ffa2ebc0038bc317324024375865512e6035c07390988dd7039c0038bc3159610bc31c864f1a0a2e64418909920dd10be35195fa81cf2b2c35180071812193c32a8bed228609dc8348ca121be1bac9168d0501ce440c62b8065085e1c1416b4d058d46005c6824c5781ce440cb2f4bed98121954327863917da1a8c43d8acb000e2904285931102da05d47fe86030d0a1ae46f88fcb269a28b46f68c569be31c2c0404c57a7022b7c7248e3a98132fb4351887b1596103c0038a410c1a25cc285931102da41a47fe8c0918ae34cc9d58df1021e180c34286b9269a28a46d093631c9320ac3b7816a9be34eaca0a882b0f5653248598483184e33a451d4d3387de50244214c578fa22cec2da8b15021e4e02604c6a30c1a4c440ba80070e161c2469943bf90660efa5f6cacb0d46001c5a28bed0c1a25cc988816d20d23ff45da8c09148a2cb2604c10f080631fc2614bed800e1a8c2f686390c9e19546258b1303d62fb45de870b1be12fb60038acb0d46476c87e87a90f56279c42b8bb51bda4a1422c86fb0a4a1ae4ac24a4190362084520800726ce4ed409b875717da21ec7ba8f610c72193c32a8e4920de21149a786b90d0a302462b8276a0df2f0c5cc8bb728b21b143b48f89a3fa434a7b0ca41000e4d9c9da8bed10f63dd409b8f610eae18344b9850b262202ec0b690691ffa3e24087840318fe130c4228baf17324026b588bb69f133d84411881520122ebc593821f0ee21c8c1e88f88a0133d844118815108a2cb45da83d10f56087c3b88f890e393ff62928c8f250d3dd65bd884517013d8659f8845168939265208007276a1d5c9b38bed026e57ec5208007276a1d5c9b3870b17da193c6f8c0811a0b001c0ba8c0921be3284375922d1b0929065208875127d2ff637d8d3d1b0529163ba83450f563414442493f927e2f02520cdf11786212c5d549c1908e3d0a1d8ce49005a27045ba8b770d221afc1d849c19c92326c0168a450d1e1a444e08b3916422d3c75b86470a36485c1ac821f068a4a6c21a8a4110ae280c7ba4a45993629145a7811907622d42522cbfd17422914478855c97fb3d8473a8b390aba2ff47194f61a24a2c8273ac21f0c8e4eb2724cc9b168a14545968b9102ee2ed432390e89c5b20dc3eb93c09bff20dc39d8b33162a2d1480884830081353e1ac84832535341e2f5802d1a3e17ec1ab8b0899f720cc8e84cab967e2ccc59c898d16753186107929a97e72fcc580920d15f52fce5f983d507a62c6a5f9cb3307ae2c525f5c02d17222e24417943a94e341e47998af893af435c9a98b2e927f212c5d4493196e2347c58048d796fe266458847ef8fde1fc403a448b89162cea28ac51517211706586912716150e5e5818b0d160e2c4c348884b240d03d6381870101e906ce5bc8b0b17462e248e492230d2226ca07ac5c1036603d437f87052d42216443d89311d8a1df42d380490dfe06cc46b80f5021e02fc138821701120214194820f0a9e1ba49fc8433127e0e5a498c6ff0366235c07a810f017e21ec3be85a707861c1413896a101120214194854f0dd218dc9fc80ef086637fa2e0c6ff0366235c08780bf0efa169c43a802d27562d6c5c88bab1626151c5e18b450d2242b20d9c0f5021e1bfc05f887b0efa169c016861707da43e412d88750c7201fc545870108ea06cc40e85c1105e312c5d58b130d22410c4e4899f223e17fc5a280bb2c2917065bc8b0b17462e245db8bbd03d61afc34887d10dfa331c43341b38e0221d408786ff017e21ec3be85a703662de45858ba317122edc5de81eb0d7e1a4442587d1254d06ce07a870110ea43e411f810f0dfe02fc43d877d0b4e185c2e08df1036517066258bab16262f0c3488769208632ac5f941b387da03d412d807f151611d438086ff28b2218c5148a2d1b4237b407a8701047e043c37f80bf0b8206cc5d245c181ea1c0487c8639047e21ec3be85a70d7e3dac0d9c76917e503d643d877d01ea169c1f6804905564af4192906f246a01fa07ac10f0dfe02fc43d877d0b4e235c1cb870500fe03d45a48b4f15fa2cbc8408c6081eb)) (q (ReplayFast.packedGroup 6 0xe9443d80b7017e001c13283e329e21c2c7598a8b2dda006431f852a885f017c2e183a510f602dc05f800704ca290435c86d90daa01d421783e304d2492c3858eb2885f0cb47388a2d1bda17ac2178f6a874b21ec05b80630d1e017c1d284f3000e131c5c88b8116262d140bb8639221d13ce43d80b7000e017c13296c709e62da4a8b8b5e89e715f443d8063016e001c02f82652d8e1a3c27985a32a2e2c0c6f287b08b472c345c58285167d15f602f887b1f824902279d45f08fa1f4492043a590f602dc003805f04ca0e94b6340b790f6173c0318bf900be02fc05b84672d1637c2199c0071cae05c42ec842f09e505c65ca95171731045e4789336816f018c347805f017e001c1328a4102e215f437f94eb016e0ccc08b947923be2e62199d4eb16e22e0c5af8f0d0d8a317a08bd4eb016e045ca7587d12482545c5b2935b18bd045ea8b8f0a816f2e445e18f21022e2ed468b80b718d235fa0b8c5cf00be02fc003826514820ccc3a986ff02e2001c72b85a317162e642ec84f28b47395c7188f0322ae28a449a85a31b222d7a2d1cf031cae455c51489350c5617cc2d143339e06043472b8653190a175c419833316a9175e2178bc28b9f018c093800700be099401683c30802100c1f783fb1e0638c4086885510a220f42e78bc317022dbc5968b45085e0d1421b8c610bad173e4198b55168e2a0c58b8b490fa254044d58aaa821b00b405580db277902066f8874f1919018e040806300be02fc003826507de001c6f8810d07760ef4916832f10f612fa2bec3ef017e05463298bd30e9e0e82040c05f017e1bfc003805f04ca018c040887b017e1d4c0a8842f9936173c217895b0afa2d7a2e7cc9b1e06274c6578c55140222dc3d585b1066620cc8ab45b19702357c596442f89524ffcb228c9b06661f444198d170b610546031805f017e02043a98c9b0096001c132887b1e06194c0168a4117862dec5b48baf16aa2c9c5c5842f079620cc33986470a363fd4aab87dd0fbe32bc62e894907f60ad42e78601017643840a845cf96d229ac5748aad148217742ef871d0e461ea43db87b50426215c445843502ae3b62040c05f000e09945208e5710f63c0c2e181710b9e4dc40408a29126a18ac2ec85f3173118ae4ad8b870ede15f22f9c5d92025173e02f85c31482001c132817110f610bc2d1cf031cae00b4780808089e700b45b48b5517321b140ac442f89e60ccc1b08b5f2a2e2d92199cb512a2e2d2a0b8ce5717862dbc7908b5b06c202de01694e7016d036e5b48b5d16321f448ab8dd7155502de5da8177264102068ab947880c7017c05f80db085e463c1fc877b016e21ec00382650102170c0b8836b0092196490183330d0a1a1c31b856702a602d4298875b144a0aac21a83371e06018c5c885898a7a02ba031c58912b64f1c03145898b1222dc70985a312c207ac26d45a392fe420a2c4ca29144e24d44a484a91cba26ba217c0b700be02fc040887b0b86036c003801902e2005c1328a410b9e20fc53e947d2dda1a1c35c85c70b12168c42b8435065a10bc32c8e71240628bc54f889d1f7a52b41088e128b9f001c02f82650aa710bc1968f030b9e23542f585528b9f395c419863316a22d2458b8afd0d7238722a9cc9b0aa62ddc9e485b18ce62c8a2a9ce130aa6545c59345538a36154c8988b7a8aa71f446028e22816f017c05f808110f6170c06d8007003205c400b8265148203bc05b80b30d161a1c35c8ed10b8e18ac2c4806914aa10d48c7842f028a0f0c1968e71145228bc49a8939113a3ca44d794ac865b2e442d88bc282e3005c003826507c605c471f80b70ef622a462c4171800e325461e922d19cd036e2e1887b0102017c05f800704ca5b1c06d868b11761a1405b8171065a3f9c39283a5aaae207440f83a5220217ac709851b1a6a44c486d432d8cb2154c172c3ed18fd05c635c805f000e0994781817124262e420b8d6c7148239c45158a2d1c0a37b42f58f6b0ede35aa06dc87b000e017c13285c30102006405f856702e2598c2c485c70b8a1a1c05b86370aa61dec3af82631e06395c19693af086a215c3d480db05ca2e0206dce0b29be036c5c54553aaae511440e88311d250cb602f80bf000e09945208f031cae35ec9d79557065a1dec3af823f0d8a275c2a941718b4605c22e1c05f26f516c65898bb519622cb22becb9116964f1c727442f96d22d7c57f8b6519622c6215ac067194a56c2040c05f017e020402f94e481cf026c2e1868481b72e645868aeb16a9017e0038a410bda1a8c073887b00be365c8c291430c72195441d947d0ace0ad442b87a9085e323c3e180e501b6561435c8ca12a76281c2be8bc31896476c5de457da8b24d345138a2d13da37b43c78f6a885f1a8c073805f228651f415a88570b46365c32a857d20d210bc62b457d80be365c07386a3056a215c8a1947d0b461f24181883f23210ad602f8d970caa012435180e7228651f441f883b230a21ec0038853071a1ce42d8943d2b6215f403f820b0e160aa415a8cd926ae5054b5892208b631a8ca3e906918ae3904217d0df2c3d0e360d38301071a11aa02fc42f01ce21ec3518007245e4c444b98e2702a6195441d883f137a012402f85250dfe4d1c2e7908b033a4e04235830105fa1c1415691970b61173e35191a910ad16c666c914d28b2) (q (ReplayFast.packedGroup 6 0x31462858c0e89772dbc7158b6716ca1d8c3eb8b6d1a9e2d8c02f86a3097637c45b0810f0c9e46146b5950f0a162cc490c85852402520c4e98531186e31426f8cb672d622d9225dce2b10f62d745b38b47097637c40878df795fe2d846f4cdf71876190c3628e949a9f2db443d8b6f108e1afc5b3882f0fae21845148da116da38ac5b28b5d1a9e043c6f44e2b817e2d8c4d38b6f0d7e2d7c3488ee7240a2d9a0ffc6bf0d22176c3b18c4d1452267c0ff85fa9c1719544214d9196da21d45b78df116c62d9c6c88a291a1a382c07a911516c1382e5b38b6f1be22d8c6c88a291b421f5c5b28e0b021e3be45af4e0b9bd22d9a6f8c0bf16da379632a805f0d46365ca878dd58e02180a6e5cbcf017d369e2e48b6316ce2c643b587d7098a36445158e051b8d12861e8835909063004250893a9b233b9c35f882f159534ce10c8d2121452bce6998af2985f1dbc28d87b7068646e461744a996c62dac2f680bf0e0e12a2073d5b12d7615fc0734d7b8ede1edc10e8fcc9ad75a1c02f4d4f8fae20bc58c8771068a197c70482609a871f7c24288629a6b1ae43628f6916c134ce00393b49a4320844128f909a3320ac38f871d0432144a400c7b70f6a200469c818d17e934163b883451a72063445a8ae71abd33f6384870b2659339e2988e7299cb34642ff4cdfab4e3e525f2c64117c91f1e41b87c699b320ac78d4cd787323962668c76325f533064148cde81d705440754cb190b233f22e7c82b0b9d0a4e2628292936b13cc4da4c97905a3ed24c1c62d130527f630b89fc991b18ec7ad4bfd8c862ff2641c3c51a9d31ee41a90ca98ef1da46a141c7a716071a630c8331b4d170e41485c2931b1f444c649f9906627e244cc02d113125d61e2897498af0e64748415990660562626c82f192d300641b8c0094f320c453c44c7800e131a621c8291c65133641c84cc873f05bca7d41e78c92079a1bac76306e90b2e4188dca82f31d8c16540dd906e0e7a03fc0dd00fd05a60b4807e82df05bc03f411b823601fa069c0d300fd035e06b807e81ab035403f417582ea01fa05ac0b500fd027604e807e803300640bc417f803205fa00bc01702f12a2e00b817e823f005c08f4121802e04824c1cb251616260c5bc44b7896e1b8436f8cc1151512de62184b715170eec54595688e7f0f5c39f44b7896e3302621cc4302364122621c4070092022404391e319ae18cc7f2919704660e3c32e883b2089101e6e0811523aa12dc25a92ad25fe3f94382826d080e01fa611cb0115f23ccc57f4c098d22310a4b8d3a11fde25c25fcc5e10d7627f468689c917db1aec13786fa95df2f245dd8ba916222e74575c64500392b2e43094e127e12a7e35f8dda950753dc5e44a55885e2cba512cb750bb62dc2507cb970ed62c7a503cedd0c6109be1378b7e92a7190c4a949fd9a165b324ebca9f16022c6c1e78b48935f2e7435d8ba88d9b1b345a6848316e524265b38ba3164a2c2c5bc83451899235635f8b06916f2a2c8db807e91532f243eb8b9d234a567a19cc8570e7210d419c48958352391c35180dd05ea283a3e4c3bd0416465a3afc7c10a4a1aac2d740eb822a0fbc02594a51f9203aa0e4c0e10d4a183a092c0e307f6012c2c08125209e348429290cf2dde0e4a092c9fd07f619546e981c915de4c04092472381c650aa375c115192504b60968a28802b0d641e38767002919ce51388648c57211c8b945f38776053c0a6964301c207ca2ebc65500be1a8c4b980e105dd173e1ac821f1fd51726380805e82a30fbc0a845c38d22146c3b98ce489f7194c12c80bf08bb1c1c19940b3821e1672005c05f000e2f2405f88430e66184402f800710fa3b1422e87610b8602cc005953f0d724f8460784a325de08fc7ef40b38936334405984fa8b87001c9d594590ec2017c52085c313ca28ac82088630d7211d4611800a8b87017c9fe445d817e210c399860d24ea017c003887d08ba591a2d1cdd91d8d02de02f80b68afb038c87a43338666018c02f93970afa2eca2cec64f10860ffc43e457d80be001c5e493a1148216742be935c8b3b2eec3b193d31bb241022bec05f17761d8c0038bc927a61ae494c85311baa286a199c06300be001c3bd826b00920ccc1fc939710fa139c295844b17922f045d98b5916da1f443b78e4e8a5738ac6f844e7997a139c964433380c609ac024877b0a560ffc2a982630ef6018c199826b009214ac1ff805f000e15f4156820f1792193c0038e5700be4f9c9cb8bc117664d743b78e608afb018c199864f000e395c02f9397066e2f245e08bb326ba1dbc74545538e162132295c06304d60ccc024864f00be001c385889503831dec1f681c089e7167457e8b2f07a62d22217cb3309062d121d2d0bb16990cce63f83ff00be3b6a135c655080631fa132c77b07da1c2c02481c1a11e32f417d823c816f001c5e4406380be001ca9b405f80c62fe42e183a508ce4e7c02f85c3074a21ec05b80bf000e09940e0833304d610bc41d86330c62426c282433387c61c2c75987512495070605b805f0b860e940e093790b86017c003826510f6070405b826b800e395c46a833306590706279842f00be02fc38581c10112152c1358c830b921d7a0e0c05f017e37c438484f3085e170c1d2800710f602dc13281c10a56154c05a883f028913ce217805f0b86) (ReplayFast.packedGroup 6 0x1144f18b370c9e303c64980ef068a3624483890d17ce49744b183ad0756078423f836506c607b2357ccd51482300c66a8b3f10b229545998b15165e20cc60286ae99ab1c1c5978b3328ea216452a8b1510662cf4601876b104653f462dcc151801300e59e8b1510b21dac60141bf888a5a0c0df4c3b979233ec5ac4c03967a37fc5974b698fb6316a5b2cb9d0bc22ea25b1c8391bbd2d7e9f388592a792d7642c8b3323e2015a5a3cdd70595248e334841c9227244c4914b318a16370a58cc4871d492bfe3a3831b0e81293e1f090ce9433193c1f783e3181d269e327884319de0fbc607489790623a823f3c399292647e2367c6d90daa01d227dcda50991129625184a500e9073e27d81cf002d13eea6881cf003113a63ec8cd51ec5053e06c8b6a827b1f9c48140db8d9e121c43240d9827a036c5a3814f02a213a406c814da276099206cc14d16be13a45b2851b134e2dbc06d813d168e053c0a88aff0c96036450c44e98dfe04f20a7c9a716de05345af802d029e2d843628dab139227144cf8c551c7a476428d8b690e022d92086c0490381036e6c88f8516ba120c419813d021a1dec06d410d9f0a2db40868aff16ba0e640a7813d10ea2dbc78188331332271462a915709f504361cc814d16be053c0868b311a2a0fec5b08e55108618e47c28b5d16da21d45b786c5011645f44e489c50e02267c62a8b65180630ea086cb6d10f613a45b6813d10ea2dbc41983991e061d4c1b5814d0e0e0432274c14d16be00b40a78b6119c2225c5b28a7f0a362d8c6be800718ba13a45b74897829a2d7c5b08b5d16da053c380805f10ea2d8c770914916dd13a64e3808a829b04f437f8b6d09d20124527810f16c204f47c28b5d029a21d46b58b6f112e271441886c5168e315444f81c10e1e2da2527c14d24322c6452789d11ad73e145ae84e915fe053c4cc4a4f922213a457f8f85157e2d72274c14d027a09ac32a84e907de05446428f8516622d944158b61027a2db443a8b6f10621c1ca5844e99f0a2db46b58b5d168e04f413588330906036e38380da829b04f40a684e912a709ac09241e18902078426e44e9827a2bfc0a68b4709d22c648c7864f16c2254c44b8a1892a7053c003887916c62d7427ac5e112a513a68f48aff134e05347c28b6f168e0f3c3ba813d0e76293c5488b5d1e0637a494884e909ea25820a6c13d1c7604f41f1811100922bfc720814f07220e4c180814d0c72193c6e38dd30ef64b2465e84e71ed9374e180850b1632405c11c8fa30a4a132c22f89cb13322d720a6c3e307260e44180918f190a08e400d8dc7230e14a2088c3e304d6195407190d1009605342c08dd3022213bc0f94e41827a39047248e599c76184a6e3c3e304ce371a724c3e30c0e0e441c983011c8e2db2720c13d0c2238ee3858df78e1201fa6e3c3b9187a34d60ea81208b771c3c03f451f8caa3df20a7c13d134e2dbc2dd814f0d26147a44bcb6f027a1dec13580b31bed16ee09e86950a3f2db45b184a98e0e017a0e4c7751abd053e50c84a916be04f40a781c904d6405c6e387d109f507260a784a916be13a442c813d15fe47a40f581c90ef602cc5b086c50df6271462a91d909f71c1c5b441c9949e2b345488b19202e371c6af80450fbe07244e889851c66158c64f85bb0a3d07261eb8045068a07ac46f8911113a04d455f8a331b720ddc223414f89522d7c274868f027a293c5668a91140627fc5048a0b126a242c4bf8d0d18aa37b444e84fb1c662b3c0a78aff03d61bec35c86bf0d8a2d8c5b0864f230a41fc94c850b231e14c480b855a829f12a45af813d04d6195458c804b202e07241f781511a6a32145b086fb16ca20c40ee8dd3029e2cc490c80ef07a20a3c90085570c49072609e84a916be09ac58c8655098a21643478b471e0620cc1e5855d01b6135c5b1843503920bbc5b644fb898a21642548b5f027a47a4379864104d62d8458c804b02a2413c1a28b471e0651d426e44e9827a1b243ee84e909f6405c6e38b6513fe282462a8ded233e2d1c44b863923d20fbc64248978fba1b2462a919f168e04f48ac8d6516c207ac0a88afe89f72c643ee86c9027a1dbc6e38e1d13fe2bfc62a919f168e05445b0864122b113a63648859027a1dec13580b315fe47a45b081eb22b2225a254ca4f159a2a442f686910d361a745b68b63000e017c43d8b6f16ba191c3808b650952274c4ed8caf126a37b4500876f09d22d847198c9f1aca1f740f58dc709f62bfa719c6cb2691327e3b78acf27aa20443ef8c9e89d31dbc68e86470d8a20c48ac84e921a61bec15087df03c6327e45a8ae68da31b4464f40eb8ca603aa6d3c63d003904f609e8d91934e2dba07dc69101f504f609e8b5f017e2d8c5b38691105e3b9c71b413d9f0a04f26b5c87516dd04f64d3813c9a9f303c2918bf8897707746e6413d96ba04f425d8b6f1b4e2db25fcc11b192528667c28b5c89431f5c3b584a0827b04f46a78b60827b12ec09e8b470c2e190450c800710f221d45b18e4517f128665b78f8516ba36446f48afe827b12ec87c83ed1c8a193c5b08d6b0c9e2d845b786c516ce14ec31c84bb027a1c045b4413d906a39f45148d0d1b42189409e8a189c5758546f8c7050e0601fa6b5c4bb21f218e45b3800710f221d45b18bed1a7b34f488a4d4f821e2db225dc9a70975))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6aacb59135e2c441378bfc97db19045f64b6583861bb443a800716c932a631c8b071a5e2dd246ecb9510562cda10ec6ed10ea00342ea81c3065a2374683821d1e421bb40038ca916fd341e17282630ff6196409f8724995329045e089b916562e745d489af2232271c4e5896d1c0a19c43c481c891bb0cb400686ed10ea343c65488dd162132a61968b7e91bb00342ea8d0f00921fec46e8875165523762ea86ff0fce28246c981c88fcf0f5c022877503d6193446e8c451bda04d47d1899901763552376c32d0386175410e800d173e1f9c6838ca91a1e2c4c43e805f17561bb47204d0f87de382a654c21d1a0e2cb402587e7065a2e045e185d516b632a4589857d1c92403a654c1c3043a07ac6548aac9a0f1f9c10e81c3065a2e042ea800d04d6012458981eb0ff62d6c556805f1ca92ab65cf91691dc22ff23fdd08f04c60fb465e83b905f63db23f3c21d03862e7c2ea8b911caa017c5d58a7f1c8116262008e0a87431c2c384807f0289070e0e1832d90f6087443c8bc88387175437f800d0386322c1d08843065a001c43a86390b0326e40168b8f1d2a3a8a196c1c3001a210c10e8bc900be194c10e800d17862e0458993c91a1e194c00685d50386322c10e8b911792162419641c38baa1bfc0e18e610b02001c3f389b91bfe2ab46f5848b1d2a2e3c3fd8d069d2b31744e388d69bd7276c6398ba916862c4488f8b8e838739842c08007155a1f542ea83f90dfe326c0e147e78b0239846ff85d50e121bfc3858e93017602d4996807f185a4f9c43887e71bd603645bf826f168625d45ac4e938c9e389c748d4210c2139cea0b86109cc3160472ac21d179116066ff8aad0baa087472a83e307f221d437f8c9b279216041964e5590ea003410e85d51bfe017c5568b4517022c4c37f93c91a1f1eaca73864d148a2cb40598b910a8e032c6874dff955a175410e840307f637fc43a8b4517022cb4724ca451c831bfc5da4dff96fe175420183fb155a2d0c5958a451bcf1bfc5d94aad9782087443a8bc28bab08746ff88750ba929ae4b5893c90bb03bc0a980b890833e7c4c945c380fe29f210ec7d117821f44a2c8859001a017c43d8fc1043a21046f3885d0b86290e1f682630dfe012438582a905560ee40e0822f1ed9170e02f887b10820ec435f87d11f825164a1985c290bb21645218b552a5a28bc6f4889d17324a440598b269083017c42c9459001a087443d8fc10fba1f7c3e88e0b04d60fbc1fd8b27201e29ac2e1421d80be0ec43e89459278e08745cc8a7f0b871bfc7e1421da78e017c1d89459043a1a4435f887b0fa205444788a42843b017c1d893c70bb621ec7e087d128b221645208de72c5e1afc34886490dee483c4e289d1201e315444e81371082517ca3c913b25222c9a006c21d0b8621742e187d10b861f743ef94590ef62c9c2628e49001a087402f83b110b21ddc9e4804b1c8215f432a900f1caa2e643208a6b07de1d442f983b901de11d46cc4a6b87a22ba45358aad098a290c5aa952d145628bc702889d1a09395632a80809c93087402f85c307622164a2c877727921dec0258761104a176c2f093c71c922c9c5cc864f10f63f04720857d02a2403c5219217043e541242ec87b1f810ec63e88ba4801b170c9e3800d0b862164a2c87772792087402f883310ba20c43e88b99174a2d540a889bf1bcd00362e193c710b200341d8900e9c931f442e14e41974a1afc9d243b1843a04dc06c85c300be1f445d283b11f821afc348864718bd0ec643d821c801b087443d85c328b21dec3bb93c70fa22c9c42c93c9001a2c341b5821d00be39040a883b09c83170c9e3885928b21ddc9e4821d00be1f445d28a7f1731170e10e8875178637fc3bb93c90f561dec596804b043a017c5d587610b862e447208b130c9a1bb45cf887b170216c41a28c1914061a3c83846ed8d761bb2720c87b170215f45228b448ddb2cb470e86ec8b031eac5968581168a2914376c87b170116063278b2d0096413c5898c21008a1934298856312fe280c43d85b0843b08740038580843b2f0410e88792a251606a898bc0843b2f042ea87770ef608745958b7f176629145a1421d8baa1ddc3bd87610faa070e5959397009629cc5788ba917662dfc2e181c9171e280c5048a0b0afa242c4bf8ded113a4e3c5888abf11ae4a44376821d0d2a1a4c0e192f88afb0fec32a85810af9386e326873e9bff45545de4ddf83163dba6e9c7290c2117562ea8bba9953017c5e44ca19c7653c216ac7070e1e001c301852928c62fe40348ca919420b524cac70d1329371eb2d8bba932b1c3c4ca817518161a2c86f8075245a386a6e1d1091391018e05f86ff0e0e018a6d1c43517dd053637f814c981b303476486870d16171c03a4c0d82e630326c8c8450fa2466a6bec1530cf135ae1c9823519320e42681c6bb0d8a340a67dcc4d1b46399a670c53b0c8a3b5266ac3610492318251cca3913c7391c23389e2947328e46478a5581ca11a43098737072928e66f886130a4a56c2357c6af13c7391c11a8df107291abe4aa8c8f0f82039487188f48a032c5c5558b4883c32d040f08a39168a14043574907906602aa1d6c1eb17f9078657d8b33162a2cf40f08b350c9602fc59c86910e7d0d964238c0283c32cbc58a8b3328ea2cf4124883715f62b145238a890eda) (ReplayFast.packedGroup 6 0x3b4c31c84c300c627244cf85bd0cb22f245c880cf01ea05dc05785150a7a02fa057cb91005a02bc2fd80bf0a8d16f603189c91a1a267c5c8802d0c72194c5cf8d1d0b7a145498786ff02ed130e4ba86531792033c4ea84c292eb033c32c8975139217c407a8bc880c7018c3298b9f1a3a2eac28a91189a3b275405f40639626018c68e49759626033c4ba8b5b029a02fc68e497596262e440658b8103d600b44ba8b6f0eae347628a904280274eac5de8b1316b618e453b8af50bda193c6258d1d138a25747698b8103d634b45e48b6f01ee1bec35c80131dc1347629d80f907922f9c68e91b31c9a42546708db52c55185628586149af714ec8634d13a9a218da5ebcab114de2f5a676d00d0c25339641a8b7899ab0ffc7624ccb8792383c7124c6f9086183c1e18e9698af47548728f54981349d4aa590b9213630b2506c70d00fd195e5068007019e0ccc32b80070d462f22596c1750861283600386ff17921a8c05f8bc6934f50147cd868a93171af437a493b887e529a464c8bb0dca1a1244cc9e301c6184a27bc6c1181106ae44888ad11ce222c27b914a82cf06ac0d381670b0a02e2400c0d70c211fa635188568f9305d434595ed181916c643085b110c51b3691b87e9090a46ba314d23f0eae511a2d8c6cd1d6d158658d8b4916f23f1c66a43199c8e1164166870d08621c3c05a8610836f56a4350899481cf02fc28a40cf9da62f245c08319168a033c58981b7165a03dc6378bb51c3a3b8407387070ac1039e5968b81176a387435c87750d4616c434287a90c06039a18ccb2d019e2c4c02281b7173e19041b583d5063200b45c88f21288a032c7698b8103d6339428a85c917910c6659680cf16260f5402281b7173e190418c8bc910f62e0431481eb130a237c488889d026a2afc1bb8f528c53033c58981b7173e2cb46768fa486332cb40678b13176a087c18c8bc88b632cb45c088f30b610c6643d8b81157e0bae3f3890e819f0bac5ad80cf024a2d14596865506310386307860d01c218765f19282819f2e4401681b705d6395c5ad8127173e19045968af514ee3b4c5c083cb01ee1dd45e48701176a05dc53f8bab0eae036478193bd06d61874347869b0d3a18a46578c5d1af6226445688c9019e027c6b3893b127238144b08ef70b6118a6596877517020f2c57a8a77157224dc4af897d1402315c84185b11556091429b88008c3b38f44cd89a118ba2f9c26589c71ace420c30e8daa8ac315845c845bd977a02fc50642eb85d62e440db89d50ac3262c5de42eb9a1e03dc4ea82ea8427038c6b541b7836e084c0a883ef022a1f22109cb5b009606dc1098b91209e2d143298b2d06332f2443d80f717021dd41a289d5177a575c12483c7043e00547f942138bda03dc10986570a29084e07b870101ee17b4016864702ee084c2fd86570a8d084e0db8bb50ca6268462e84cb138e420c6738daa836f3b4c0db41e59a263fea0dbc561165a2c4c5c083d703d62e4401680450c9a2bd453b8ab901ee1dd43808bb502ee38747d1897d130a25fc6578c5d11be244444e8a031af607940998135036e362455f92910c52027c18c82130b7a3fe22b0cb2d16260114326864f0ac218d494c80ef0d723b4c5c081eb199604ca2b0cb2d162601143268531134e142c4ea8bbd19261db40778561130a237c6f3813383d60f5c09949a7934e275638380f6934f193c4ea89a7181e1e043278df10c2127564ea8c6f8e0203da4eac64f13aa31bc94c863503ae11148c64c6f93aa2cb46378b1316b60f3c0228deb1b2646143558bc89b2714c43278b130c9a142c2d485611c4e261426580bb11be272c6c94deb8a622c4c326868f230a389c28580bb0ac2261446f813503d6379e7698b8093ab06fc4ea868f20c646120dfc64f253218d40eb81be93ab2cb46378b1316b60f3c32780450c9a14c42b1897b130a132c61b88df139627542a485290c2202ec6c9c13101de18cc35c8f7a994700544f04bc381ae183a5b2c2f70f4d005e0e88016968f2d1c4074a0f885612ae25684ab00e91536507927a872f043c5e441c387f23b1207bc39717922e44006805f01ee2ef40e1854d165a043c5cf91691dc21da45b2454d977a017c006876b0a9a2e7c8b48ee116cb14ec375c64113b1153643d8b81177a1dac139865500961b745ad86eb1ed2373454790d8838703dc5de805f1722003458981c3165a21ec5b241c3821e2e7c8b48ee1235503de5c8887b038503ce07b80f317ad070e0e18777176a1dec0258b2d178600345c08a45168a15f465141c380be2f0c006887b038645a40598b2d0a9a345465141c39702070c059826b00922e7c7708b1303d62ff43fd8b5a83872cb40e18d0f19472c4c5b2cb810eea18a4479c7e71411070e5968b810386153409b8d151e062c4c376d2910bab1f9c4b2454d965a15345c041c3965a2e045cf8ee1038615365a290b11c81070e09b812503850e5e05b8bc90baa2ef42f6800d194615343b480f5165a21ec5c083970dba2d6a2eacbc3001a53d472043978a2a2cb45c080eb1c360e5a196c4351ea5087604480850dca37ca0e1cb130c8623ca006c1c30dda21d45ce8b65001a1754376821d10ea001c520832d17822ea46c986ff16b220e45d9949d14fe09ac5c74d9397520fec7058b8f14fe379a196cb65065a070c376821d10ea)) (q (ReplayFast.packedGroup 6 0x1bc0278071009a01440478f6f01262af43218d3d0985024e1448aed01ce2b0420186550a2a2bd413e80928a2b21d4576409381222b64036806f009e01c40268051011e3dbc049851485132bb40488ad900da01bc0278071009a01440478f6f15aa02fc07d8adc81232bb40738ac10122043c578409185122b440478aed01ce2b0456a80bf15ba024457080f515e1024628d806d00de013c038804d00a2023c7b7876501ce1a44323852f1885023e57885bd01ce2b04576809300e201bc03680510122013402785f110f631fc56886390c3a2b540478ac5026e2b3423e88490a8e2b6407a913b0ea648745648abd0a361dbc1e69077221613722a3c09105aa3ad4666408f95da17c40738ac110f6187456a8c7f0c722b442de8091011e0f4c55e865315b220c416a85d90df627244e58d0d039a187c3b7854715c1187656885bd10b2039c5608aed0ef609ac0598abd15b201246f487fb1591023e0738ac115da17c463f863910f62b442de8091011e2b6416a86fb13922744686889d1aa656cc0778483190e2b22047c0e715822bb463f8639011e01c4037806d00a20244026804f01ea1d4c90e8abd0a361dbc06590771f1604d22f8c5bd01ce2b045768093011e02441e183f908060ffc1f68ac5157a2b44564848306b213744b088d91272288c56c810f15aa17ac52545bd95da2bd443a8af08a8f14ec37f8ae48a7b278c309852521160e52263cdf10c25130e35d8f1688e3172c25242d58d761b1486a4255846603da0e6ce05206a1f443eb8ae90e0e2b92073c0e715d903de230937281cf2bc423880e701ee02fc56e806d00de013c038804d00a23dbc3b5882f0fae211c81a89ff02ef31546ae40f795e203dc56e90d500be05dc12a40f780da01bc0278071009a01440738f6f15e21dac1398093039a0f5455e906101ee2b6443d8ad11c361f9c3478a0912ca389c40782d501ca0bbc00643d5809621ec2be40f795e20f5c07b41cd958a073455e83d5098d0736139804b00da01bc0278071009a01440738f6f15e2130c3208ad910f62b4429e81a18caa3da46e681cd0341130e036806f009e01c4026805101ce3dbc3b584c315b2277cb1244c380da01bc0278071009a01440738f6f15e21dac047887b15a2130c2b185311b7e14f656484a108e1130e0488985099624444e584c30df62b2435c8f68898f01b4037804f00e2013402880e71ede1dac0478091157a19348308ad90c9e303c2638c93130a03bc77e417780da01bc0278071009a01440738f6f15e21f5c3b5903513fe31545018da1121620bc13987131cce36b411f8ac90a7a2b140bb90068a7b04dc8508acd08ea212443145158fae2d1a263d07718a25892261c06d00de013c038804d00a2039c7b78093011e0f1c39e439793561372144caed10f62bc2073caed0e0e013c028806d00de01c402686ff243a039c10782890ee2013c038805100de0134036928d01263f844858a03001a1eac4054289809e01c4028806f009a01b4383928d0dfe4874073820f01260a243b0800d0f56202c50189350e3e2bc4409805f15ba024c43a8af50d7e3a2a144c3c30e0e210c31c8289121e37b478b8af100be21d456e86bf15e90a26027805100da01bc038804d0dfe48743b883c30dfe039c10782730126023c144823f0e161c2411d8a7d2d26035461e8abd079e2b22073caed0e0e039c562804f00e20144037804d00da4a342618a03126a22141cb447190ea2bd2073caed08e20e4c1fd80e688e311c4073cabd15e22bb43838137098e2b3456884c307ae282c44e95b305aa039a263c4612a85130e027807100a201bc026806d251a0034049880d0f560e5a238c70715da013c038805100de0134036928d0126038c56a800d0eea203c50189351a2e0e5e37f8ae085ab10d42308e9915a109563808ae081cf11dc073417787a203de43d8ad081cf358c56440cf861e0d1a057c227297e3222009c0cf002603dc05780e704d61dec1728c7f231e575c58980b316b60ffc3898b8110fa07ac5568d970c0633aa073c0f72bae039c5de80af01ee004c06782730e261d8c5e4887b02ee195c6cb86030d16543c0b6870f0c3a05d20bbcb9f0a7619045c08ab915ea2eac8b48ee104aa44544ec81e303d626b43ed87d9252d039e0578397019d02be00980cf04e62e442638bab0a2a02bc2a380e7177a09645da8763179221ec0bb8b810c8e310c50e8c2f189d039e06780af0806004c63f40af9626033c16a877b01ce02ba16ac013019e11c442140af815e033c3be85f113923b4c82140af972219240168013019e2d148c781c3017e05dc2a38515179217ec43d8c5d138e410a031c40301c6433c8d08bcf0c222adc810401393aa3b4c5e480630caa2c4c0578b45002603dc31c864f0bda312c5de8b8103d6095432b899516de4d1c2e48bb505aa09de35c93cd04ed0b564158b81086e1da41e981eb0a7629dc57a86fb1392274449a892d12fe34346d091fd113a0dd469880bd243637d43ec8fb319bd02be031865516262e040f58bbd0bda312c3278639015e09565d58ee12a1a4452057c063179203dc41d8bbd0ed204dc32a80490bda312c31c86570e021c3c057870d00fe2fbc309885305a902be07b81370e022ed432b8b6f019e0fe45c08b1316b6095410b94f32752205c10780bb126e184c6578e7880c7) (ReplayFast.packedGroup 6 0x1d1c3348b6c968b57345a24a55991e295401645af8a4a1f042d74b9190b257bc7e1870717592e060f18a8a96db206440a874913aa108415d82bd115e03f445c4759877621cc1e083df0eb209b25b4c47d1f31269e01695b10a4a00b44f184c68b7321143eb882f0b7221845148a271b4227b43a085b31d8122ee0ba89a68d9f1c1c256c00d1e8d127e38181d98e0a03520b9c08907ca12946384167893e01d200dc4ad02ce006c0b981d90d464a7c34341d9800e076443e45058d9e141494c44ad8e1a059a24fc4ad1b0907660b3801b02e6021424f8d85093e059c0b985851176490c93a82cd2ab5059e0b981670d0e1a8cac780072172127c43e416796d207640eb954b02ce22ea5b4c087184a07640b98433041a0e7a0b3c173085a42e42bf8e8302ce01aa563c82f077a0eec11f8ac68d0704543419260840f10d422b928508a22db442a885316822df45b482068af305d43454207841e001c5e387010dfe1c0c1038bbf17724ecc0ba88450fc21a2c34385670af21ae44308a29144e24b44f68dc50f2e2d5c15795b708652db642a88530e021bfc38187050d8e05d44d3873896d3001c0168bc50d464cfa589cb9b268a1aec0038ba695eb19ec33b8a770d2a202a39acb290e6a2d5a578d60b0c652bb6116909e95d307a40f18e890e912b9e6f48b7695cb1f5c6648f7a95c313e42d98add80b201ba237c0131dc2564c5148d0d0d6e11bc5168ded29d64b348f28ad99a162e8a237cee117262e0c348846e95ab3aac5cb467d888619f2563c475158d0386139862d0fae0382568c8b90e9119163b6864485db2e3c09b8b348447146c61a871d05da088a567c8af0e910d961b28b38959b2eb45bb8b2309422cea322c53b049203e432290cc95932e5c5d18b0b01f219140184ac7a8e21d0a00ac01516850386124924510c100ce01980e0809b01345eb4ac5809a3bfa0d5c033009a06aa079c033009a03ca274c04d006613a2560c033009a2da255ec04d006647ea55cc033009a327a55bc04d0066346255ac04d00663412224c033009a112236bc04d0dad2ac60268ae68a270134019851283db00cc02681ec8fd7013401987ea955b0134019913488db00cc026846c844701341114aa9809a334236dc0330db52a96019804d1ff10a86026803305412a86019804d20e52a76019804d17c92a6602694728f8f01343e34225806601341124a95806601349ea4a9180663362444c04d11112a36026803326392a2e019804d159d2a26026944e892f01340198496891301342444a858066013478c4157809a00cc0ab402b809a00cc0154447809a111a540c033009a3c3a53bc0331ee5296602690c2949700cc7ff4a2380663e0a4efc033009a41424eac04d00663c724c2c03320f925d6019804d1e09223e019888e801300cc00448878066221a4acc04d00663d12488c033009a3d3a445c033111522e60198bf0916b00cc0268bd4916300cc02688b8915f013401988b4912700cc0268892915b00cc02688ae80ef00cc02680769123013444848ab809a22c202cc04d00b1202e02688ac8e9701344554749809a34aa3a3c033009a338a39ec04d1825195e5bf8b9d1bd22c4231ecde915f5189e6818b728c4b201c3b48bb68c3b36846868ce128f62c220ffc63b03fd17c629d863d1a4516f631c8bcb23422a1a2a3c1d1151514561de8d350771130ea9288f908e72b1c5b543b198aa2f9c7748f5e86a32dac5e68bb916522f1c5ab87d70492123492343219d8e1afc1d8409181222db216ad2a100d50a2eb05814a84fb09141288b24825b03541c8403986420d4201bc41b0842061c825403580c20e748524033956200cc54e864104fa2ae40198a9d0d8a00e40198a9d04fa2ae441880350c4a26b4265812d155241ac3b786ff154900ce0968aa9156a00cc2548aa080672ad443d8a9510ea2ae41458aa5025a2aa401b80330ede0b5454081510ea62a3454283cb0aba30746c442d5956a21d455c86bf10f62a541458aa51c3a26fc542810f15310a2e09686ff155104b6558812d153a00dc019803905aa2a9413e8ab908e61d8c7338ab513ce27a443d8c4512222a541458a85021e420c54c4473951209f455c882f05aa2a9401b87d71cce2ad44f2887b026e28ac54a8dfd15210d8e2e589590a9d0b5616a827d15710b5655a882f06c62a2416a8a85006e00cc01c887b152a1f5c3b583d10e92307c6c4436385aa2a1401b8039156a21d443d813715722a5454887d70ed620bc6f08dfc85ab04b454e80f515690a2625b93da84fb21d455a41cd8462391a096cab51562073455085e1106a185c01a803910ea2ae4770812d189907365588007157220d40e689ad13ca00dc01c87d70e9507360038ab90d8a1cec05f81cd106a00d401c86270c4a208441286431502343c546827d10f62ad213ecab9006e00d454a8d29090653fa0e6c761106a00dc01c81cd12f630dc3a341cd8c8241aa073c7050e062002070c36308e5024e3488b828123213c5d4408f896610b473d870d02dd01c60428087141e1302037c98f0ae901b62d8875714b101463218e9a80430134010803317e901365788aed0512024c56e805f0d46013455e86551bca25cc070804f8e1e035a026c09115b2024c16a90d500da01bc0278071009a01440478f6f0c863c5c4e587690399024e0488ad900da))) (q (q (ReplayFast.packedGroup 6 0x25b43ad80d9152621a433a81530c5e042c05c4869967220ac5d0475b902e205479480ef0172054c33a8869167106260a0802d03120fec705418983121bfc3ad814090bb0d1460c47c3a16a201a3adc02d0e161c241d0807f0eb61aac294883f0c211d6e016883f0c1d06260a086ff08ba0504016887b026e043443a8c59021e1bfc0c4463d8d4623220c4cf03002618e406c8817102620547708ee9031228a45138a2d1a1a25244b689ed1bda32a478383791b32187c00085b309f21c1c0068f6b16da30a21bccb051a5e2dca086c6ff028200b4687887b021a290c650410d82821c2c43d802d1a1e1bfc2b3810d06f2193c43a8ceb002616f44158b7716122c8c3f38a0917222aaa2decb3b16662bec58a8b390d7e38721bcc02d02821bfc687870b021a21ec1bc8b3b16663b9457d8e1d16290de6016882b10f62ddc6878b0916461f9c4878965157e0de47de433990f64e8c0168d0f11ba07342b3887519d6004c5d08b91168d0bd65a8882b165d0b165a88b4915fa2c5c1d28e1c84032e848058b5083a718f4599414180f6048e37f948a80f700b45e2870b0e121c1c03f87c300f61c2c016870900fe2f141938b7d0246050410081d304832c3c5cd802d00fe422c1ca823917fe0b143f4868f174e2c4c543833883a700b435581d2840300b45e28327028201ec385870900fe50bc1178e4703a7196c30741418e121c2c1f09503190e0e82091cb7d17361c1c5df870b005a1c2403f8327102e20545ab8123162605045b58457219e05249e783c3165208e48df8bff157610c4596885708ea054c1004141805a2c4c5ab8b9b0e0e2efc385870900fe0c9c40b881508ee05040a981d30a560e549e783c316522ffc42b87e904031a3c5d385710ade19d4535824083a72d5c23b802d16262e6c1938bb114de073440c88171026205421a908b083a1634355894b129a253c4a485bd1a1a38144b58ded144e187c82b8bc7000e2e9c78387ab0541050623b802d16262e6c3838bbf0e161c2403f8567064e29bc40c88171026205405c80ef028210d484586ab248616f45d38621135234344a4892312b105060778707177e1c2c016870900fe2ec45378817102620542958395279e0f0c0a08b290472359c307897304020b7449b868f174e25b42b8856b150a19d2091cb7d0e0e1c2c016870900fe0bd405c812303aa0e7c0e98b6a85eb2df4385802d0e1201fc0e98b6b08ae05a40a4852b081608bc723806b24be215a0e9cb0f16ae2e6c40b93a9127a247c5898a871b0501ee385802d0e1201fc3838bc5064e206440988150f862df417a86130c1e19445878529235207ac033885712aa10d45b5807b16ae11dc1e684d912c2257c49c894910ba359a03dc7090e16046c05c81d300f605ea17ac02d0e161c2403f86ab0d461ab4723908b0a560e5417a822f134e102c08d80b903a605ec855887e83a71c2c384811b03a2074c1e0875b0c6d269e01691ad220d1f0e5df8567064e2ec4537802d102e2054230912d205628c41f88239237e2ffc03482c50fd221dc34784e5174e2f1c8ce8321095a304c5b58a2712da27b43a38c288f0700b438187050e5a33b20e6c1cd08322ed219ccbf11b610c9e193802c839b2ed45ea802d039a0c9e4f18a55134d07360e680d9005a2f545da8bfd10f6312c0098c251c8a043c40988150b923b847958a29144e28b45178939129237b444e8327196219044da4327805a391487c86390ed21bfc56f41cd805a2f543b08bb517fa21ec6258013184a3914024810f102620542e48ee10e0200340e6886125ea0fb487c8a29145a350495e8639125a34346d08ded26fa096c56f8703064e30c442b92850a4a184c05d833907a640c488a8b06864f323c3e188530f0605a48af41cd97aa1d845da8c4b005a2ff42e4887b1c8a01244e1802d0e0a0734647885120390736382802d064e18340e68738864f1bfc2928731250a215c7238a9304e20c9c2604a93a8aa574a4e1cbd5176a2ff46258013005a21ec0878ee1152628bc44e8a2d1bda28a472284f313863092549c87b1026205437f959293872ed438089c28c7b2cbc31e8b36938700b45ea810f1dc2004c40a881317aa2ed443d93371456381401686391c8a3dac00688d927b2343440b8ca91a5e15bc2b5903115fa42444e684cd09062a2ca6249b59dc2004c40b881501b23c0c65889c3136a4f0c54986692231312e43a8bd49863391c302914e984b21ec3b48c30984721d40094c1f81b211f483d8c2297fb2ed437f862c976b2f545da948b193600b43b78817021e23743b48bad04d61c2c584804903822d4443d8b7715ce07ac0098bfd000e3c5242ec85d08392ed65da8bd4983b1b5c45a4c138d721afc6bb8ba6976b32ec0168bb5021e326a5dac76f0ec221ec5ca8c1310ea210c62c8cef176a0fec7468ae716a1304e43d8b77005a04dc06c88130c72195458481eb10ea2ed43628eb51e552fd64c488b497e3205c40988151392271c686896d0c42217433a4bef81c60fdc11983928483206440983a70752090412280ff020201325f2d4310d692f5e2ae8da522252f565ea876917752f5637f876f17652f2e30b8d549757038c1f086511ad5273e4e79374916712d44594b9f8a4a148c035809d03022b4252ac02d13c62952190c65f1026205435f832110c12db62b5881722ea) (ReplayFast.packedGroup 6 0x343454e8e051392158c90d881115321bea2a3c54716f9170e6d0875c8a8f2c3c3d48bc502162e9c03d8bb9039a00b45578d4d1396381440387cf177e0ece5f180e523522f42181c87f178e00bc0a08bb1178a01ec5dc802d06064c1c196d6b117350c0e5e2846100f62ee45e387d7102620540858ba70d7e21845158e05039a2c3c8448813102a1a3c572402f965205045e2802d005e1184181868f1c8e0b7479e8bc5005a2ec40858ba700f62ee453781cd0ace205c40988150fae304c4308a29144e28ac6d0896d1c0a36b450d892b0cea3e845ab84f902a62a1496b8b6a860705045e2802f08c22ca443b8857178e0ecc5ab8be901ed00be017887e84ff46a4309402f805a05041818b7d16522ec403d8bb9039a205413f8547177e1eac3e787fd14062804505893513da227461482af065a038c58783d71ea600bc21a90ab16d50cb60e6802d0c26142c390820f0e460e541968b0e8a8f2ca45e2802d0e1e1c3403f8a7d07c22c3c2a384350baa3d4a2a3c85717fe0e5213fc30316fa2ca40a0807b177200b45ab854704921f3c13f8bbf08161c3c38685c286072df45948141178a01ec5dc81cd0ace00b43558e4721160d1438b8b571b7a083c8df83030ab21f343e787a7177d1c5e0168bc50d56422c3478b2900f62ee45278e1b161d151e1a28b5702822ec403d8bb9039a36b42ac8da10e2e280c8f543b380f62ee4124814117621f5c73389e514562f142b3802d102620541c5cc1310c109fe0e6802d102e468431c865117362c4c63d419b80d240520a0c3271789042e0858bc4821b205c797410b800e2f1c016807b0ace204c40a86a30d0a1ae4085948b021a255485e8be3177e516413f9041144e27b4965849b10fd0436016810b2916159c35186850d721a2c0a98007178e2064409881516d6043442b843508c22df45b48f2a821b00b4351856728fa042ca458b6b000e2f1c03d8bb9039a1ea443f87d72056393c5ab410b8ace00b435186850d721a2c0038bc700f62ee40e68813102a0c9c08686130a4a042c5b581410f521eec82084ad1bb105060168b4102a61a8c0038bc710264ddc5be88fb02471c049af410b8d4642f4085410d8d461a2ca3e819b0217081c64787e880f701ec091810b107601ec08587770ef626d439d8141075a0d149f381cd0ace043443a801307660e2c0a888dd095221a42938b46871726d49f3802d19d616f4434882b0d7e2c2432681eb0df62e441c543b3a7ce21d400989b5068a012c01682f528ea0ecc0f08ceb105621a4584855d0fce28b21d9d3e710ea004c2418813102a0ecc43185278e0e00321d9c483145228bc49c889d24b6342426e43ad9efe0e864158b3283132cfc4158bae828301ec085877710f64f9a03dc10b028220ec03d417f845250ba074c46101d2215a0a0c10b005a05040c4832702fe038c8d086ab1c8e422c3c2833d87ee4c120bfc141021605fc5cd874f0c6a4b54085814102fe2e6c016874f03120c9c610417f8282185c54385470c2e06240a0810b102a05fc22b83a10ea21c9c19e8bc70d9e149a19ec4af067a333a1d0c18902fe115c30b8141161e00b440b881516ae0e8434786ab0d46391c5d38b1317be26a44b6867502a652846fb81f4874305045ab818902fe185c58783271032205c4aa83a110ee03a45e38b131652360c1e789b11a1a38a451490f723b211d45df919d17ba56443de91bf0fee4fba1d0cb57161e2df430b881716260eb20bfc61702822c3c2b38189102e2dac45d817f16ae0e845be8b131b290e8643b8e8482ff05042b3818911762e9c2a38617161e042c01688130ea20e8434786ab1c8e422c589902d1a1a2724b26817f07720f746d88b7c87430ecc96492c303aa0e821d9c10b0ea205fc1e0802d19fa183a1d0c02d024248cc120c07f0c1d05fe0a081890ace0c9c45d810b005a1d440bf824107660e820bfc9bd25860f041de817f07ba2df245dc02d0d46543a2a3c61702822c3c0c48327021600b407780f916ae1d4496183c1077a0f745be88bb048207440bf938312e50906016870b0e1201fc05c417f83a2151c0bd817f00ce090245dc47502822ca40c48327176212bc5e38727174e263482e4727805a1a8c6cb87070e161c2445d4189978a0506085877b005a04343bb83a0821b20f4085c1cd0282042c08686ff0312210c8c783f507f62c445958b7f176600b43f38a09121e357c38b8abe83130504085810d0312168e1f183f51db6270a0c4c02d02821954024810d021606242d1800710f2270c3938d40938700b43278b9d0caa205c5e545a3821a00b4085887d0b46269e225852a8b470504016864f021a1bfc0c486550092042c43e845d1dc2139c00981cd10261c1c00693970b45062637f810d074200b2086c10b0dfe4f9a085c141005a1bfc08681890216269a4dacb2310562c524d3c923129b237417a887510f6004c0e9882b15ce2c22491c10f191621ec202410b805a050437f8189021a162470588750786004c49181390d4621a435f810a827300b432a860f027218d42a4870b01ad248e01681410b1221d40098e0b07861bfc0c4810d11ba1b1408548c990a22a5c5f1475badaa202441593a28c5f215c1838e468217004c016826b0caa0bd440b8813102a1c2c384870701ae08ec02f93370c1e28a4513868f1c8e2154428892d1272)) (q (ReplayFast.packedGroup 6 0x73440a8ee11bb24d32085c02f00f6073440a85c90216004c17e8ee10e0200349a68a2b1c0a4214017810b064e0bf42e4870110f6215c3478815005e004c03d8ee1269a28b46f68a2b1c0a28a46d0800d039a4f444098815139a4a9c5cb8b9914b604f40d3438b94d22aac80f432785fa042c01785c9064e21ec380802d005e195431c8ee1002601ec40a934d145228b46868da11bda4f446548adf15ae0de2193c701005e0e2c17e810b0b923b84193807b039a4e04006877d086a004c409881510f620f49a68a29145628bc6d08e05113a4f445348743203e08fc12483d1068a140470884d6871700bc21a82fd021617240168ee100260c9c03d881510f62154380934d27020e2c5148a2f21f2343c6d0889d27a2307c95c9284871700bc43d88150216004c17e85c91dc201ec4099593145638145148da110860f0c0e6838b00f628a46d0802f102a00349e8846b15922d4a235c46b169a2d3c5758afc88d7204c0e68a291b421d042d98a2b1c0a24e440c848324b659244b38001034d0e2e43d82590e02003493d8ad314d10bf6017802d00f60c9c09182f30c9e0bf4073430d8e0a1c0c06b42fd805e00b403d832702460bcc2918c930e0a582a179c64f181e1ca44914123805a1c14327887b021e012c0d08d4e821721d401740b18162148c50c40b194321c145fc402f805e522c905807b177200bc5e2948b02460bf43e781cd01623684501887716fa12c40858ba70ade27a471489e71bda247c4f08949168229bc0168819102a201c0d382f30f521e2c334866110ae1bec21a8639083e18345b5852525090c0e0f481e315790bf60588da1140627a471489e71bda247c4f08123005e2d045e2810b174e01ec5dc802d0d1e391c16e88770aee2efc179d11505e62e6a17bc47915790bce016856f0ae22df453781cd10261f3c4cc8aa3161e0cfc32881a70df21ae433686c11ed218cc55e8b57277603bc22181972366030439e41a783d2078c55040b1834e2dac0858ba7016205840af86690cda048c42c802f168201ec5dc8a6f039a206440b8813102a15dc5df85710ade0e2c15b843d0eba1f3c3d791750e7a2a044fa89ff12a212c4404841b061a125a0d3c1a70ace00b4017948b00f62ee45e281cd102615dc5df8dc90a621c0c38282f310ae4a1429285af0c264cb487e8b9b1d9e18da179c783191d069e016802f291601ec5dc8123178a07344098577177e372429887030eba08fc3e7887702161ab472388550f321c140d3823121fa2e6c93086370e2e073c1798430834f2ca46d68b57095e4bf2058c123005e2d04a458bc502162e9c03d8bb916d621dc5be81a70d1e482c0e688130161069e091802f178a21dc5be8b6b1682042c5d3807b1772073440981a70aee2efc058cdc90a6229bc0e6802d102e20542b7856b01621f3c87e867517361ae436086310c6e18e432880ef161e26644e489cb11b238146a48a94834f00bc5a08b6b02462f1443b8b7d086e522c0858ba700f62ee453781cd1032205434a81a710ae414c3d48bbf0f9e0c0a0d3c10b174e048c0178bc510ee2dac5a0948b00f62ee42bb8bbf034e11ac18082f705fa00bca45807b1772048c5e281cd102615dc5df8dc90a621c0c3ae823f0f9e21dc87e8b9b09c21c5c438926110da0cd238bc02d0c6218dc32894b50c0f1c1408d4577805e1c04a4541a796fa073401688130ade1f3c6e481a700ca1a542c88a6f0a762e6c64c86390ca22c3c6a683d313962744702889d1f662a52181c8071402252418182bd083d02c64dd8951136e15bc2b88a6f039a206440b8813102a10dc9e1841f08ea11ec23b8479057a0adc3c68b57157a01343a180c1016208fc07783c0871715ac2b881cd1026057c542815b157a1f942bb43038f9e15ac2b88819102a25244f691750f222a1415d841d036311ec55e4123978e00bca458bc502162e9c03d8bb9039a159c0168813102a06c4091912117360c0c27089e514560e2a270c02d165200bca45807b177207344098dad0e821d0c5ab8531047e1c0c6df87050236465c1e084e1081906c6409807b177200bca458bc7024607340858ba70d7e20544308a291b421d0c5158e0504e629bc43f81b1154613142c88695295e0e1e18688888607042c5d3807b17720c0c34781b1839a2f1c40a86bf0bde205c409887f0fae2b942628861254e28a45138a2b1b4225b470287430cea2a8c0d88183061a2612181cbc7005e522c5e2810b174e01ec5dc81cd10ae414c3d48bbf28b205066ec8fd4805f00bc0a08bc502162e9c03d802d060621dc5be8717161e07ac1c3868f1c8e2154117964d16ae0f3427a8b9b155e26644e488d9005a0e5405d8607025e308407780990a8f1b7c31943878a8e05045e288570e2e2c3c181887716fa00bc0858ba700f62ee40e688130c9a1dfc0248d4d1392272c6d08e050e421d0c551823f066e0a9c1c382aa8e430c0c0858ba700f62ee45e2854710ee2df438b8b0f0c9a35344e3894912aa2dac42b8467086a00bc2b38819102a1f343e78bbf25461e9c91d92bb055e4a2c5ab4717805a2f14017810b174e01ec5dc81cd260e2e6c2ea9115135a132c6298e008bab038c72388550679151e1818bc510ee1ea4017814117622f140858ba700f62ee453781cd005a204c5be8547260e2e6c589937f0a7631dc88a87db135a) (q (ReplayFast.packedGroup 6 0x21cc54140b7805a00bc0d2839900f6055402c864f181e324c10984451c4e1a3c08f805327ce042c5958701178200340778cd516fe2d0c5dd8b1114e6073440a86b9077e235c05b864d0f8627245d4819b0b261ebc6d0857105eb39fc5cf42139866324a0d2c05300f62eec02c8b1102aa4f9c40b8b9d2b1639344d689e50e0250b20aac10b07320164029802f00f605540d2805316fe016458883cd00f600bc1cc802d102e09bc326887d000e2ea44e18bcb1a9a2e744e488d9038a084c30880bb025e03bc31a93171859084e2d481dfa0c606fa0e2ce27230a02ecad78c92834b0e6402c8053005e01ec0168813102a13140d28bbb1622071400988a90c9e077c14186d90d722b943478e27230a111464941df80f6014c6e3802f00262ecc02c8b1114e62eec08581cd102620545d48fef12e22b945148a2b0b221a546d08e0502f22a8ca578888838b21e401741a5805e042c1cc805900a601ec0aac04913f5042e085805904e6014c017807b102e05545888b7f17760f3c12481a50c8a2e720d2c3991032205443c80131b8e1c0463093e71b9e51a20aac1cd005e00340aa8dad13d238a4124810b00b2014c03d802d1032204c5888b7f079e0eac07780f9173a30b435c88791fbd0556029807b1775042e029807b1776073408581a5005d042e02c839915361314029802f00f607342b3802d1032205438093e7068a042c5dd82491c5a004c00389c302aa1c3c3d3870d00fe1f3430786110ab216a41078be482ab0e642628819102a2a6c1248e2d0026001c4e193e704e600b4386870f00fe2ffc1ca8fb10c1d042e0298701005e09cc8df82af068a4f9c01688150e1a1c3c03f839514fa10d451b80d90b4630e202cc02f005a19540e6807b00a6016412c810b07de10045958b7f17762d640aa81a5801a1b720aac02f00a61c0402c410b805e014c02c810b02aa00bc0298059005a1954085902303131c1406b4155805a1954307410b805a0c340168e0b0caa4c7c30881a50e66421a07ec65507f6084a02cd3e7005a038c32a8e910c1d014e0178875005e014c085818910f601ec1da83a108d626d41a28787039a004c19c82f500b22eb4af78e09096101660e6802d102620544158a47167a404436684b1145228ac5178da11c0a1d044958fa11b0214c42d984f90aea1edc6df898f11ba3b940048059112603f40ef815503890bd640a82f5180620ac566446b80f600bc0858053076a00b440b8815021e237443a8013067250dc693882b17590ed6016865507aa17548d04053805e0624085807b00a60ed46118339821600bc016818910f60e8423a878700f60734409881510b210e4243848509060bd43868ead1c8e265443486bf08d62eb4af78861145236843a18741047e14c41dc883d107e0fb4a41833888d70734409881510562cf48088861145228ac6d08e050e823e842d984f917ea15d21d0c3a116ed10e606c946508fa0e821dac475005a21ec4098815026e036443a801321f65334a32847d0fae428411f8e6713ca28ac4308627021e5a1a029c813005e06241da88750026159c03d887b08d61f5c0e6881510c628a46d087410a621d0c11f8a2f113a28b46f68d0d1272042c270843900a62dd45b98b010c862f7c0188f4b169110e609b802d102e1a8c45d863d0d0a18e431f86b906f242844fe405380f600bc0858189076a21d40098813102a159c43d846b0fae218c5148939145e22740e68da10e8214c427084f90b6628ac7028a2712da04dc06c8787102e3b842d78b07161228fc0298f071f4210e456e45af805e06241da887500f6042c0098813102a159c43d846b0fae218c5148939145e22740e68da10e8214c42708ee1145a37b440b8d270aef19341bc44e1805a21d4009813701b221ec40c8813102a043c32786352d0e03bc4eb856113f24e1cb75446b826e03640168813102a2de4235938d1326193c45d8ba288d72c2c5168a2f1bda22749488b25021e2e5c9ac864315bd0ed6085807b08d60ed2258c813102a218a029c1cd1032204c40a8a29144e36844a487430e82106c20e85b309f20c4c0fe816102be22d44c4888700a615d2235c10b005e00b440b881510ea004c235810f1a4e2372235c02f10ea004c3eb8813102a218c517889d1456381443d810b039a26d43ad84b1105611aa258d41b1665125e5b2923a88d7164c017818910f61e1c08581cd102620545318b3b16ee2c241e98875002657bc4318a29145e368444e87410cfa02545704413915627dc3dc4189805e21d40c4434198b648a2193ca05100d0bf654089fe831300bc01682fd021e06241ea802f021600b417e818910f604dc087805f00f60734009800d1026205419389e51456218443186bf205d0c9e009881312120364016864f001a1d043a18531047e18c431a86b903ae03bca7086e9145218fc49c90a12cc23c0c4eb93952bce3014b754189805e00b408582fd021e004c02f800d00f607344098815031221a42b7856b0d7e41045148a2b1b423814193887b06810ed65d6882b16790d060c489b5102620548208a2b1c0a0d04517889d0eb65b5c3d58bad16ee0ed45848fbd048e4a442218412864f0624016864f021e0034409887b0eb61eac5d6939518da1d0217ec02f00be3b84009800d021601ec0e68815269a28a46d0936d05fa0b6e3d582da85fb) (ReplayFast.packedGroup 6 0x1045a784dd03ca04dc59c821f0b220bae583834505d647722c8cb7502d62e140fc8b2109422e846878781148a198226ec1f916420f5c1e88b0707aa2ce20f2c01301b201045a781f916422dd41a284a11cd607945d1882f0fae38246fe41e5802640bc06c81f916422dd41a284a11742079426e85d3167113760b58b8503f22c8408886ed160d07960b58b8503f212846508868808307e4009839916422dd4020883309422e8424181e482d7004c0fc8b2109422e8452f882902d62d3c5d48e6b0b221a3c34e864909ba04dc06c848d0b5e21ec5ba85a3252243fc583843507f64a8417745a387960d142d1848d1066258c4ae8e0518aa350c66e8669915e2ac46af45a390662c6479a8d3889bb12845d088290d1e19240fc8e6b169e2c8459c821f078e21ec5ba8eb7068a320c21a88570b461ea48bc86ef2aca1372324c4a103f239ac5a7883316422e8452f88231dce04dc43d8b3916ea3adc10f83c7068a320c21a88570f521c7c4e989dd195e31545f3889d1402337488d8ab48b23004c5d484a103f239ac5d08b210b22208477381371cea2ce22d7c4a117422e9400694f48b472d3c0fc8b2116720f1c2508ba1043e0d6441985ed0d6e34847fa86531c2d16460b58b4f03f22c840098ba909422e84419887b00822dd475b81e5980a19820b5cba902d6004c0f2859110f6265a2c8c59110f62dd22c8cb0703f22c842508ba1072f192428d913083cb05ac59c85ed03f22c842508ba103ca2c1c43d80ea82d712845d08829002607e45908b931dc220c428d87732d6205ac33442239abe411c7ce41f9975221d40fc877b09421b342d38049044644ec38581c0844716445ba81f90ef61b342d38b0703d6004c2d18b850b5e1a6c34e84a11742297c5a78eb7079a088c36486cb15160e5c55c422380262d3c41981f90b462e142508ba10ede146c01682228d9b004c2d18b8509422e843b7851b03f200b45c98ee11062088e0b5866083f32ea42508ba117461d8c2c88b750b462e1401685af0d1e09cc52f851b0d3a1a6c3238875002620bc3eb91b10f521edc5588857151a202c21a8935125a25fc6d088a5186a420c2b28e6703f214d4023822324d222e22d1c5a3160e09ac36646e5a30a389c6498503293d191632088350a761bec54e856303c6011c45288b08b47049c3228b3907f201242d186cd0ef64b242738cbd064a3502366c6cd174502de8c280b71c4d1916250812706d61b345d182650b4719145c985a3169e37a48a846cd8c8a2e4c8a884a12d622e82344c4031c1516be2d78b8509422e845d4810f10ea21ec5c980131dc22dd43448b0704d65ac45d1468989422e8432181eb0dee271462a96b123b219a65d186618e0e2e92325c64f230a2a3c35a4645821e2ea22d7cba90b5e2c1c2508ba1105209cc323851b10ea21ec0098b750c8a2e8c3a98b93261e3b84876464589422e84617876f0a36191c4148a5f133a20bc3eb8b932362194c3da852f151a17ec4bf88212106339c7a145af8b5e2ce45d4813701b2192c2508ba114be21ec43a8b75002618f60f5851b0ede266468089c9138e2714064899f237231546bf87b5155916be06584a117423efc62e89c70b2226645ba44a18942168e5ba859190f62ea20e1c4932035050e3828233038615640248143238d128625091508aeb194c87c804b034203aa250c4a1175101065d187d716421dac4178b4f1d6e01022acc2330efa0fe415482ad06461bfc6358d63042d128626284a1026e3b9c8178559172633345148da10e022e945c990fd0ae9156626284a1026e40bc06c80f516421644555916b13fe282c417883318aa22745d18b4f130e4a440a888d489432ce42ac80f516421c1437f8ba309422d3c2c9c70302aa046c6b745918e0200322acc5590aeb1bfc5d1455997261f5c2ac8b21068a1daca6745598fae2e4c42c8ee1098a15645a790f90aea4a944e48ca88aeb15645a790f90c721f5c5c9883110b23b847228b850ed2424c68690d28ab31f5c39d88591dc22e4c6f4919f160e28a412c8e451a1a18e435b8ad889f31dd43d5913311091386a8692488963022404286e4894f1f5455e41a9835211a41c8448583722af2235cc7926850c3615d82b71579073635c86891dc106964098e0513ca255a05bce2f192501ee7128f791e5101663268fa312f631544b84053902626d48b583a0805f014c02c8b110c9a0c349f380b716b200bc1f1807b177607342358007175212145ce81a5222a08fc68684a713922fb2242c053039a01ec017830d27ce02dc5ac83e300b22c44235800717521934016864f10f23a4c5bf8d4d1392272c6d08e05090a0ce4006448590263514403853121924e5a235cbb314e62eec9f3802d102620540098dc71152193c645878110fa09cc26280830b1a11ac7f78ba912e22b945148a2b0d2a0e1e6d08e051cce52bc1c38aa288d700b4a0486a10c190ce63878a0c861b02dc0298b590e0a0164029802f00f6073401680b10e020c34003800d102e2c445dd8b9d135e4622186c81700262c445dd8b9d27a64d748c441a5902e2eec5ce89af18f502c632780b121f2469a0aac11b232d042e03f8f57246502de017805302aa4f9c0858b2b0732016403d81cd005a20645888bbb16860f240d2864f181e335464980ef0e022f0405b92990a6230ac92b85cd08ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fbc53e8e4319a62b1a040cbbb1a1e1d841f7826f176602445e4916f1d5208fc5ce935d19f63f7c0db8ba8802b2cac32a826f176602445e48b5901022eec1248e6713c227945158971179e0052040cb59024a2d0c1ac8b2b078e09bc5d9945d06061d8432a8dbb024a02445e48b5906120c0c2628b4306b22cac1e387610caa049c49b897d138e280478f8081179220cc5ce935d212219044e686fb0d1e0b1c30689850a1647ba184c26f01221c1c61d43038b12080a137ca7b04de0244454426f84de1bfc17ac0910c522e3c5e493a1177602fc39540598eea01645988ae484df0244327820319aa2cac3ba8bc904de322c1f484eb09ca1c0c38287010dfe4c6ca6e94d1085909be32787030e0a4c6c9968dd28407024443e41c5ac2a465a0cdc5870f4d050e101826c82670114099411f823e5a0cb49409190f20bd40a18b110c9a001c0b5826f01222e742f083028123001c0a183f9061209bc5bf809105ea1cec5d9876f162219340b581c50336201c5008a0913da37b44cc86fb1a9a1a3c35c874d016e461494c870f09fe2fe20cdc19b272d0c26588864d0b010716006819b8c9e1b940cd85a9181e0ce4308419b800e46b4325409182860fe45d982f50e762c44326800702d6206c4108823127e024443c8b7f04de0c0c0e287cd061226fc37d8b8f13921b9449c819b24a214bc632887105a23f743d385a10d6914be3e68e81255230b423a8b5901de0f341d44309838a1f3400381431622193417a882107f221e4137830316fe0244411881b102a05ac35c86631d024aa446b847516b227241e6899f12723a8c1d48f77171d071600381431622193417a882107f22ecc3b7887904de0c0c39d8b7f038a2cac40d881502d60c2435c866311ae14bc4e48b8f1b424a6429887408613001c048893f10361dbc326816b137e1bec5c789c90c9e36843a0853125321e4c31a86e118ca3abc84d9160860726bc2708b9c85eb001c17a8c47127d0bd60a183f917661dbc588864d000e05ac43c8b7f188e2f040069397100e280450489ed1bda35348cd414385ea001c0b58a730dda2eec181802d13722e3c32385db02860c245d98ea3143a13a66178c5d0f6a271c27443098e020c220a1c6ed1776001c0b58303171e03ec5ce85db137200b40a1852f8c8e1da45d98ea31d86287461789a10f6a3814555852e82871da4262814286131bb45dd800702d60c0c5c780fb173a1da42628bc1001a56f40a18bb286071bb45dd8769000e05ac377800d060626bc5ce958b0bc21baa181c6ed17761bbc0068769098a0c0c0a1c1430aea2cac36e8b5886072f040068a41000e05ac5398bb3272e201c5018a01141224d46d089ed1bda1d34614802f27321c7c28582e1230a1a3c38b86b918ca1be418483028e2f195494c8f670a622d6441b8dc88ddf1bbc3808e93009f1c3402746ef8caa1bb45dd8769000e05ac5ce9115135a343426589c91c024464285868f0c191bb626286ed04d61bfc595804b176615f45a18a450d991bb65c78647000e26e401686ff17663a8c4d08c071a2e1b363838bc087f3050c5958b1110f22dfc13786ff038b0f5c3268775000e05ac5dd873f20c21a3c4dc8b9d038a461446d850b29950bd643c8b7e828721e417a814316850bd63be83f90b4e2c4443c800702d60bd45c789b91d2a447a1fcc00702d60bd45c785db0c8e26e44d78b9d0dfe3cfc90f42f5800e05ac17a8b9d0bc226bc3be86891622193443c86ff0dd90bd63be868910f2322c1f682f511ae1a3c37f80b685eb1df464583f907da2d6432788790d1209bc58889c9139623644bf8da11c0a1c045e086cd001a40eca5782f50dfe303a17ac70519160f0c326800714e6142c37f855b038a2eec29a819b05e91bb690f8d0d1392001c5f6816a8d9b1da453d46c79f5e1d220cec19d039d19861d98b968c930ecc58f4591805e43ba1d9c6c50d76004c003816a830306041d985908b5f039413f4591830221dc230885726ca1fa4196887b178e1a3c2c893b317722c3c5d386bf15c90cb6230887710f61924196933f1c8e0b34756872f09ca2254518432d8f762f8c3de8ed701ca020c2728149237e46720c0c87710f64ecc2d7832d0ba606042288649247a2ee45878ba70fae1afc4308ae514561a3c7029085267d192635182ef02da30320c0c5d3065a21dc43d85af0f0e06047738049276629bc5a08bb9161e2e9c35f87d715ca218434786950d2628ac7028807295e203c3d488ab066e215c4fb846309d61ee4389882b0efe2f649c841818ba60cb4024887710f64ecc2d786a30c92414c1778857291606043d48a6f16822ee45d88b6b0fae21244038a0313fe24d46d08c5506ea309c09e88630a322752324c87710f64ecc36387010c2a522c9c8461588c613b42758bd88ba721dc43d8bc6865b21dc43d8bc709420cb443d94f8865b21ec5dc887b065916be43d87011975168e3eb8d9a8b233c247738b6e89431944380870d0e1e0bee06b8d8710010bae05d861485571ab4400817d8d56391c351928502fa5282154c70f100107e615482fb055505ae8b38041802607e459084a1174205ac5c28041247e3b9c43d813716ea39ac59c821f0b222e8ca848b4f05d61e0468745918e0e2902020c04117511376088812483cb1f7445a404190f612840fc8e6b02d62e145908ba116ea) (ReplayFast.packedGroup 6 0x21d45ad87d70a0227fc62a906702d656646cb42eb85d6013e0eb8655009e210a175cb1716a20bac383878085d72d5400690b083af2d6443a81c716962d6443a8b5b05d6191c1d38b4f0d86046437a8cff03ad0e9e2548b58870b10dc6cf42f79c662ae2175cb5910ea1bfc0e3cb5b16962d4c05f93ab169e1b0c08c89c0809f2d6402781c705d5013e351804e85d70fec59784011692100c58b887516b62d441f482eb0fae1c1c5a942eb8caa0fec59784011692100c58b887516b62d441f483a7169e1dc410f83c3070a10d442a82f7142228a4496917f05d60dea17bc855086a100c58b877107f62cbc10f887516b60f0c4bc91850176142c1bd917f125e28a460382f6870b21d45ad811907f62cbc2008b4908062c5c5a883e910ae1a3c723870f04760fd4383838501b20b3454984c087eb2d3c2008b4908062c5c24c8b4c87d32d5425690b0874f195446441c7969e21d45ad8847023210042018701095a14044ff8c550dfe071a0c4d0230312183a027c6550c1e013c02f43859a2a21d45978b5b27563e3217bcb4f10b2419c442828f8e0e2d52143c7e71412357a13ec5251131095e5a0835b109e29bc5d8948b239e246c4b589591e0e0bdc3384223805a2e342ed87ec836b00545e24193987e29da0c7c25108fe0e9a0c5c4d7036a137a07ec4c501fa023405f8b891746191c34886bf177604dc62f8b66811b3f2c2ba938a80430d145d682731892087c1e8868f098a00840c5892f1c0a24344078d5f1fb61ea42cc87b717722eec42b808d10ea10d45de94a90fba121c0c78f6e831700841118345175a09cc624821f031620448578a028317087c1e8827310561a3c26287a90b321edc5dd81931406242c1438857086a319c0c54193868a087c1e882730d1e203c6af85990f6e064c5dc418b94ce52a41bd8d470316095c1c2880a83271ea42628857011a21d421a831d177a52a41bd87dd090e377a010c345175a09cc624821f07a220ac347896112c62574485892d1c0a3154143828f101e357c18d8bb90f5216643db8bbb10ae21d421a8bbd06fa29841bd87dd1046064c58c802084472eb41398c49043e20ac347822312c2258c4968e051b8a0fa46af422397722eb41398c49068a0f443478d39044624bc702880f1abe2eec046887509062ef2111cbb9175a09cc624835907320d1410f882b0d1e086c6e28435032a2eec42b87a910ea20441118bbd275627fc2ca848304fa315466e8f6e87d310d469b8bba84fb0f4410f827d08fe0a1c6569144875300bc3c7438786b2425a1a0c077124d0ce605f8b03169644ac8e543099882225a182ce271ed241b461641458e161c2406a8144813f027c1d4430396e6369c5bc42f5906247c459b8fcf163d005e00b8430858f25a483a42a984022e52141d49318c909be3f987f50227044c03a42459166152c96a8636842733945b9420382a205320f8c0a1030a058a0ebcc4316a105960b288e31169070662a8969228106fe702800d1555047e41b8eb081672bec59a8b3b01231a444d98c4281072cfc2458ce91c3d01662b8856b056e2b42028cb7b16922de458d8361068101063ef824518c10056137801501222f2417a870729650056048804100a200543bd859c802b080c0288041002a0fa46458059258e1d541dc40598082014400a864f25aa18d200ac26f00a2010400a864f00b20fd4645874f0c6218d40eb811e80b32cac00a8b1116b20f3c0488bc9106609bc0288def0c9e2ecc5a193e728ba4fcc1ac80590036020c0df86350d42111471340839622193429892f71b7625f202ccb4306b209bc9f38091179220cc9f98bb328ba2cac00a8b11079e0144326864f0082016407786350c6615242a586e9097a1c2c383839e80b309bc6f78b2b00a2193c00a8b11012201148148fef0176389c308868f0a16370c7bd405181222f245ce88310082005458885ed04de2ecc9ae864300b22cac3bd820307fe0124385876f01062d6407c80b3134e2d0c9f3855306b20f2411f80511566186c1d58537195e24f449c891f1bda28a45ef90911ef63a3c60895ab0d3e264445a40b384de02445e494691b3211745d4408387fe1dec27381c080b302445ce804117921b3c02c407d89f63ca202cc26f01222f24020805923b21b3202ccbb30ee228ac70288070e0e4e5a020c0411656024403e923f17764e8400a8b1117922bbc7f780588083080c139809100fa48fc020826f17662eec3b18dc7274200545888bc914e613147f7897115ca28a451586950d260e1a040cca31b5901f65dd801504de0244454864f010201f43c08dd080fb0ccc059887d0e1e020c5fc807d0426148483183050f9607c40b9944c8107193c8c28c0f0d42020a040c091177622a43278015162219341378bb3179202dc34786a1037e14c450d89e71bda1bd435c8282802b09bc0488655002a09cc344826b0ec202045ac887d098a018c5a193e7058e0ccc386940905510b1e1ac826f17662eec0488dc7274229cc020923f12e228a451589351b42246c702837502f239fc53b8aa3124a0d1a0dbcf6717a61ae429895f510c1020600a826b17761954048887d115238e47b38bd30b963f4a00ac203002a0fbc687826f01222f24040815109ba2d7c3a8916e81030054687876107de09bc0488bc927422eec6e38081288e4e145e780e3219e)) (q (ReplayFast.packedGroup 6 0x21ec167826310ea140429e883b027e03d42d3804905ca0bbc42b806505fe2f62172c45918d62f6209fc01504c621d43ab8ee10a0214f441d82e5002621ec09b92f507da196409f87010a6504fe09f92bd076e3ab41a98eef17b114f600a826310ea0b943ab850100260fb4762851f268e3b840b58691120a1a444e04533a9d605ac42383ed0e4a0eec11f8475271a28a468696190d223ae4482451f8e1e1c3408d94d529050b961318b89002a04dc59a887b16e20b3c1f6875702d6004c423912b105e1f5c4308a29145628bc6d08e05113a0b947628843170e1d8452e8ac7100e51ec11f87a917060ee442b811508ea10d44c042e5a2562e243eb816b108e20bc4308a2d1bda18e441d82e50b4e34bc58142e5a2562e243eb816b108e20bc4308a291a1a1adc966426387da1d5c0b5870704060b941319393190e18e48eb847501de004c6cc8509170514060b58013108e147c07a8ee10d6e4d345148d0d259a14040b5451f801a05ac009851f170e2e2c5c4895b0ec6050228fc01302d61afc006887b026e211c0468691105e3d02284c5ed002a1bfc006887b026e05ac711850902a202cc28f86bf02d6176c348913e8a3f384c5844509801a05ac77081710596140634888f0811b00342ed884716f22cf435f8691241e2c2c243808d1e81121e348890486f70d6c0af83059236599a17bca630ec633ca086c6410ed2043214cc1e3090e1362012c023004a0dea00bc00d1482017c42b87a9002e0abc3c88624802f005c21540db8a06183428f86128043017c43a8ee1268e29042739041144e27b44b6887b0dc61acc006868f10aa1ab4355817d0e22141c28480211d924fd40b3402182d6054c00c867500e217841578b9918522e52001c68f0a021ea442b84350b3221d4273884710f6197c09b8707060a3b849a380030fae1f743ef8fc720222eb45cb80210d2a1edc2f0864105ee2c947b7853301b60a6451440038b321a544238861145228ac7028d0d073217b44078003175a2de459e8b9714d20cfc2f086411bf237d414c400390c228ac702880f295e28bc44e8a291b4224b495288dd16e62cdc52d8b9515560cfc3a4889114ba17bc47f88af1196094c243800306ba086475f80d10705140643a84e7108e1a3c43d865f026e081c3838305268e3b842808ddd172d140642385e10a0214f43eb87dd0fbe3f1c8088a67175a008434a86930c8214cc59282991392152650182a085330fb45338d0d214e188407780f30e4a2c2c6878655053217ca29ec8471bb514064238ddb05ef1f5c3ee8fc714ce2eb434a86930c82225c4d68d0d1c0a272417b43058e1a46143878bf8840f21ec09b853d10ae116c10383050a0114f6006887b026e14f46ec85018cbe3b8400684e7108e0b2c9a696d904d6140229ed185235a148471a4501801a139c770934d04ca5b62103c00d1bb1057628084e70d7e05ac2e486b9040e215c0ae86868a0321dc43a8b7c88332a2c29789631c0a21d420c85008a5f2a2c1e284df19f21104567441990ea1062280c80f0dfe1c045dc87cf177d13ee23b8d2d20be4f0a273c013178d13762b8856b15a1131e7d08748898314e425ec1a70df912c61de91b5232d0e7e309853d0a4a1cdcad840a38e0e1c2c384839f02363f941e0409f8146027a06fc3e12116037c89b449f9be21cc4a8c449dac16186224cc9e30a4a131a245c7050dfe127ca8183e10389111638194d088030f8425780df199e073c1dd43ff8f6a1edc0f48ae9156210840fe88b887f312c4b2e43f590ae10ac1668e4687d30d7c4454039807213c211cc44b072a0e441f88238874f1c3c38687a50b8e17146898430874b0f746e08c7d09e204747a4431787ba0ee20bec6ad02f905ae0b58ba685e702ec55d42eb808e221c45142c587c23274b768148833b283c0ce8432851f27b43cb4287893a16aa140cc91048106f607f8a5882cb120445a40a1886e0d6c4b0895f125a25241bf841b27860c5c0de80a1030a05920ebcbbd000e2e8a0e3c6a30e1a1f22092cdf10a7901de03b930282332d5c027cb59038e0a1c42c81d7169e419c5168ded0232013c57e81250d1e0a047668b48824b2d6443d828716b221640eb8b4f20ce28bc44e8a2b1c0a2d4c3eb8125162e0b145a88767009e2bf45a48d81223a3d4a0ebcb5903ae1a8c5ac82c503ae0a1c02780b7051d0b165ac81d7050e2d4c0278125162e2bf41628007169e41845a680b713c60bca162c28716a62d6c3eb93ab024a2c5c3b581d7009e2bf4022864d05d60b1405b8d7b16990bae3808a40858b2d6c14393ab03ae2d4c0278afd0d1e1a8c08c8ae4851f0494027887b05890a1e140828f1696049458b86ff16a21dc45a4804f15fa0a1c3838e20851f1bfc5a88b591692049458b804f15fa0e5c0e3c87516b5049609281c7074a013c57e8b4d0c862d6443d8b4903d61bec4e28c5510ea2d6c8ec828e838f2d640928707001a2d5408780f5169653d45a841258502013c57e81c7169a190c99883a5169207ac5a984e1024a1bec4108007138a2d6c62a9592838f071c0878b58838f2d6443a81c6824b0e945a6918109c1013e0928b2f009e0a045a4412583ae04940eb8655234217545ac404f809e20f40eb865505d61df463f8b5116a62d6443a810f16b65ac45a642eb898a013c41e81d70caa0bac6428b5316b2) (ReplayFast.packedGroup 6 0x5ac168804f0c72193c9988049002a04dc43a887b129a31ac50a8013039a20fc42382a32b260d945148a2d06b2246c6f685e106f1081e0cd82cd040d068e0cd82cd0346081e72380148347066c213879d10ae005200dc2d1059a006cada927500ea171c3868578833700f4387819b0e1a02d4219419b8346066c2d685a10f4d066e01e81a31fba066a0d1c6130e0252f20cdc03d00d602367568014807b000c01e842903a21c343878175016a05a438081c7011a081c00a887517c61aac0d1819a840f52f4309403d8e1e00f20f9d15d166500f638681c7016200f423a81f30f4a10c41038015086a1c1c380816b0006013c43a928510aa004c2cf81cf108e4e3430984f3129a28a405d81d3125a2b8a103c1f30f4a10c400a928510aa167c8c241f3802e07cc0e38003034600544468e47040e01d40ea9423201a2f8c17784230f4d081e1958ec917ee1e9a0f9c707038e000c04684b30ffd071e43d801481b7193c8c640b1826e0052046c7ef22c500f638781c70029000e0468003007a26543518014807b000c010c05f0029000e001801790ea0052001c16b011a004c4238015026e21ec00b80b100061c1c384800d01b604fcb6c8021039e00f401880ef03e641a41038857086210b417c915e840f02c400a8137011a000c09f8021002e1c240b58707001a004c43d80db2db2073c5f982cb145e2274371843515ee3ef464d87ab040d07ce046860f0c2602e48d4883f10ae10941dd41cf8caa2f0a09fc26b04c9008600a808d0d5a1a3c06d8ee10162000c383800d002e1c2443d813702d6004c42396d90bc20b2c513896d0cea054c28481f300420fbca8180d70caa052a010c015026e21ec05880030e0e003406d96d90d1e004c0b5803d0041036e046801700061c24383864f01b500f62078013002a04dc43d80b1011a000c383800d04ca00f400b87090c72190cb6c80db823630b431a929f20a900f65808af9161a16d458440218d7e3c4c16540038162005c00a887b02d6004c423808d000618e432786551dc2008401e868f10aa391c1668ead086211d40a9938d144e28b44b68ded0cea1784753403d811a005400b80b10006193c010870d007a0bbc42b900d04fd00f604680030c9e005400b80b100421c342a8883b107e195402486e31dc218e443d8013250a036c8cb80ef137a00f4996813f181601d430987cd0af616942e840db90f604dc97a82e48043023409b87110042036c22d965e800702c400a808d002e073c08780030e2200849754003811a073c1f688430ec2005408793470dc6005c058816b0026211c38680030476183c06b820c84771aac8d68318841b023438683ed10861d8497a810f10f604dc307860d201a4cb41778e070e4a10d423a8423047e4e34a5e8a29145a1f346d08ded0e8641345bc8b971e6e2c2a0e7c015002e02c4046887b026e05ac0098847047618b43c08d0f17e6083438681cf0a3e391c371860f000602ec834900d265a302c1778e07086a11d49c68a29145a28bc4968ded113a41347de8d8d16362c7c79b8af8841b023409b87110a06303c010860c839f11643df82cd060e2a4c1aa40b1802a023400b87010dfe21ec0b58013108e02c477081cf269a0fb497a8e451d8a1df45148a2d009218e46d08ded257a3dac9e8823f15be1da46ad41cf802a1bfc380887b02d6004c4238ee1039d082e5558b1e802f1c1400b41cf801a004c9a68a291b424f445158e050c5a0e2a00bc70b0416023400a817d02d6004c4238017021e0fb49a38ee10dc614542808d0f14521d846d0870f002a004c046800d040e0b6c9b64017802a21ec09b801302d6103c38786bf002e2de45d68b25001a16d45db4017802a21ec09b816b0026211c4178501144e32bc387801716ee2c6c599888516f5005e1058015002605ac423882f0a02005c38781cf052a083459187d7164e1eac0a040179456381451389ed0e1e005a0e7c45b084a073c1e045018e1e4102106c70f002a21ec09b816b0026211c0069041144e28ac51789ed1c0a227400b8435041a10cc23a8f2d1955005e046817d10ae329400b44b98e1a520222ac817005e19c217fc6410c9a2c120cec455097104ce3268132827f05ac4238aa700622dcc5ca8e1d163d023600a82ff033a0034520887b026e04fc046955910ea2e0c3ab8ef500261bfc9a3886117124a94514408d85fe0674520887b026e1d5c0b586910a0221d40098ee1268e3d0c0464509810e02140b34501833a1d5c43a85090025067617f87010e0e1c3c43d8137027e1d5c0b594eb033a11d4257850100263b841db8d9901de14f48cb419d90f604dc3ab887500263b849a38533033a14f41dc419d827e1d5c136808905a206741dd853d87de1f5c0d9453382d60edc42394eb006221840778a2907760f0468683ef047e586467d81b28a0353ac09f8c9b0eae1adc43d816b005a11d425780131dc2219c1db8a29145634347029619259a07fc53443b7972a2e0c049862286130c2485242ff85fe04fc37f87050b250d4e386879d02d210c217fc2ff027e21ec07581370eae05ac520800d06a621d4009939b0d7e41045168ded076e1a44aac43b7802605ac35f944286a7003443d8137027e1d5c1a942ff827e1c1c28f883f05fd0d4e43a80130a12556217fc70f04c71c340aa413f8eae0fb497a8015026e))) (q (q (ReplayFast.packedGroup 6 0x53d45d64097802a002c041c8750006013c41b801510f6004400681370eae05ac2ed801b1482004c0168e230906020c8e68a3a8017071c06d809700161d5c0b5801b00222904001804f001a005409b81b3106e07841ac862d005a02c42ed85c102731a4464b40db81ea005205acaab0ed61352058cb89163a1b745b840978ca6362a005c7030e0a193c04b932d0c1e002c35680148017025c99680db00d655dc04b932d01b601ac005864f0c22582c00187290c9e248c846408d821e0052005c0972c164cb4024864f0c1e184406d808d0036004400195990016302428281f52d4213941928731054e101204bc64f00362f82046c64f00361c1405a94d12331006e37f808d02d21ea4058809700222904001804f002a017c43d8857001a5b5c0b5868f10ea004c35f883310c228a4513893512da006cb6c85e10326045a00dc01b002a3a4c00d870b0c9e02340b487a910ae02c4001860b0e120aac3bc8922811b006c00a92850d5604e441d808d230a036c38585210ef1023604b8139009600440b486ff002a20f441d87610006013c43a801310662904006805f02d602c443d86bf10c228ac7028a29125a24d4b6b835908b610d404690f5022e02ec40794751a4a4e8a09cc01102d21bfc00a801b250a1aac001804f10ea004c4198a41001a017c0b58097016221ec35f8861145e2274514892d126a5b5c21a8139011a382c08b83c30906135c9d1834503471eac5934139809e0d643278c8b124604e463741698dfe05a20cdc3591521064e338802f0c5505a60b4816b002200820b4c0170006013c00988330022003404b8a4119362a7a08bcb1b18362dea04bc0b1038e025a076c64f01b6077c3084097802a006c135810f0dfe0236001804f09e621d40098011001a017c72b8a410b6228a449c81d306b20234517889d144e27b4686892d02d62534154809701c3178448d409786b23d345cc8b73160a30a46c8848322e219f48a38313157901b65cc8b9506f21eac3b78326807b00345208b09161a1eac3b7903711ed006e00a8875002a21ec001804f002620cc00d875702d60044520803d02de1afc08b403d8036005401e8003009e004c4198011001a04dc3ab816b0bb600b4520848310c628ac70286bf0c5607ca01ec003009e004c41980110036005400681370eae05ac520887b007a03d40368ee10d22038201ec01b002a21ec008800d1c461dec00d801510f61d5c00a8137002229040068003009e20cc2418863145a37b40b585db005a1a4435f8db301c218ac2d38afa80371d5c0b5802d00222904001804f14ae2e2c7368b71002a04dc0068b3506b20f1400b80131066120c895855d17ae28a45138a2f125a27b444e91710cfa1bfc5c3895b29be30a4315856b03fa064c4054011802a00443ab816b10ea004c4238003009e20cc01e887b026e066c00d8857059e05a4514893902d6211c419802d0e0e300c1ac891b0bb628942cb91c88037066c008875702d6006c43a8013108e000c0278833012e1c3c43d8137086a116c0d1870d0e0e07340769592839b582c0e640ed944e25b4514875702d6211c001804f106600b4076815320ea2cd419c8b70839b194c98c40ed9272267c3ab80ed017203bc0e68a2512622cca0e6c75702d6211c001804f1066120c1df829b1345068e21a819b00221d5c0b588750026211c001804f106621ec09b81690e021d5c0168003009e28a4517892d113a068c5998b1b16ee0d641e38a3c834720cc0b5802d090651d426b8345162a4704315419b984600443ab86bf02d5025e00d8617007a21ec09b80110eae05ac001804f0d1e05bc42b8435250a21d42c680131066211c241809710ca218c38385a2812f05bc517889d145224e44968483106600b434a869114ae2cd44d18359078a45c4094837f05321d2c4678cf4803721ec09b80110eae000c04b801b10ea024e0b58093009e1adc41c801302de00b4348862b166905be3488b7082d31c1cac940e18eae1adc0b5802d0006013c5168ded01c218ac6d58b3481c336ac5b8401b90ea038404b80110eae1adc0b5802d0006013c0098e570c56006c43d900481c3025c008875710f604dc001804f166a2cdc31d8875002610bc7899024803700443ab887b000621d400d409780221d5c43a8ee080371cec00d403d8e1e2fdc1a98be2803705ac0098847009e20cc2374011802200f438780970e1a05a40ba87a30856006c07086ab0029038694286b48037004438780970e1a05bc3f78013016a1c0400d8003009e073c309852900d2038409b82390cad0386387870d039e025c05a860f0092006c0ba801102de1fbc77086130a1605ac0098847007a1e8c21580030e0e4cc438087cd009e49b400a887b107e20ec2d88ac9042e28a4070876912fe380458f4097802200f46db408da2260eac7f18b728037004401e870f00361c340b48db680371c3c008803d003601ac06d8db70e1a02d200dc03d0119004601e870f0336006c16880030e1a1c0438387a5034610b410381cf039a0904306860f235a169499680b70aa2025c75d887909de1b8c0084097807a1c3c3838003040e1c340e7819b039a02dc2a8860f265a4034380860d235a16940d187a500360b4443a887b0dc6025c008c5d103b600420e6c03d0e1e1c3410381cf034610b40cd80030e0e08243d287010036) (ReplayFast.packedGroup 6 0x2c720e5c05f12b605ac3489104829b038400a8707029a017c0b5800301b221d4920801308fa1afc4338dd70221053600a870700be05ac01880e10bd6000c06c814d10ea013c920801317b61afc5168ded0df61bd40f5869116050386383800301b2005443a8013109200c408780e100be05ac35f811113fe31546508e708223326c403880f27461eac9d24031802a00c4611403d8f220c343c74031806200f458f8b73002a000c06c885908fa044458284a925223b844ae8c550a4e261a088c859007a00c400a8b73000603640e589ff18aa0444380805f001a3b844c34111806203840888b828397149c1054195879a07ac67c8c1d042105c60f58eb51a5100f6018803d1706005443a80130dfe04463838170807b005443a8013231e18e401880e10dfe00f422e8ee2807b01243bd800301b20de44e28c551c4a1fec0274031802a185c01e803102221ddc32c884310ea0652088c617007a00c499a811102d600b41d98659231e4da434886f5139227444cf8d0d113a358498780bb0a3608046d18fbc806300f430b81110d6e00b41d9800301b221d4009803102b2013a018c8750e0e004c01e861729d60fec00180d9022205ac427800d006203bc61e8c952586099c13484bf0096072c0a3870901a90656009802d0766185c00180d907860fec1f1804f00fa39a42ec8158807b00f4088c707004100f638380e1007a20e402786ff01c2065465040e18222254a01ec64103b603bc01e92c303ad00f60ed816b0bc20ecc30b8003009e03e45808b0d0dfe443401e8af9000603641b0884f0f56003472f8a0314020734070403d961a000c06c804f06c205ac8c7800d0ede00f43d58dd913860c8461141db82d640b46868a29001a0b2c04b41d78dfe32820e7c28304de0914439410b94fa042c8cb41cd805e57aa0d1c10f10f906563bd8a428327241c00941698a62431a09bc82f000603646b68b71017e05ac35f8a6c81e320bc3eb916a8103012c00180d916f22c941a28081026e05a459e8fc901e22c2c4e48a0307ae4a440f5864d133228cc19d81c908f611f46dc8d7515be06540eb86bd1edd05a65928b790006036421b83d11ea652a425d8b0a826f18b4001896112c624b47028a69001a03c4380949481e3242c46c8081164a2de40258fc907c62c2c4c183d703d6193402288828103025c5928b79009e0f2c00180d929de0d140408fcf1e622cf458580fd01071e0468a408180060364424836112ba335c62a80bf0aba05aa00dc6c90bdd004600180d9009e0d8486e8f291f5633da005c837182d000e00a887b0106000c040800b003600445b98b7b16f20054af389e5145621d48ec80128107000c027808306b2020400d800b26620044078802d0eae1adc0b581c716f61fb44f093d081e3005407886550102002c00d801100be05ac43d8b730c4e2dec5bc8b010bc247fa078c0810036002c008801500be05ac43d8b730c4e2dec5bc85e101e2100c8ff8b0081e3004402f816b0102002c43d8b730bc2006c5bc8b7b0c4e000c027808306b20dac762887507423c9c00940838102398c008800b003621e400a81372701003e102800e8103020c0b480f10eae05ac04087130016006c3308486810705a400a80f101021c4c041416981e2002c5c180f10eae05ac040871314fe05a2078c1a30102004400680f10ec6201c4ff80030016005404087130022064c199800d003613149988a4118aa16c461141a381021c4c0089397026e5b5c4158003009e0d640c9833302d60034078800b14821eac3b1850f1731064e008800d01e2006c0408713098a000c00593311482013c6248193272e017c09b816b2db25b5c2f08359105632040d141938022003404080f10016000c027857318ee2c7a078c0970036002c330808100222edc3d5800d172e000c9988a41009e120c9a68de9180a28ac5858b251c0a1a243b088068103020404bc01709cd0206262801b0006002c99880111482013c42c801500be11bc005801b00222904001804f090600549c68a2f113a28a46d0893900be2164770816b001a4cc404b91451a7e00041e28081172e2e545cc854d049e19f47228b051d7e07ac078843508821374a6192bf254d0206001804f098a005404b83c50016006c0088a4109064e345158e05145224e46b980810022003400d8bad161639143168a688103000c02780111482005402f816b0036002c9988483271a289c2f0809706b228ac702800d010218942c887ec812f04dc00888590016006c9c04081826e004442c800b00364e043d4801100be05ac2f0800b00362904001804f09064e34517889d144e25b4514893910b23b849988359228a34fc0c9824f00021a3c3e38857086a1bcc26c400b812e193c0e38011001a0734005801b0006013c00a8295026e073c0ed8b791666020458d41db839e002c008800d039a005402f816b00360a54001804f002e004ca42825d0ab9073e0058011039a071c00a801b000621d4a0a41cd811a025e04b800b02d30bb4001804f06b22e1c00d8b890eca20dc0088b8b14ae1d5c0b5802d1482103c006895b100e280c50089351b42246c4f691f506ea297473f85e91b5e223c48c90b6812f1d5c0b5802d003600440058a410006013c2ed8015026e025c5db8baf167e20dc1ac8691123a31cc621409780220034005801b012e)) (q (ReplayFast.packedGroup 6 0x44450189ff126a31544c381168107002402f8ceb1baa365a018c0170061012e1f681150ca62f4c1b18f66806300c402980090e76000c06c8013034621244178b3516e202fc3eb816b10822c0c2ba8653036e2e1a018c05300121cec00180d90096005c009882f17d602ac0d087d700620e840918014806311f40188dfd1e6a29c2029c053010602fc35b813717063bd45c4800301b202fc0b5884f05be19044dc8dfb184504de0418015026e21d49a3413780a6020c05f816b0d22000c06c813716f219845cb8e870c76317c0094137802a014c04180bf02d61a4400180d9109e21d40098ee11e85020e029802d002e020c3bd8d068107004c004800301b202ac5ae883105ea2c7c04189630e0206fa078cb7117062c0c21b810a816324b437f829280a7002402980eb016203c459991e1166e3b943208769002e004c8088f88824314ec2f08e188217212423e8f3681e3000c06c80b100a603ac07886891c8a1d8400b8013268e21f46f2816b1dc653845148a2b126a34346d08e0505ee44543eb8b73172a23ec09e8fa102be056c55c40f1802e03c207ec23f0e8903c6058805301d6002400180d900264d1c00a884901e205ac02f86a30e0209dc0fa40f1800603640098849268e1afc0fa40b180a603ac0048b3d00a6018c07580b1012d03ae00486ff027d02c600180d910922de45cb8b0b299a542a031c00301b209ac7228b7914ce19845cb8bad0c82005c009934710fa11f4a708c5f1bca28ac516816b1c0a37b418486930d2a38cc29b8ab880a7005c02980b10012000c06c8013268e02ac424847d271a28bc44e94371e662c9458f864900c502de54280e08163002400180d916f22dcc1098627002a21d400980ab00c71f5c08640538dfe000c06c80170026212439d80091936018c6878083076620c405589b50872014c1d68f8d068a21943ee8641148e2cec5158a2d1c0a37b440890911c661ed455c4083966e2dcc58f8b952a9a3f3a031c0030012004c06c8063166e2c145b98b1f19722e52031c00301b2004c4248009076620c405589b508720e847c6886526aa2bea018cb1515f623cc0f940118d1e1afc33840098012003400880310006036403180bf02d6020c34889b917122e2c3b480b11a2a21d40098997271607340a0877d12b502c6a7586b717063bd479740838062018c05f816b0022000c06c80b11a2a020ca75801510ea004c770934718be0c0a058c015006202dc3c0876100c602fc0b58009001a0044520810b01fa03c40758875009e4eac0098e37016103f600880311d0e03f400940f180c600c405f8083021602dc0b5800301b203ec58f80f11845042e0188b79026e308a05bc7610efa00440048063006202fc0b58015001a000c06c924110ea004c0ed86bf130e013c5168e4f1bda072a031c0110afa195402581df00c50086b34803c8023004401880210242005c036c1a302b100860048031002e4d1c0018a410026004401094d7145a37b45148da11a1a02dc00693d1021605ac09082ff00da2b5c56f4121802201243828558821702fc71583328043008477140b78022005443a81d680a3001c0b54011802a21d400180d90216013c1b089d70012017c0b58031001a29040098f0327561afc6308051029a242400883b1049202dc4e28af90d1e2662085c00900be00c400188750026042c04093471211042e004805f02d621d409080310c5a28e408541218012003402f803110ea004c0a6882f01023f2a085c009001a0f8c32f80311482000c00986bf105e2b2c5148da10e861d0411f8531187a428431f81d50dd24a64090810a81db1afc0094009806203b40048701002e056605f816b0006036400981590d7e17ac427869102de2e24581847d105e07ac37d8cc710c9056605f816b00261afc2f5800301b2213c0ac8905105e3c4c565415997122dc44178c5e81db0024018801502b2043c380870f2d0e283407641598006036400a8875002621240048031268e05640eb8e2b0e1a07fc5658a2d1bda08045bc8b970c822b7a100c031002a0564004887503ae000c06c801310924d1c715870d03ea07fe35c8ee328c616ec8a141f58fae2b2c5148a2d254a37b40fa41d7800603640098849009200c40278c751e064e345148a2b145a28bc49c8e051bda227456a87d70ed2075c30e81f58aee2c120ebc00301b20ecc36486cb0c4e4d6c52d8b051f4206520acc00301b2005443a80131092002401895e113ae3c0c00885610c9203c433040118026000c78189d7002236947654009802e0022041cb891dea4312037c1e917010026380800301b2004c42487870062020c6e5816b0d7e076c0278ecb1452289c5158da112da381400a83b503be075c68a876102b2179c2f485db2386472452b87d702f239fc2f794af1f422444004806f01c1077e2ea954483af075c0b541db8062372c0b58997053a075e35b94eb005a4d1c00986bf000603644248acb076e28a468692cd2c321a440ff8904810700c4b43801500063c0c018808301b2004c42483d5271a02fc516816b1dc237b481f81d6810700c404141d78a5a2e22018c5270dfe00c20a6c16b0d7e17ac00180d904c228b46f68ef30399038657a86930ced00c6018801500060364070814d1a2a05443b08875009e004c5ed8a2b145a38146f688070e0e072a0e6cb7122d6) (q (ReplayFast.packedGroup 6 0x77419b88cf0296051c15285130c72010c659401f80820004018804f078a20ac00180d9086e24b46bc821908ee24e441980091c62349404f9113004a0084139800d0766042c2648a27145e227433e801f00be17b454885e31df5007e018804f00820f1400180d908ee10dc2648a2f113a135c19b8d2d03ba24b4000882b1af224e40048e3122260ecc11f8f2901de083c69280bb10662164010800d0806052c15286390caa1dec62f80bf012500060008031009e20cc02083c50006036421b8477004209cc00680091c62015c5ca935b14c6132403e8da91452289c517810101fe34344a4889d0836319c0fe864108da1f5c95240018062013c00180d9003e38940008a28803f003442c8ee10b920052000c031009e01041e28009000638c449c9113047e24b400080d9086e11dc010800d00ae38946588a2f00a6227437340018062013c4198041078a000c06c843708ee008413980091c62015c1d984c900fa28a45138a2f0002040407f8da912922274633841b002a07f42e4816b0bc21904686801e80bf1324517889d078a10dc6338a291a1a01f407f8101106611dc07893350bb2007a029c77d000603642018e45054a00b41078d78808300840068031009e002400180d9166e3b9441c804121ae014c59d8e450c822cd400a88750e02004c02f8c5f0d2205aa020c031009e00240068b3710723b94001802100ae010459d801700262d140e98a291c8a343459a90390255015e00180d9109e212405840538062013c004800d166e20e4772802104e6000c86b876f0c82005c0098b452d6228a45158a2d167a25fc7028ded04d61bec59a871b0a3647dc3db83488083025c018804f0012003459b88391dca291c00180d908ee008471881d32b9a36a403e8a29144e28ac51680ff1a1a25247028ded2d6227343b786411bea424437d8b3d04d62cd43488c8d23ee0ffc1504021801a002400180311c62013c06c801700263c0c72b80211092014c46e89b507420ecc26483cb068a01047c68a2b145e291c59d8e05113a1dc48608ab480a7000c06c8017002621240188f03009e00240298b3316360f1c37f856080a7000c06c801700262124004803100a61bfc6014053802a17240b5800301b210dc0048031009e51d400b8021005e205c0098849001a395c7818e310d7e264c5eb83bf1f1a43c45148a27145e00040538b1f02be34344a4896d113a106c3388d2d18ce07f4379801f8f8e11b2006c031009e002400180d9001a00b400f883700a6005c055405381b6005c00180d9001a007c39d80bf02d6213c018804f106e00b40048e310026056405586bf1d961f5c5148a270b4e24d449c8da112923d943b0874312361d048e18a2521e614e466d8a88803f0034004801f017e2e2404081b302d61a4432982591d0e03b4482401f801a00b400f8017004300c402780090006064c06c401f801a00b400480030062013c06c801700263c0c00a80f50ea617ac27996c70042014c5298b331602146c0658057133624a4b7286011d3e007c34d8a23087a1b1a02bc031009e004c419800301b231547e28e5a80a7000c06c80090062013c006801700263c0c00a875309e6008407a96c70bd621240298a4715f618f40b8869d0d361b243658ab913560652029c00301b20024018804f1c62003400b80131e0600543a984f3004203d4b6385eb106621240168437050a0d5c3b78d9d02d60ccc3c380531452289c517892d129234cc44e8d251f5a45c49e1841b018a245a029c031009e20cc00180d90097149c6fe40218bd620cc424802d166a2dc43d88b03086e25940f58171108204a46f68d65002302846fe400d811a005443a8031009e00240068b3316360f1c025800301b235b43278e3100263c0c41980571fea005440b802f07420eb44b6802112460624008816a809700340048031009e000c06c873b106e1da400b8013002a3f1c7c7810f145602ac58d82490349003600b81a300060364018804f001a1cec00b8013109220dc23b864f001238c4a3a80ab18063fd421b8cb7129200947c78e2d1452392c49c85390a6a2a22006c0eb0dfe0032010c0070b9221f2006c00900a62cf404680090062013c00180d908ee51d40f08b15068a005402590ff1a72063421a85d702d61c1c00180d9109e0024523800d167e5b5c0108aaa809700c4027800301b225844ae893918aa012a029c009000600c4718804f01b210dc1e2806d011a2c8c0298d2501763a4a029c031009e000c06c892918aa2f9c029406d8062013c1e2800301b211dc799896112ba24e462a8053802a012e03d8c22806300c42f68083017e05ac348800301b2213c029804b0102481c04b404b80a600c42f68083017e05ac348800301b2213c00a80f500da194c7b3804b0d72004c902890480db005402980f5010621d4036408380a600c42f6820302a2002437f808316662c5459d8afb01660e5c058c16b000e139a041c00301b20024018805302a2080c37f8bf306b6020c5808b09070a2be2041c015010612a40b54083806200542ed8691227e1afc611403180a6002400180d90062020c59a8b7117120d6c21b815104062fcca5680b112c1020e0298083039e020c0188e86810700c4029808301d70054087808081070054029815101d6004c3278009000603640418707001a1bfc0b586bf0b7a) (ReplayFast.packedGroup 6 0x4640d580392a36017c1ac81191d52064c03d868f104a208c04681530cea25b451381b510ee29e427340398506013c01c811906b2017c0d4826b058f278c0da426b8072054408c835900be1ea413541a9807204641ac805f02a21ea40d4826b92aa06d20d4c5eb00c600e408c8283009e05441ac805f196a029c0da887709ce1bfc347835900be207c41288191046023401482490ed648a40108e1513c228a435f8c5d1476099413485ff08ea0bcc0354039807206d20cfc6ff234d05de24d826f04d6113caca806b061a10aa01cc283009e1ea401c814f06b6017c43b84e707ba118440f882310ae12b434789e30352018c2f589cf277209940bb899a8073015c228849b142e215c2158153033e39bc347887709ce12b418482c704ca0d3401c42c788a221dc2738857142e067c0a9849b08560f7402f82c7061b0b241834309903e209441186bf23262182183c70302e90b1e34788251046391c035806304ca347c35f82c713350a0e389828286070994035408588623b240074071810a003c03840198032099217bc6bf0bb63c9a17ac4210f2e054c2b381cc85db0aec15e804c85cb098412c807485bf176c3488d711b650b6e23a847d2592370404b83dd18fa45b418b41e78142292c51189430e92079c1ed8fae829b1ae40c9870b0e12051408d814c82cf25b44f681670cde199c131416792da252420f878b057a0382051c0a30e164adc384825902ea059a168c457149d0b3e0f481e3159d0b2e22b91ba8563106c21086d703f90a16412866f0841098e3cb8671057a179c05b41fd82be22d208ec14f06ce005a040c2ab0f52017c08e80810506074625a92bb010a022402887f10e1e1c3408d815507820ca48ce87a7050a019c2d0817b10ae0e2405c4081896a4aec9cb870f01020f74131411d8556017c3d4828300cb3194028811d0e1a1c3c2dd811b01721d6431b81d1116612bc43785c502f601946f1411d83fa1fbc4378a51023a0eec1ef870f04d907f6632887311664aa4387870d023618dc31985c500da125c6f181fd01aa0cf2155c70705531bfc141c08d0f56013a0a2c70b0e120f84a818c870289044e141909d10e648c4089429d8d260a72152c7e312050a8637e8d75053b1a54545406f8df63d64037429b82320f2c053429981ea01ec08c814f0bc239da0a2c6ff02890a568ea832f1b810a4e381848a8033197c00c42858cbe161a13fc65f0b1505ee32f817a82d71a2c0b542778d0a05aa13ac68702d505d60ba816a84df1a840b5426b8d4a05aa134c6a902d505b60b6816a84cf1a8c0b542658d4e05aa130c6d902d509762c1816a84b31b540b542578b0a05aa122c57f02d506ae50b81b48047008c0d5403d909600f211dc837190105063e78140844719346a64213905a318a106c64109c1082e3b990ea840f45ec55b41bd820206f2102c8350be1080e4f1839e800f001c200418f906e063a100c8310da107fe034846a83fb0f8462b40718f3601c2079cbfb01e507d622b86ae83e700bc8784027804e144a0f0c84b21cd077e3488c4283b720ac1ba41d387d6074a0ebc81508a9074e08a8c86839b1a340b541cb954600a20e3c7030c0d052e01480a70ed6052a0dfc11525c106ce07292b28003000412b41a58002088a0d1c001291d06860008734832b0004a45419380022c4a0c6c001182505c600084c282df00041a8415980021a0a0a8c00108e50536000905a809b0004026405d800201720a5c0010eb904fe0008452827b000465d413780025992095c0012a4904a60009278824700049ce411780024fda088c0012765043e00093b0821700049f64107800252d207cc001272103d6000932a81e300049b740ed80024cfa075c00123d9036e0008f7081b3000481940bf80022aba059c001081502c6000840c814f000459440a1800229ba04bc00116f9024e000887e811b00045df408380021022040c001110101f6000865a80f700045cd406d80021972031c0011719017e0008b4080af0004587405380021dfa027c0011761012e0008bcc8087445c2518c7d01550106000937e806301fc7398240805300045dc402580022d5c0148b7c804300042e1401f999e5bb4561401d908e19ea00bc00114de2dac5df816102b6137200ac361217e359a009cdf1093e184a008c76518f5003613a810680135a444034003905e2b92000c1c7000200345b98011160200c402780f90012189c599800301b2332c04b4011801a00045b980210006005c00980150c8200445b88de500c600740b540118062013c006800116e6000c06c8017002613245168ded00122ccc51386270c821bec848894914523434781812714a638c402b85d9227a13346fc8ac5130a10f4158841a8003025c018804f0006036423b800d00ae20cc0008a2900964e32000c041000220ac018804f10660f1400180d9086e11dc0068057003e009435f86c900862c1475f81290021010e0068025002a216477086cb0d921afc00f8031009e000c06c8477127201041e28833001238c40008437125a349404f8f29024e37944ba8cf5170623ec4678fad2b350096006801f0062013c02083c50012000c7188939222608fc06c8f2901de00044158437125a35e410c8221041e11dc4198d25013e02ec012897f0042015c7128cb1145e04a4201889d1f6619f469684d719ea))))) (q (q (q (ReplayFast.packedGroup 6 0x44402780ab015a0f741f0809700ae5c3c6fe40ad8052211405b8a291cfa02b40c940b7826e02b6382819e8007000c0da401d855e44a2001c1770506013c046884510b2004c3d4801d08a2215c347826702fa12b435f86ff005204448208a29144e28b46d0896d1bda075c79385e100f602b43818003254e1bd402b81dd0c72035c1fe828a815b00a404680a7029648a411f8119093601e60e383c0803b0a0c027801d027501a637f804e803b01a40a781770506013c42c8013011a1ea439d882f003a02b442b86b308c2118c63c846509c613b405585250c2601e402b8f5d26a201ea03cc05f011a1f840a78845024e41a483691d304ea0b6435c8e7d00f228a408c8939016d02b635f801d011a1f84417873b00d2053c422801301421ea442b9041086a1ebc3d68f2702ce289a00ec08d00d205dc141804f0f52205c00e885718f214947ae807b032602b200ec08d0fc21cec034814f02ee0a0c027884510b2004c05087a900ae007442b86b308c2118c63c846509c613ac276805f0a4a184c834906d23a609d416c86b91cfa28a449c80b70776046205bc48d0792318487b823f00f60cd4172401d803a289c7ea401d8d7e00bc40b87e1105e21144b689ed03ae007478387970b32057c15d82e3057a105c3a580b710d622d4516853f0b7d01a60a78283009e0234009813b04ce1afc72382dd13c6017c3478845014220bc3f087ad113e289c4a4896d13da075c131896f0f1615bc0b38285087e275202ec267222a06a403d40398b1a00e47d34033886a06aa00cc2690605004e02e80330506013c3d48013023205441ac805f003208cc0da81f512aa115c0a494310d625bb47f480692ad50066141801302320d6402f8151003200cc02780b3036a02a60fa809588ae0e441c796ed0109004e06c803300320a0c027811d002606d404a81f50dfe02c48de4013823a014400986bd0d821ae406c803300ae006404b828300c617ac09a82ab0052014434880a707ae0e6430b81eb104a206404680a10f5e1eb40c28247115e22b409688d3019217fc4d288df025e02a408441858052029c3b5881f104a2064050814b004227844b08c5d25223d4c2ff84110322111a09ac04f06d60d6c058814f23ae4aa437f870522a5047600986b901b2014400c80970066015c0f58283009e047403185eb0d2232fc099c04f00be08cc1ef8288823b04cc089c6ff255255d42e680988027036401980190506013c3d481130026017c1ad814f036a12bc0e383bb078202c414882970e724c6c2928605250d004e08980330032025c141804f011a0aac0148e2b014e02fc0288057103e209441180a1023a1a3c0098133812a06d208ec76d008a0f5c0f586f71392271c4e888d91b4225b444e813502664c5433a86711b720614242411380a2006404b803300ae07ac412881910460a0c02780630bd60b7c3488db30176032c4e389d100be25b444e961520ea19c4053815307ae36e408e81b5095e327206cc0330506013c02b807b0326209404686ff23fe00a204ac14f06b628e402f40338506013c0198063012a03640e281b5022612bc37f87030e0a540c1dd83c107d609b419883f8838b19446df8bab1ed204542e5805f18ca22cc1ad83c1029e0ca40da90ab250a149407340d9812a0a0c027803300c603640d4c651022a4c6a06cc07b024e02541cc803300c6139c06c88250506013c04680ad02771bfc0144113829e0d6c02f80df84fa037a056c13b0585025601980630506013c08c815106b2017c0fa81b48067191c019805d8032024a01cc2af250a10aa019c0510d2200cc00c8097103e209440c88230506013c04687a9036a00e402f835b06b20d741af814f023212bc08a926b02260f040538029047e1ebc3d6876b029600844f089b718ba54bc2ff80230bf500e601c840702a100e622b8703000e0da408c80a703b20d140a486ff041e1cc4014805d09a100ce00c8097103e209440c8283009e01ec0c981b50072017c0d484e700a21a44019899f121634342ff85fb0c3e188405d80ef0e0a025408c815107360e8c22b83690aaa155c6c480a6812b0f8415581c480670144348805f024e2094411808d014225844db89c90cea19c489c84f7015a1e243c585710ade00cc0a7811d06c20d9c20a82ab05d20254026888700520c7c4a1824707b100ce05680a1081e115c0b1800711ca00cc08c41a9803205de42c80928073064c03d8019012e02340509165007204b63d787ad0e9100e60c98019012e01ec8b2835f06ba023405088b90f5e0d6c0a7835f06ba06d40c9807b103e02843d4812d00a200e2096c81f104a2064411869109ba19c44db899f1a1a15a42fd40398326139c13580ec80330a0c0278039003201c60a8814f06b60a4c02f401980720a0c02787a902ee04641ac805f213e112c1f98aed049604b403381b510ee215c0388019010905de0bb8063007202343d48ea9032606a40da805109ce207c228885704d71a3c478889e835305dc0318691036a285c43b815309ce12b418441778f5205dc0d481ab90ae06d20d4c283009e00e40bb81a908a206d20d4c14f02a20d6c1f3805f219e038c22f85250c2505de01c8283009e06a4133826f0356546c02f817706b204620d5c14f02a249541ad805e83530a0c02781a9029e0d6c163805e835300e4a8d805f06b2) (ReplayFast.packedGroup 6 0x27b46f6889d222a01ec03680890e0601e2044c7ad0f5e212c05087a900ae02fc0f5899904461bec34786950f2e1b0435e88570e920a8421a88af062a136a036c0d7055200a400184e70f520a0c0278013036a02343d787ad010e280c505889d1b421da443b80970f9e028408c812b1b5a037415280a7059e01b4089805f0346137c69c84430a5d01b615480290ed21ea4141804f0026000c27381b5011a1ebc3d680d7010e280c6d0812b1b9214c40508877012e046406e82a5059e1f3c6d680a700a2343488a807b141237b40368523025e1bec36082a0810f21dc04b808d00521f3c028884b1556072c0538087016e0264086806d80da1944073406d8226017c08c80290ed221dc04b8051011a028402b80bf03d601b46e489e71bda1bf437d86950d821af420c406d866e21dc0898705012e015c0f5805f023200a404680511096028429885390266053c04482311c8e215c309928508b63df483692ab00d902263818107041209c4317808900da4a12089c2330249043643b8097067e1f3c55580a700a2142c291810d0a62044c09a805f04061c1403f413580920cdc43b836b01061ca439882ac826710dc23b8ca709f63e1c0dc829c825f02fc089c7050939043608c80a70ed2025c0508dc913ce27a46228ded113a156c2af80bf0c9a3fdc0238bef1146229402f81a30e961a5433e86f909021af4458409980a2023442580290f9e021c04c80b780f6064c086809a8133021c43b8097011a00a43e78aab014e1da4028884b023a1c1402b80bf0e06071c98d81eb01fa14c47ec80991b92044c2e689e113ce053c43989491bda02dc23a899902431bec332841c810f21dc04b808d00521f3c55580a701e204ac38280870a621c0c07ec11b1a22319431b408790ee025c04680290f9e2aac05380f10256047402480bf03960cdc3b48121010e142c2ad897b0e5230dc39880fd054d021e078812b023a015c382881310ee025c0288703038e55d40898099029e021c2e680b710e611d4097861301721ab40bd412f817637c402f83d31f6e41e2090cc65038e344208ec1591ed1035e04682a900521f3c3d687af050606d400184e700a2212c009804f014200b403185db0d22035c3b48647023a049c43b8097024204540968c5d0bfe02ec09789c9139625fc7028aab014e0564b0a805f0c6e54bc2989059101504be3e786910ed2191c3d687af131636ac37e86b9034e0b3c501897f1b4233c42b18745048e3fda096c9c71402262c25e412980c6191c3b486910bb600b43e7884b0142069490889c714021302090c0630c8e00a43b486910bb600b442580a1023204ac0d29211138e278429c86fd01ba0b3a08ec051109621dc02b805100c61a442ed802d0052025c4cc8e1b1392029c4cf891b223e04cc09540d7805a00a4078809a815b21dc0da409b832601ec020812080f336fca358f6880db026c13f875e806f191c03140038506013c37f81770f520a0c0278013000601b403c8037011a00a4a2c8063005a211406b81b508a2215c134826500d608c41a581ff05ca0abc16480ad08ea10a48ca81cd144e159c14740ad860e10b201bc283009e004c001806d00f2516442c81110052018c016808d029e02b408c8177036a21145ed8a27149a2524514891b1f7624e424680a10f5e1eb401b8e5d08360aec15e8a23111604b40ab869d0306047201bc48d108a1ea421a885704d20994035823103fe0abc2108187025a23845118037049e489a08ec6c9254d02b60a78283009e004c001806d00f209cc046802928b221640888063005a21140508399015a025c6fe847d1452289c5178fbb1236252444e85df016e106c20e82bb05c60af43d6888711162ba40ab890109b61b2412988051c2902de21a84372dee017a056c14f0506013c009800300da01e40469459036a00b403180290f52216406b84c5073209cc08888450f5e1eb405685df0bba02dc73e8a29144e28ac516892d1b4225244f68e051bda095402f81e7057a1e5c08e8491091e04242d987f9100a072a08ec2f50836096413082e5086a12940b981bf14ca215a084c893009a263cb8040b7908a1ae436586c9016e4654513894913da0bb417a40b78d921b2c2628845091e277c457804d1312248415e83471a7627b45008aa2815b00b4422891b1e4e280c51486cb0d92409c4578921068e2a8a03cc08d0052018c01682f680db5164014800300c600b4046884500260a0c02780ad029e01b406b80b705ee1c1438181c702aa05d403c827501b3096417284ab25e501e6382870302ea071c05c80c9071201e475e40b7814e216408c8129049202da064c705060e3b24172957523e6073203cc265250901b6056814f011a00a40018063005a004c141804f0192126c06b806d01b2013c11f807881b302340148e7d1452368442c8111029501b60a780630d7200b406b8ea900da071c31940d780f6064ca9840c9815a053c053808d0052516442c81110006018c01688450026046412480c908ea1254249862d047638546ad85db0bbe17742ec86c913c227a445a88b1009a32dc4f68e291312234469d82af03f644a402f81a123663ea408240c9814e00a408c808d232a28a46d0876d1ea102b6053808d0052516405681190ed6536a05bc119012e0a6c63040ad811a004c001802d00c6516414180a710b2)) (q (ReplayFast.packedGroup 6 0x25c02b83d7014e049472380670c1e024c028811b00f9019e033812f004a025c02b83d7014e049472382ef01be01fc07792c30052013c3b28093026302340998050825f115c1c683c3004a025c02b83d7014e037c03f80ef2586049407783bb1eda012402982ac81bf037c02b83d71c56029a03fc0250126014409e812f014e0494723807f01c64c1c0a2861300f6010407880290a161784a8a407f804a024c09780a7027a014404b83c3009204c40e7811b00a6394c03f870d011a04ce42580e68263009409780a7027a014403d82ff0bc204c411f917701d504c61e180250262049472383bd07720754919807d048104c612d8514825f025c012827307ae015c3918a4f0602284a092c4672c99046e1e1839307220c0422b908b08d2391c4bc860f0c26015c29083d7014e05fc45b811b0c1205ec05c4025812604bc0128125260e01ec04b80e3026a391c309850b01ea01040c98a3900a23bac09e89ad1a1a381426589c91c0604cc014412f804a049407181351c8e184c09b908b0a4203bc1e18393045202e40a98435260e01040c9812f1472046403d8151029e0e740bb84e700a2213c09e841d0262253a09bc0250786433a09ac467067904ce37d82ab0e3504c66228ded22321bec34781dd0c26051c2858198825f115c86741258536025a089c7d91205041e36088b4820311fc0b240e7812e0234001802900ae1f3c4038a01141227b46f682231d81002e1b08097011a00a423b87cf001501664258787000602843c780590f21035e3b4814081a7399405340cf9ed23d542388dbe816f099c21a88590d721b1413b827502a6024c2308c790b3e184c8348f5d2b9e10745b040ad8c06184a052c44b072a0e441f891bf0861022e25687d700b71c1c01440358bb6034a009c70d02ea10c2006c05b015a139c0da800d0232004c076803500d31c1c0464035829e1e1c00187150ede01a2009c1b5014a018c05684e700b6045c00981190d1e099c37f86bf009e04f4706808d094201ec020808b139227146868c550069015632388470d7e176c3488dab1392271c4e2899f12da31542fd8671113e218402a85170a1a16dc77640a580b61c1c05684e700b6023425694f500d1016e056811709ce06d400681a30052033c0a78451020e00b403180ed0c8e1f5c3b4805f0142003400981270232068413981a3098a1a3c086808d01ce02944e48a291b5602dc35f886304d20994410806b059a016c0ff804f041e4eb2052c7d70ed2039ca578aa3014a191c4cf897f1b42040480c8e7f019a035c7888fd705d61592073c6470fae1da45018a09133e36846f6901901ce36aa052c6470fae1da440387c314061b2c4cf8da120320292086c7d70ed202843c388450006481440386cb140628046d08a4d0149041e0148769001a068c0c08857011a000c0a08266820336844cf86470fae1da480c85ff10424814073c6cb0149033e01487d70ed2046402f83590142068413981a3098a12344248f8f1c9e28a45138a2b0006267c6d089491c0a1e1c0c08e7f154652bc06780630842106c323818706e6035c34d8f110bf9035e44481790825033e727880f295e000c18583470f0e244c16040a59cfe1d0c3a0825103d9016e1a7844d059a59ea02ac1c31d1e0794430400d801a004e08c801300bd003606b804f032a1ea408c81a300be04f405684e7022e003404687c5095a2114052805a801b0154006864700c612840da4055801a185c05684e701ae04f4093804f032a1ea40d0827300aa06d406784a100c604fc2ee91b10e3a1f5c3ee89db188a420c2b28545008e25dc45040cf8346035c0da8119009e04f405684e7022e029402a882100be06543d4808d095a016e38a88070012280c50089ff0432088449a89ed18aa1c743c88d910892227a02ac1b50346068408c80d7015a139c08b800d027a049c3d4827300b6029402a897d1402289c4038e8f0fba12b445784a1114204fcae14055834602b4273805b022e035c08c805f06b206544b7400d834602b427384c50232035c0ca804f00be045c03d81b500b604f41ac87a9014a033c02a84951ca204045148a2b126a24e470283af01ce1f5c408800d0e3d039e06b813d2109033e3ee8dd90401029602d87a90fbe37640e14055834602b427384c5034209cc08c80d7032a013c02f811700f606d402d813d06b2028409387a9115e22d4462892101ce17642f185e5110e086438f89d313ba32bc62a89331402204406782e700aa02941c140e791ee246c6038e0514521c7c4088221019d030605088af009a03043a440d38fae3c9202dc8451092211c046814f17c6016c0f7826902da0b4c0d680d304ae05aa06ec8451f2e21840ae814e815b02b40d140d7834602b406b87bb0369035e08c805f0792139c0d183c3011a12b40da884500ae045c3d48c8f03de035c4318a2b1c0a201c3b4813a81af1f043d484c5091a035c0a7833710a220340ae8d1a81af11d424684f1089e053a05bc6cb0d92216c42f880f295e0c3c1a080ce8133091413b408982da05aa043c76b0f9e139c03d805705fe064c2dc82c31c2a3a2c5148243048e09ec46c8da102621b4c079406d82ea09d2022c045079e0a32009c3c900ad000e0da8283009e000c27380d710ee025c04682a900521f3c3d687af00a2004c3d48087140628045048a0b1a1a) (ReplayFast.packedGroup 6 0x4f4013405980e61f5401e4027811a3c1c42780a1004e05849e181b101c1009e0468003109e028402c84dd040e1f4c0fe867a802f004402f804f032a00cc0a7835b012e10dc65b837d043208844a480110126017c04b8033029e10dc028884f06b6046423b841b0216013c383814f02b605840af89ed0142000c0468017057601643e988b5004e1d2c34988ee815b056c0b08477086e179c3358667033641e47e88ecc813b0d6c53b8a85122a24ec40540698bd22444244404594ee2452019c09300d2027438787070066194402280ad185613fc36f8af0815b140c24e408382f230540c740458ca21c3c38688008067024c034809d0e0e014c014870f027a025c050801100be014402480bf00ae02b404181eb023204ac01989d313b6277461b8ded113a044c4cc80b10df61a4c360852e806704ac08c804f0052065404781db01721ea401989c9121602cc0538249068a0112059c21724da08f40fc96a107e900ce0f580a1133202c4018868f0e9602cc019810104a20cfc51040b98052363c38f8237014d0276049813d009e025c0508069081e004402f8051032a000c046884b148a029c04e802901ce1f3c08e88070012003408c812b14062804702822104320d6447b893913da29dc0c78791122a0afa04ec093009e00440468003027a01a40ca80b9017e027205cc6510e121c2c17d409d839e017c04b8a45014e0284028804900ae020c0f5809d0fa602e44ed8caf1bda28044cc86fb10221b0414e40b980a202743e987d503d6023c38f87b3041e02cc4e58e0510220cdc1518751055902ce05886fb0e96041a058c695222102b6257870f09721c341dd83c10162097c07e8c65053e4aa2034c0930022017c0288195027a01040508097009e01ec0c980b3005202b44258068816f017c1e1800d07a203ac8eb40b38bc2445429d903d041a26a44ec8693195e1f6c3ec81db059d02b60c9804f0e7608740568707095e02343858709148a3614a6880eb078102b6028807b0bc203d408c8359198a0d6402885e11eb21c1c84880a10006246c2a48e18811f1ed46ac407d90ca11d41fa40678ae215bc026405b80ce09d413b865100b501d609e804f011a064c70640678de209da02dd069015900c635e86fa804b208c41286788023009404b803100b601d421a845710aa019c429804f014201f4028813d011e01ec0c980410bc21c1c014903d0a764454008820d0d2a27644d68d0d063607ac0f187d91c0a27243348644811f1c1c032407d829e139c23e884900fa01ec6668a2f113a084402b872301c6053c4248ccd145224d402787070c2600a428587651a4e205c340407d89ce4c2438687070b76184c02b81110c0608440c695b880cb074403240758062016c5278057012e28e438680750d1e391cb268707014e386c014407590ae06cc177405b8062025c001805b0d1e391c4f184672c9a293c053805719362172033c4992115016e001808d0062016c071897900f6476c0a2802880b7015c0188097004a016c22b908b15e6019c2738051147204f407381cf00fa1c2c140406795e6053c21a84ad08fa08444af895d129231544c386bf016d016e02b8031012e024c51c804f027a04c40e781931c3a029c1ef852a806300c451c809300ce01d43478e470d562144028808f00f640f402d408fa6021944301852909fe3b7c503407581c625e403d80510c261c1c2858029222a031c70140678062024c04b80670d1e391c42a88510232014402b84f500f601d40a784771332274444e9291014e08bc38685bb072901d60478799059a1fbc03a83a70f4d019e0188093012e00940338051029e213c08c847702a2015c0f580bf016610d426c8f8712be25944a48ded024102ce17785af10ad019e22b895505de1ef40ce80e5016623d41148352806305dc2738003011a28e404b80670d1e391c05c80e3026a029c1a28c9b00a204644088a03141236846f69229223200a403d870b0ca21c2401840b980ae019c72382dd0d1e05dc273808d00a2212c0018a39009e046404b80a1004a04f40738999013a30644e489c713961f543e98345126a25244b680a7045e02e40a8814f08ee3e1c06f843b0d822af454585190b35037e3e987d51096075c38e85190562040c3c68676817338ec0a4406782ee139c51c8003011a025c012806700a24c2403d85e1032603d4425804f0232028409e804123b600a406f87d50fa602e421a8457211605440a7858d08ee040c0f983048207057c0ad88b51516292436d40b98172215a06fc5e11096028440387c31406280434a89351a1a27b4266919b007a00bc0a7871f041e0b2a033c09700ae07ac0bb84e7011a01444258119004a019c06f843508ae13640a8814f12be259405f89491bda04847c340df82ee139c0468051109628e442b813d01ce02e68d48e58813b212c4038a01141227b46f68223233501fe09e80bf1d3a201a033c17709ce28e415a808d00a2212c08c809708ea11dc0a7845712aa10ac17c806b24be04f471d80e6804b009404b80df078601fc07780670e46293c180809d1a960ef204ec06701c6009452787230602391c234908b05a2049c04b80df00fe03bc1cc836b04e608a41ec861312821484466809d0172040c0d7817b00a2024a033c097004a0f0c02b83d7014e0494033908b00d603941c84067804a))) (q (q (ReplayFast.packedGroup 6 0x73c014805100c61a442ed8097014200b4001808d000e212c3e787fd029e280c5008059133e27b435e86c10bfe1e443c78031057a0aec2b880c3009901a60348701008901a603680290256024c028806902a2000404b8129011901b637f804480d3046402286ff00521c0404b8003011a1f3c03484d3014d01a604980511096115c0008063008a1a442ed802d04660da40a480bb2dda17fc21892251335011600f80930002018c1b5804f008a073c04080510d2200a42ed8a1c808b024c028800100c61a4402785db023201a40148045029e0544427811e808b01a4049804f00520464028800100c6025c0508045014e1a442ed81df143a13a405a4045812601b402780510002018c04b80450122015a036c04f00d200a404980510002018c34885db00062872034c707011a024c028800100c6013c02ec1df18d2345a00fc00100c6024c028807b003e01a202cc7cf05fa1ff200fc09300b20aac000802d00c601ec0c980510d22007c03680a7012e0d143ba805c80db585437f80bb040a00a2034c0fb00510166049805101ea007c02c814f109e0544000802d00d2026c01440698dfe007a02ec89b22310166380809300a2000403186910bb6046403d80970326330c02b845706d2029c001808d0dfe134c014404587ee115c9e7838f045200f638680d4803f013c04980510002018c53f807a801f0f7c11984b723aa4f6a003c0930002115c25780072156333c00f80a9058a003c1948445078100ce35c8032801725b442585db0ce200f42b8800b11c900f62ed8c5d007901063828703038e05d402080d900d9010642a80c8807b25b42ff81f120e900ce1328098804f44e47c087488043176c34c85f8802b15c402640118bb6147434b400180021c0404980510022017c04b8003011a212c010814f086e005401487690f9e201c500894913da01fc0f08ec10f2200c42b8856b05760adc15e81e90d2a056c06081968043024c028808d1096000c000801100be0284207801500521da48ed87cf01ce201c03d8a031402194468689ed03123b043c88e4700ba00bc16e8119025600841ac824f216e01143f640158dfe0002005c35d07d10006005804f000200a4008809300be025c019814f086e0d6c028884f01420654025801507a20f4c0538057023a01ec0c980f10bc225bc48e891b11ee2784500896b1296301c783807f03b6009c23c8aff0fb623ac08585411f422a12013c5e112de278401340318142000c04687cf00790056000804b00160044049805f012e00cc0a78437009e01440ca8041002a257c4e38fb3006236fc28380788063015c0f580a1017e00c40f58999053a137a00ac00b01260054008819500a2017c04b804f0066053c000804b00821e1c014843706b632bc65b894914ea0df40538219023a015c0f580bd1a6201644b189651c0a01bc40e807f00d21f6c19f81ca80ff213c0af951080d3013c10c80a100d21c6455888af117214fc2b688e880df004402f8caf03b625243c3835b00a2213c0508f6512de023c04e4059996e015c6988437017a07ac027835b06fa086465780a11f6601cc26f8059103a01a43da871915622a2c45c853f0ada13f2034c04f03b6081c56088b50d7a01fa02cccaf03b625241ad884f01423d944b7804d013a1af43ec86931f42281437c4041805210dc1ad884f014201ec0c980f10bc225bc48e88f712be27844b58c071f6601cc78381db004f009c3da8ab10e9622bc56095ba804f24744b5896f140242a47f68811053a2a2c2c78670802b0004025800b009e00a4008809300be025c019814f00a2213c0ca8003011a287c3e780a7002a0474073401586b6213c050807b032603c42f087ed123a246c4af896b13de3ecc783803c80170004008809300be025c019814f086e013c02881950bda003408c812b08ee012c005801500f61c34013893712be359c75f80ef00ae186432885470a9d009e0a78477086e0d6c42780a1196e25244b780ad021500560148119029e0d6c0418477025610dc42780a10bc22d8c0b88e7712de00541bd895d1252093c4f081bd01fe19f41bf874101a2231c560400b811a000c04b8477009e00a421b835b0142012c00580830f9e093c013895f14023ecc26b867d1fda3e845454027909e25244f68f6512de078403440018022024c02f80970066053c0288195000200340e7807b0326178409e8041002f1c1c0278003002e271c500871b0df5005e0468003014232bc4a4896d13da1c7c3d98f0700b2086401340018022024c02f8033002e257c50089c70002053c0e780510e0e01ba039c47920c901be04b84371f6604f404680030326025c050806f1022201c26787d3053a1be2037c08d0006064c04b80a109ae201c02087d300dd0006008809300be025c019814f002e257c7d989a9126e10dc028811908ee43fc6968ebf09ae19f402b8707067e0d0c0a7811908ee10dc427804f0142000c0468001125e24a460389f1128e00f408587d31006058410388b480031cec0a7843706b6013c0ca837f06fa02ec10c800112f235448834001811a053c08c8477109e02840ca807b032603d414c85e10002027c379846c802f0044049805f012e00cc0a7843706b6013c0ca8caf196e25244b689ed06fa088410c8017039e1c1c028807b0bc2064c783804f012e0284001808d00b2) (ReplayFast.packedGroup 6 0x10c8d8801b05ca1ed43db8023125e28ac7d789d510c50046010806300be015c06584e7001e1c1c014804f0fae014c02491b10f5200041f280110e1e1a3c4268fbf047e266c61b8e66806b1f5c00086bf0bb61a4401a8f230612053c0a98a16801f0084031802d00be045c00681190e0e1c0427380290fae0d64050804f009600d4007814f109212347c78c61145228ac1278935125a246c70281db1f5e288c2634035908e1afc01a405d90ee000202dc00108c23cea02cc00107e6092c3e0826501d90136133827520d2184c396804c80a30004230809509ca10b4b76816d1576323c00c80ec809b000413b88570b3e31e2022c323256100e614a814323a900de000846101ca099c177403183020002013c001093644ba011c11513ca132c31b85310045009600084510936285c73d870d02e9008e50d87a11711008600087070301007e2ed86910381007642291570fa211d400e8c28802b00042288e7b0029005e0008451001609a4132806b059a3ab421884e522b500560008bdd1d5a5bb411c401384ce002a008c0010c2a215a007c00b00021144134826517c601ac166834f044e004a005c00108a2215c177808904ba1e7c143912e800f099c02d4005800211848e24001801e0044380809300a200040318691012e0044003805f00060234002814f002a002c00b82b7068610dc1ad884b18ba25244f688c32032106c10a847900ce1e5200ac4f700fe251c4e2400b8126001c02f8097000a053c04680030002018c00a8011005a002c00bc0510d22025c05086ff00521f3c3b4812c80170d6c028884b0d22176c0508c5d12da27b40109019006e11e455e8ec10ce200a40e78192800b024c028808d1096000c0008063002a1a441cc85db012e0044003805f10b200b420784af004a002c4af89a9138e280427b898b002e00141a184df09ae07ac03b831d00ae0acc00f80230dfe00c2011c8fd0f21007e3c889ef13ea267c8f382f0802f12bc04b805f00a20f0c05b80db07a6029c1dd873b00ae49ac0778031205a01ea002c005000200b40498051000e017c04b8063002a103c008800b1402271c27b8691131600940118027095e023400185db0142084c0658057003e005c018c08d000600a407887fd24d6029a00fc84b008a23e40fd9002800b0004016809300a2001c02f809700c600542078011001628044e384f70d22262c38980250046009c257808d1096176c050801f000a031480c82131336269405b89eb12661f3c01c8224804f0d7c1ae801e80470144046884b00061a440f48021019a44e44cd89a5032627ac45e81cf0cda3b04014401f811a000c34885db0142008a005c02d00c6009404680510d22176c62e911f0bfe015c00f834300620db4005818b1fa213da005c35d081e023402886910142002c35e8026806332dc2578051005a086c05386ff24d603c40d2402780a2176c62e85ff203227b4207808d1096000c05083710016230c35c82b3255201343e685710f1d007e02886910bb6317401089ed12da0094257840f011a212c00180a1003e07dc01386c103c613dc33a89cb13a2054c0dd8e05113a07246c284d9014e0f0ca03402780a2212c01882af057210cc55e8d7c804b0144046884b00061a442ed80a1086a110c2208ccf2156054c1578027138e13dc012803113de27cc4fa899f12d640642ff805d0cf201641bb81cf157a230412680288063212c01840599096137433c867f0f29011642588f713e200c63c884a70f2900962ed835f06ba0dbc26e85ff1de20092013c051109625b44f690750d7258843c8401580221c04049800700be014400080630bb604641ac8097001a1a4402c80a1002200b40468015029e10dc23b82131f72031401b893712be271c7d9807309ae262c45888af0686234401386bb020a00c46ab4037886e212c34885db18ba25244b6807f08360adc15e82bb0e8e1af45524015800200b4049800700be0044031800d012e014408c840f002a00c637f812a8047137401180310a223f5c4cf88ec8063212c3a58891116a239c3ea81630f1e19fc33c4023811a000c026833f0faa203200fc5db18ba17fc2fd901912da212c0188fd7004500561ac85db0d22023401b8213018a212c00188f71236209c00f89f112c2272449984f7131637148b882e1042a11fc00a8794806f110400f40319096176c62e896d203217fc44584dd11ca452a00fc84b0bb60d6434880590142246c48e8827192e26dc4e48c731c5213dc4c590190bfe017430b801f11c61d2c2b5914a803f233c45a8105070d005e37f80118002018c323804f002e00a404980510002018c34885db012e001c02f802d0096004400f897d138e011437e401f81260004028804f003e018a008c7b50a3a460c00840178126014400080630bb6025c003805f005a1cec01880b7001a053c0e78193027a005a018c0930002001c02f805100c600c44af897d138e280401b81cf00bb1a4488c807a806f014403186910bb6025c08c835900b204f401b4059819a110c1094037823201440318691131613dc39d85db009e216401b878700b21ed47d0881106221faa02cc0a10a5e011628d820b185e0d2201bc05d011900c6028804f003f31740ef4007800e003e0008036800f024c00f804500d2073c00387bb00c9001e0008093003e0114034800f014e)) (q (ReplayFast.packedGroup 6 0x2402e8117029a0442004c0070002002c37f8008801721dc0884009800e017c0278005014e017408784e7001e0032003c009001601740098a3909ce001c35f8033031a00dc13395b104ae4aca003c009001601740008013065a001c51c8016802700240058a39001601740028c9b0006023427387d10055002e005870100ba139c00280a7000e0464001808d0026053c56d8f9680270234005806300120174273801302a6005402c8050802b211434886bf20ea462c44f40138002118464e808509ca22fa005c0070026002c00a814e802f0014383816e802b000443b84e7000a326c05381190e0e00a43eb803f1f1d002e009800900020054005801700320fcc84f822b007a28c200ac0090002004c230887709ce018c01686910bb6007c4cd8015017617fc2f5870f00790056000887709ce1afc42380630d220294518815307e641d400a896d08ea19ca009c05d011a000c0278005000e046400484e71936004c38a814e8027001464d802d00021184009820f213e0e3c1ca96ed1469004e008871f2ba20072004c00110ee004c380801309ce002400280a7000e046400084c5000602342568adb113e037435f82668027139c004805f000e046400280a7032a013c00d8c9b001e03e403d8193002617840098847000211441ac85cf12361ea4514807c8037017c00280a7009e139c006c08d095a13e2004c0630c8e000443b80090e02001c00484e7001a1bfc004400d80c6046401680248013000443b804f00c6017c00280a7000e046405084e70012003c64d807b03261764383808b0052092475c8e670076124c24a89e10a862aa445a400980c6017c0038119000a0034273808d108a000c053804f043e0d6464d84ad1f224002003c0050002001c00d80f707ba08b40cf801b00ba139c004808d0006008435f889f095a211451389ed075228a44cf8007000240ac05d8a3900f6178403194eb1e710086004808d0006006c02e84e7000e000407b8235045a40ac05d83dd08c2001405380190dfe067c42b802903261f043b48e1505aa3a2c13c80868037000443b8007000a029c27380090006023400d807b00421afc56d889e8043139c0468845000612b400280a7004203e41d489ed140235a2010c0010936028c020401b89ce00240468003000a034a004c701000f000443b804f000a326c00084e7000e118407b820f001212b4001808d0022476470f807b08ea0e940228316802328a4513893513da1c7c0178d908013139c0038005000203dc8df8027029e212410783dd2056013c64d870700521f5c004807b006200e4258870f1c7d002605d800108c2001405386170d8a21845148935133e34346d0923712561b4c939800926ca00dc17f805701e60182004c617005a53ac031871f257e3582003c4e7009e0014053819500be03e401382af000e01ec00784ad011a211444295d11851001e02f84e7009e0014053800726960232003c617009e1c1c0044005800a001c02e810e800f00042e98007027600442568003000a31dc03d40118e02001e00085d3009e001c01480052d6201ea004c02900f600040c0806303264822003c00500ba139c3838074800b0014003805d0221001e37f8005009e204c000805d000e044408b84e701ee1c1c256820f000604f4004400580220014000887709ce006c001808d095a0084011804b0057013c0158807031a28042b389ed1b21008e010801b011a0004008887709ce008c015c04f027a3832011c0010d7e099c07440218036000443b84e7095a000c02791b100c5006e00880010036016c0c0401b802200b40318707009e00a4000846110ee139c3eb804b07e2014c32391b10f52215c00d964d1982176c00c401b8002118442b83f10232015400c834f045e02ba008c00110ee001e00380110dfe0442008c00709ce003c256808d0006017c00080230dfe00a4015802d00c60044754814f00e2035c00d4011811a1bfc01484e7108a12b400180570042053c1ad8011003721143b4801b100e280c50089ff1f76246c4f68c550bbe409c89181088057001c00786ff005200041f284e7095a0234001876901ae201c4ff80cf18aa013435c8e7c8047001c273800f0232008c01680630dfe009601484ad011a000c00084c5021a1da43478025100d008e08c800709ce003c256808d00060004262802300521da406b880704ce00964ff8c5501b9008e37f800789ce003c256808d009e001ca7a8062804300041f284510936285ca0391b7225e39bcb2082d68023176c09c4007809e0654007827309ce12b40018001000e20bc091811101d60f940e98c87027a01240048807041e280c1518935069e1c74723850b19fa184a003c4e7001e0234027813d1c1a1ae435f8006801f1c04007819500220084031802309ce017c00080f908a23aa4012801f00ae266c88f40238e0e0442008c05f001e029c027821f193606542738117001a046405583590042018c3838029049200ac73389e113ce27a465b8f911bda38a41c08c010bea17dc42d86f4801f1c042738001001e1c1c01487d702220e640108063005a09cc02f84c5009e012c01a8025029e21240118011024e04540db83db008618e44a282e5114e18dc02381688047139c007805f004200b403180010e0e0444014804f006a00940a7884900961f5c0508011022a) (q (ReplayFast.packedGroup 1 0x17408b8005000203dc8df8027029e043c273811105b6002c38380051936001c02780090002017408b80f7041e139c001808d095a0044433400b800e) (ReplayFast.packedGroup 0 0xda800700ba044437f80090002001c02e81172056044471d80070012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h36 h48 h56 h60 h62 h100 h105 h113 h122 h123 h125 h128
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z2863 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z814 u49 49),Z3827,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1420,Z2141⟩,⟨⟨(R u71 Z309 71),(R u128 (R (R Z3316 u112 112) u120 120) 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z965,Z3943,Z965,Z965⟩,Z1540,Z2311⟩,⟨⟨Z493,Z3500,Z493,Z493⟩,⟨(R u70 Z1100 70),Z4019,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z633,Z3656,Z633,Z633⟩,⟨Z1293,Z4101,Z1293,Z1293⟩,Z1889,(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2924 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3875,Z863,Z863⟩,Z1454,Z2193⟩,⟨⟨(R u1 Z373 1),Z3351,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z996,Z3961,Z996,Z996⟩,Z1564,Z2360⟩,⟨⟨Z522,Z3545,Z522,Z522⟩,⟨(R u71 Z1139 71),Z4039,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,(R Z2564 u49 49)⟩,⟨⟨(R u70 Z670 70),Z3712,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1332,Z4133,Z1332,Z1332⟩,(R u70 Z1940 70),(R u113 Z2738 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3098,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3904,Z900,Z900⟩,Z1492,(R u48 (R u36 Z2228 36) 48)⟩,⟨⟨Z427,Z3405,Z427,Z427⟩,⟨(R Z1027 u5 5),Z3981,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1585,(R u48 Z2386 48)⟩,⟨⟨Z563,Z3581,Z563,Z563⟩,⟨(R u56 Z1176 56),(R Z4060 u60 60),(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1760,(R Z2615 u49 49)⟩,⟨⟨(R u7 Z704 7),Z3749,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4160 u62 62),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2796⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3232 u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z3922,Z931,Z931⟩,Z1520,Z2278⟩,⟨⟨Z460,Z3441,Z460,Z460⟩,⟨(R u6 Z1063 6),Z4001,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1614,Z2427⟩,⟨⟨Z599,Z3616,Z599,Z599⟩,⟨(R u57 Z1229 57),Z4080,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u36 Z1823 36),Z2647⟩,⟨⟨Z745,Z3786,Z745,Z745⟩,Z1404,(R u57 Z2076 57),Z2817⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u56 Z2881 56) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3831,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1424,Z2158⟩,⟨⟨(R u71 Z313 71),Z3320,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z974,Z3947,Z974,Z974⟩,Z1545,(R Z2326 u125 125)⟩,⟨⟨Z500,Z3509,Z500,Z500⟩,⟨Z1110,Z4025,Z1110,Z1110⟩,(R u113 (R u65 Z1685 65) 113),(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R u6 Z642 6),Z3663,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1307,Z4117,Z1307,Z1307⟩,(R Z1901 u69 69),Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2954 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3883,Z873,Z873⟩,Z1468,Z2201⟩,⟨⟨(R u1 Z382 1),Z3372,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1001,Z3967,Z1001,Z1001⟩,Z1569,Z2365⟩,⟨⟨Z528,Z3563,Z528,Z528⟩,⟨(R u71 Z1148 71),(R Z4045 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1742 u100 100),(R u113 Z2570 113)⟩,⟨⟨(R u70 Z677 70),Z3718,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1345,(R Z4138 u62 62),Z1345,Z1345⟩,(R u70 Z1949 70),Z2753⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u57 Z3118 57),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z907,Z3908,Z907,Z907⟩,(R Z1507 u62 62),(R u48 Z2236 48)⟩,⟨⟨Z434,Z3415,Z434,Z434⟩,⟨Z1035,Z3985,Z1035,Z1035⟩,Z1590,(R u48 Z2390 48)⟩,⟨⟨Z575,Z3591,Z575,Z575⟩,⟨Z1190,Z4064,Z1190,Z1190⟩,Z1786,Z2619⟩,⟨⟨(R u71 Z717 71),Z3760,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1378,(R Z4167 u62 62),Z1378,Z1378⟩,(R u71 Z2000 71),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3236 u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z942,Z3928,Z942,Z942⟩,Z1526,Z2285⟩,⟨⟨Z469,Z3452,Z469,Z469⟩,⟨(R u6 Z1073 6),Z4005,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1623 128),(R Z2432 u112 112)⟩,⟨⟨Z612,Z3620,Z612,Z612⟩,⟨(R u57 Z1235 57),Z4085,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1853,(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R u48 Z755 48),Z3792,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1408,(R u57 Z2083 57),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u56 (R Z2885 u40 40) 56) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3837,Z847,Z847⟩,Z1429,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3327,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z979,Z3951,Z979,Z979⟩,Z1550,(R u48 Z2330 48)⟩,⟨⟨Z506,Z3515,Z506,Z506⟩,⟨(R u7 Z1120 7),(R Z4030 u62 62),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1698,(R u113 Z2537 113)⟩,⟨⟨(R u6 Z650 6),Z3672,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4122,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1914 6),(R Z2722 u49 49)⟩⟩,⟨⟨⟨Z88,(R u57 Z3011 57),Z88,Z88⟩,⟨Z884,Z3895,Z884,Z884⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z391,Z3378,Z391,Z391⟩,⟨Z1006,(R Z3973 u60 60),Z1006,Z1006⟩,Z1575,(R Z2377 u112 112)⟩,⟨⟨Z551,Z3569,Z551,Z551⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,(R u113 Z2577 113)⟩,⟨⟨(R u7 Z688 7),Z3724,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1353,(R Z4150 u60 60),Z1353,Z1353⟩,Z1958,Z2759⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3198 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z916,Z3912,Z916,Z916⟩,Z1511,Z2253⟩,⟨⟨Z443,Z3425,Z443,Z443⟩,⟨Z1045,Z3989,Z1045,Z1045⟩,Z1599,Z2399⟩,⟨⟨Z579,Z3596,Z579,Z579⟩,⟨(R Z1212 u120 120),Z4070,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R Z1796 u100 100),(R u113 Z2624 113)⟩,⟨⟨(R u71 Z726 71),Z3764,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1386,Z2005,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3247 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z950,(R Z3934 u60 60),Z950,Z950⟩,Z1531,Z2297⟩,⟨⟨Z477,Z3469,Z477,Z477⟩,⟨Z1079,(R Z4011 u62 62),Z1079,Z1079⟩,Z1634,(R u48 Z2442 48)⟩,⟨⟨Z619,Z3632,Z619,Z619⟩,⟨Z1277,Z4091,Z1277,Z1277⟩,Z1869,(R u56 Z2660 56)⟩,⟨⟨(R Z787 u112 112),Z3806,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1412,Z2124,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2918 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3854,Z854,Z854⟩,Z1449,Z2183⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3335,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z987,Z3957,Z987,Z987⟩,Z1560,Z2336⟩,⟨⟨Z513,Z3524,Z513,Z513⟩,⟨(R u7 Z1127 7),Z4034,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u36 Z1705 36),Z2560⟩,⟨⟨(R u70 Z661 70),Z3706,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1322,Z4127,Z1322,Z1322⟩,(R u6 Z1925 6),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3015 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3900,Z894,Z894⟩,Z1483,Z2223⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3385,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1017,Z3977,Z1017,Z1017⟩,Z1581,Z2382⟩,⟨⟨Z556,Z3575,Z556,Z556⟩,⟨(R u56 Z1167 56),Z4054,(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R u36 Z1752 36),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3739,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4155 u60 60),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1976 7),(R Z2778 u62 62)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3211,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3918,Z925,Z925⟩,Z1516,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨Z453,Z3434,Z453,Z453⟩,⟨(R Z1055 u69 69),Z3995,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1610 u64 64),Z2421⟩,⟨⟨Z586,Z3611,Z586,Z586⟩,⟨(R u57 Z1220 57),(R Z4075 u62 62),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u36 Z1809 36),(R u113 Z2633 113)⟩,⟨⟨(R u71 Z732 71),Z3780,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1399 u60 60),(R u57 Z2067 57),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u128 Z3297 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z956,Z3938,Z956,Z956⟩,Z1536,Z2301⟩,⟨⟨Z484,Z3486,Z484,Z484⟩,⟨(R u70 Z1093 70),Z4015,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),(R (R u48 (R Z2459 u40 40) 48) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3651,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1287,Z4096,Z1287,Z1287⟩,Z1880,Z2677⟩,⟨⟨(R u1 Z795 1),Z3817,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1416,Z2136,(R Z2854 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z2866 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3828,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1421,Z2143⟩,⟨⟨(R u71 Z310 71),Z3317,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z966,Z3944,Z966,Z966⟩,Z1541,Z2317⟩,⟨⟨Z495,Z3501,Z495,Z495⟩,⟨(R u70 Z1102 70),Z4021,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u113 (R u65 Z1676 65) 113),(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨(R u6 Z635 6),Z3658,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1294,Z4113,Z1294,Z1294⟩,Z1892,(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2925 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z866,Z3880,Z866,Z866⟩,Z1456,Z2194⟩,⟨⟨(R u1 Z376 1),Z3352,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z998,Z3962,Z998,Z998⟩,Z1565,Z2361⟩,⟨⟨Z525,Z3546,Z525,Z525⟩,⟨(R u71 Z1142 71),Z4041,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,(R Z2565 u49 49)⟩,⟨⟨(R u70 Z673 70),Z3713,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1336,Z4134,Z1336,Z1336⟩,(R u70 Z1941 70),(R u113 Z2739 113)⟩⟩,⟨⟨⟨Z141,(R (R Z3102 u122 122) u123 123),Z141,Z141⟩,⟨Z902,Z3905,Z902,Z902⟩,Z1493,(R u48 Z2230 48)⟩,⟨⟨Z428,Z3410,Z428,Z428⟩,⟨(R Z1028 u5 5),Z3982,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1586,(R u48 Z2387 48)⟩,⟨⟨Z568,Z3582,Z568,Z568⟩,⟨(R u56 Z1178 56),(R Z4061 u62 62),(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1763,(R Z2616 u49 49)⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1375,Z4161,Z1375,Z1375⟩,(R u71 Z1993 71),Z2797⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3233 u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z933,Z3925,Z933,Z933⟩,Z1522,Z2279⟩,⟨⟨Z463,Z3443,Z463,Z463⟩,⟨(R u6 Z1067 6),Z4002,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u128 Z1617 128),(R Z2429 u112 112)⟩,⟨⟨(R Z601 u5 5),Z3617,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1231 57),Z4081,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R u36 Z1824 36) u40 40),(R u56 Z2648 56)⟩,⟨⟨(R u48 Z749 48),Z3787,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1405,(R u57 Z2078 57),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 (R Z2882 u40 40) 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z834 65) 113),Z3832,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1426,Z2161⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3321,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z975,Z3948,Z975,Z975⟩,Z1546,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z501,Z3510,Z501,Z501⟩,⟨(R u7 Z1113 7),Z4026,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1309,Z4118,Z1309,Z1309⟩,(R Z1904 u69 69),Z2710⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2955 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z3884,Z876,Z876⟩,(R (R Z1476 u89 89) u125 125),Z2203⟩,⟨⟨(R u1 Z383 1),Z3373,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1002,Z3968,Z1002,Z1002⟩,Z1571,Z2372⟩,⟨⟨Z529,Z3564,Z529,Z529⟩,⟨(R u71 Z1150 71),(R Z4046 u62 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1743 u100 100),(R u113 Z2571 113)⟩,⟨⟨(R u70 Z679 70),Z3719,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1346,Z4139,Z1346,Z1346⟩,(R u70 Z1950 70),(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u57 Z3122 57),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z909,Z3909,Z909,Z909⟩,Z1508,(R u36 Z2238 36)⟩,⟨⟨Z437,Z3417,Z437,Z437⟩,⟨Z1037,Z3986,Z1037,Z1037⟩,Z1592,(R u48 Z2392 48)⟩,⟨⟨Z576,Z3593,Z576,Z576⟩,⟨Z1191,Z4066,Z1191,Z1191⟩,Z1789,(R Z2620 u49 49)⟩,⟨⟨(R u71 Z720 71),Z3761,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1380,(R u71 Z2002 71),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3237,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z945,Z3929,Z945,Z945⟩,Z1528,Z2289⟩,⟨⟨Z472,Z3454,Z472,Z472⟩,⟨(R u6 Z1074 6),Z4006,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u128 Z1626 128),(R Z2433 u112 112)⟩,⟨⟨Z613,Z3623,Z613,Z613⟩,⟨Z1269,(R Z4087 u60 60),Z1269,Z1269⟩,Z1860,(R u56 Z2654 56)⟩,⟨⟨(R u48 Z758 48),Z3801,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1409,Z2086,Z2832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2914 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3839,Z849,Z849⟩,Z1430,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3328,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z981,Z3952,Z981,Z981⟩,Z1552,(R u48 Z2331 48)⟩,⟨⟨Z507,Z3519,Z507,Z507⟩,⟨(R u7 Z1122 7),Z4031,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1699,Z2541⟩,⟨⟨(R u6 Z651 6),Z3674,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4123,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1915 6),(R Z2723 u49 49)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3012 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3896,Z886,Z886⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3380,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1008,(R Z3974 u60 60),Z1008,Z1008⟩,Z1576,(R Z2378 u112 112)⟩,⟨⟨Z552,Z3570,Z552,Z552⟩,⟨(R u71 Z1156 71),Z4050,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u36 Z1748 36),Z2579⟩,⟨⟨(R u7 Z691 7),Z3733,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1354,(R Z4151 u62 62),Z1354,Z1354⟩,(R u7 Z1971 7),Z2760⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 Z3199 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z919,Z3913,Z919,Z919⟩,Z1512,Z2259⟩,⟨⟨Z448,Z3427,Z448,Z448⟩,⟨Z1048,Z3990,Z1048,Z1048⟩,Z1601,Z2401⟩,⟨⟨Z580,Z3598,Z580,Z580⟩,⟨(R Z1213 u120 120),Z4071,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u36 Z1801 36),Z2626⟩,⟨⟨(R u71 Z727 71),Z3775,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1387,(R (R Z2060 u100 100) u120 120),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3263 u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z951,(R Z3935 u62 62),Z951,Z951⟩,Z1533,Z2298⟩,⟨⟨Z478,Z3470,Z478,Z478⟩,⟨(R u70 Z1086 70),(R Z4012 u62 62),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,(R u48 Z2448 48)⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,⟨Z1281,Z4092,Z1281,Z1281⟩,(R Z1874 u5 5),(R u36 Z2663 36)⟩,⟨⟨(R Z789 u112 112),Z3808,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1413,Z2126,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2919 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z856,Z3861,Z856,Z856⟩,Z1450,Z2185⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3337,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z990,Z3958,Z990,Z990⟩,Z1561,(R u48 Z2340 48)⟩,⟨⟨Z516,Z3528,Z516,Z516⟩,⟨(R u7 Z1129 7),Z4035,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u36 Z1707 36),Z2561⟩,⟨⟨(R u70 Z664 70),Z3707,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1325,(R Z4129 u60 60),Z1325,Z1325⟩,(R Z1926 u40 40),(R u113 Z2732 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3095 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3901,Z895,Z895⟩,Z1484,(R u48 Z2224 48)⟩,⟨⟨Z421,Z3386,Z421,Z421⟩,⟨Z1019,Z3978,Z1019,Z1019⟩,Z1582,(R u48 Z2383 48)⟩,⟨⟨Z557,Z3577,Z557,Z557⟩,⟨Z1168,Z4056,Z1168,Z1168⟩,(R u36 Z1754 36),Z2594⟩,⟨⟨(R u7 Z700 7),Z3741,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4156 u62 62),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2784⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3227,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z926,Z3919,Z926,Z926⟩,Z1517,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨Z454,Z3436,Z454,Z454⟩,⟨(R Z1056 u69 69),Z3996,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1611 u64 64),Z2422⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,⟨(R u57 Z1223 57),Z4076,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R u36 Z1820 36) u40 40),(R u113 Z2636 113)⟩,⟨⟨Z735,Z3782,Z735,Z735⟩,(R Z1400 u60 60),(R u57 Z2070 57),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u128 Z3303 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z957,Z3940,Z957,Z957⟩,Z1537,Z2302⟩,⟨⟨Z486,Z3488,Z486,Z486⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),(R (R u48 (R Z2460 u40 40) 48) u64 64)⟩,⟨⟨(R Z630 u69 69),Z3652,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1290,Z4097,Z1290,Z1290⟩,Z1881,Z2682⟩,⟨⟨(R u1 Z798 1),Z3823,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1417,Z2138,(R Z2855 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z2872 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3829,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1422,Z2154⟩,⟨⟨(R u71 Z311 71),Z3318,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z968,Z3945,Z968,Z968⟩,Z1543,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z496,Z3505,Z496,Z496⟩,⟨(R u70 Z1103 70),Z4022,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1679 65),(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R u6 Z638 6),Z3660,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1295,Z4114,Z1295,Z1295⟩,Z1895,(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3881,Z868,Z868⟩,Z1457,Z2195⟩,⟨⟨(R u1 Z377 1),Z3353,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z999,Z3965,Z999,Z999⟩,Z1566,Z2362⟩,⟨⟨Z526,Z3547,Z526,Z526⟩,⟨(R u71 Z1144 71),Z4042,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,(R Z2566 u49 49)⟩,⟨⟨(R u70 Z674 70),Z3715,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1339,Z4135,Z1339,Z1339⟩,(R u70 Z1944 70),(R u113 Z2745 113)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u57 Z3116 57),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z903,Z3906,Z903,Z903⟩,(R Z1505 u62 62),(R u36 Z2232 36)⟩,⟨⟨Z431,Z3412,Z431,Z431⟩,⟨Z1032,Z3983,Z1032,Z1032⟩,Z1587,(R u48 Z2388 48)⟩,⟨⟨Z569,Z3586,Z569,Z569⟩,⟨(R u56 Z1181 56),Z4062,(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1772,(R Z2617 u49 49)⟩,⟨⟨Z709,Z3758,Z709,Z709⟩,⟨Z1376,(R (R Z4165 u60 60) u62 62),Z1376,Z1376⟩,(R u71 Z1997 71),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3234 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z935,Z3926,Z935,Z935⟩,Z1523,Z2280⟩,⟨⟨Z466,Z3445,Z466,Z466⟩,⟨(R u6 Z1069 6),Z4003,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1620 128),(R Z2430 u112 112)⟩,⟨⟨(R Z602 u5 5),Z3618,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1232 57),Z4083,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R u36 Z1825 36) u40 40),(R u36 Z2650 36)⟩,⟨⟨Z751,Z3789,Z751,Z751⟩,Z1406,(R u57 Z2080 57),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u56 (R Z2883 u40 40) 56) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z837 65) 113),Z3833,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1427,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z315,Z3323,Z315,Z315⟩,⟨Z976,Z3949,Z976,Z976⟩,Z1547,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z503,Z3512,Z503,Z503⟩,⟨(R u7 Z1116 7),Z4027,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u36 Z1695 36),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u6 Z647 6),Z3668,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1312,(R Z4120 u60 60),Z1312,Z1312⟩,Z1905,Z2716⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2956 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3885,Z880,Z880⟩,(R (R Z1477 u89 89) u125 125),Z2205⟩,⟨⟨(R u1 Z385 1),Z3375,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1003,Z3969,Z1003,Z1003⟩,Z1572,Z2374⟩,⟨⟨Z540,Z3566,Z540,Z540⟩,⟨(R u71 Z1152 71),Z4047,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1744,(R u113 Z2573 113)⟩,⟨⟨Z682,Z3721,Z682,Z682⟩,⟨Z1347,Z4147,Z1347,Z1347⟩,(R u70 Z1951 70),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3123 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z911,Z3910,Z911,Z911⟩,Z1509,(R u48 (R u36 Z2241 36) 48)⟩,⟨⟨Z440,Z3422,Z440,Z440⟩,⟨Z1039,Z3987,Z1039,Z1039⟩,Z1593,Z2394⟩,⟨⟨Z577,Z3594,Z577,Z577⟩,⟨Z1194,Z4067,Z1194,Z1194⟩,(R Z1794 u100 100),(R u113 Z2621 113)⟩,⟨⟨(R u71 Z721 71),Z3762,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1381,(R u71 Z2003 71),Z2806⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z3245 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z947,Z3930,Z947,Z947⟩,Z1529,Z2291⟩,⟨⟨Z473,Z3458,Z473,Z473⟩,⟨(R u6 Z1076 6),(R Z4009 u60 60),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u128 Z1628 128),(R u48 Z2436 48)⟩,⟨⟨Z616,Z3625,Z616,Z616⟩,⟨Z1272,(R Z4088 u62 62),Z1272,Z1272⟩,Z1863,(R u36 Z2657 36)⟩,⟨⟨Z760,Z3803,Z760,Z760⟩,Z1410,Z2117,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2915 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z850,Z3840,Z850,Z850⟩,Z1440,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3331,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z984,Z3953,Z984,Z984⟩,Z1553,(R u48 Z2333 48)⟩,⟨⟨Z510,Z3521,Z510,Z510⟩,⟨(R u7 Z1124 7),Z4032,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1701,Z2557⟩,⟨⟨(R u6 Z653 6),Z3675,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4125,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1923 6),(R Z2725 u49 49)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3013 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3897,Z889,Z889⟩,Z1481,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3382,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1009,(R Z3975 u62 62),Z1009,Z1009⟩,Z1578,(R Z2379 u112 112)⟩,⟨⟨Z553,Z3572,Z553,Z553⟩,⟨Z1158,Z4052,Z1158,Z1158⟩,(R u36 Z1749 36),Z2580⟩,⟨⟨(R u7 Z694 7),Z3735,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1356,Z4152,Z1356,Z1356⟩,(R u7 Z1973 7),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3200 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z921,Z3914,Z921,Z921⟩,Z1513,Z2265⟩,⟨⟨Z450,Z3432,Z450,Z450⟩,⟨(R Z1051 u69 69),Z3993,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1604,Z2419⟩,⟨⟨Z581,Z3602,Z581,Z581⟩,⟨(R Z1214 u120 120),Z4072,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u36 Z1802 36),Z2630⟩,⟨⟨(R u71 Z729 71),Z3776,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1389,(R (R (R Z2062 u100 100) u112 112) u120 120),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z3291 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z952,(R Z3936 u62 62),Z952,Z952⟩,Z1534,Z2299⟩,⟨⟨Z480,Z3472,Z480,Z480⟩,⟨(R u70 Z1089 70),Z4013,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1644 1),(R (R u48 (R Z2456 u40 40) 48) u64 64)⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,⟨Z1283,Z4093,Z1283,Z1283⟩,(R Z1875 u5 5),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R Z791 u112 112),Z3809,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1414,Z2132,Z2850⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2921 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3866,Z858,Z858⟩,Z1451,Z2188⟩,⟨⟨Z368,Z3339,Z368,Z368⟩,⟨Z993,Z3959,Z993,Z993⟩,Z1562,(R u48 Z2342 48)⟩,⟨⟨Z519,Z3534,Z519,Z519⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,(R Z2562 u49 49)⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1328,(R Z4130 u62 62),Z1328,Z1328⟩,(R u70 Z1935 70),(R u113 Z2733 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3096 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3902,Z896,Z896⟩,Z1486,(R u36 Z2225 36)⟩,⟨⟨Z424,Z3388,Z424,Z424⟩,⟨Z1022,Z3979,Z1022,Z1022⟩,Z1583,(R u48 Z2384 48)⟩,⟨⟨Z560,Z3578,Z560,Z560⟩,⟨(R u56 Z1170 56),Z4057,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1757,Z2604⟩,⟨⟨(R u7 Z701 7),Z3743,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4157,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1978 7),Z2787⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3228,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z928,Z3920,Z928,Z928⟩,Z1518,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨Z457,Z3437,Z457,Z457⟩,⟨Z1057,Z3997,Z1057,Z1057⟩,(R Z1612 u64 64),Z2424⟩,⟨⟨Z592,Z3614,Z592,Z592⟩,⟨(R u57 Z1225 57),Z4077,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R u36 Z1821 36) u40 40),Z2639⟩,⟨⟨Z739,Z3783,Z739,Z739⟩,Z1402,(R u57 Z2072 57),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z962,Z3941,Z962,Z962⟩,Z1538,Z2304⟩,⟨⟨Z487,Z3491,Z487,Z487⟩,⟨(R u70 Z1097 70),Z4017,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1661 u49 49),(R (R u48 (R Z2461 u40 40) 48) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3653,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1291,(R Z4099 u60 60),Z1291,Z1291⟩,Z1883,Z2688⟩,⟨⟨(R u1 Z804 1),Z3825,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1418,Z2139,(R Z2856 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R u56 (R Z2880 u40 40) 56) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u113 (R u65 Z828 65) 113),Z3830,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1423,Z2156⟩,⟨⟨(R u71 Z312 71),Z3319,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z973,Z3946,Z973,Z973⟩,Z1544,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z498,Z3508,Z498,Z498⟩,⟨Z1105,Z4023,Z1105,Z1105⟩,(R u113 (R u65 Z1682 65) 113),(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1306,Z4116,Z1306,Z1306⟩,(R Z1900 u69 69),Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 (R Z2929 u49 49) 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3882,Z872,Z872⟩,Z1462,Z2196⟩,⟨⟨(R u1 Z379 1),Z3357,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1000,Z3966,Z1000,Z1000⟩,Z1567,Z2363⟩,⟨⟨Z527,Z3550,Z527,Z527⟩,⟨(R u71 Z1146 71),Z4043,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1741 u100 100),(R u113 Z2568 113)⟩,⟨⟨(R u70 Z676 70),Z3716,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1344,(R Z4137 u60 60),Z1344,Z1344⟩,(R u70 Z1946 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z162,(R u57 Z3117 57),Z162,Z162⟩,⟨Z905,Z3907,Z905,Z905⟩,(R Z1506 u62 62),(R u48 (R u36 Z2234 36) 48)⟩,⟨⟨Z433,Z3413,Z433,Z433⟩,⟨Z1034,Z3984,Z1034,Z1034⟩,Z1589,(R u48 Z2389 48)⟩,⟨⟨Z574,Z3589,Z574,Z574⟩,⟨Z1184,Z4063,Z1184,Z1184⟩,Z1783,(R Z2618 u49 49)⟩,⟨⟨(R u71 Z714 71),Z3759,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1377,(R Z4166 u60 60),Z1377,Z1377⟩,(R u71 Z1999 71),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3235 u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z939,Z3927,Z939,Z939⟩,Z1525,Z2283⟩,⟨⟨Z468,Z3446,Z468,Z468⟩,⟨(R u6 Z1071 6),Z4004,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1622 128),(R Z2431 u112 112)⟩,⟨⟨Z610,Z3619,Z610,Z610⟩,⟨(R u57 Z1234 57),Z4084,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2651⟩,⟨⟨(R u48 Z752 48),Z3791,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1407,(R u57 Z2081 57),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u56 (R Z2884 u40 40) 56) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3835,Z845,Z845⟩,Z1428,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3325,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z977,Z3950,Z977,Z977⟩,Z1549,Z2329⟩,⟨⟨Z504,Z3514,Z504,Z504⟩,⟨(R u7 Z1118 7),(R Z4029 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u36 Z1696 36),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u6 Z648 6),Z3670,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4121 u62 62),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1912 6),(R Z2721 u49 49)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3010 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3886,Z882,Z882⟩,(R Z1478 u125 125),Z2214⟩,⟨⟨(R u1 Z386 1),Z3376,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1004,Z3970,Z1004,Z1004⟩,Z1573,(R Z2376 u112 112)⟩,⟨⟨Z550,Z3568,Z550,Z550⟩,⟨(R u71 Z1153 71),Z4048,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1745 u100 100),(R u113 Z2574 113)⟩,⟨⟨Z686,Z3722,Z686,Z686⟩,⟨Z1348,Z4148,Z1348,Z1348⟩,Z1952,(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3124 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z913,Z3911,Z913,Z913⟩,Z1510,Z2252⟩,⟨⟨Z442,Z3424,Z442,Z442⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,Z1595,Z2398⟩,⟨⟨Z578,Z3595,Z578,Z578⟩,⟨Z1200,Z4068,Z1200,Z1200⟩,(R Z1795 u100 100),(R u113 Z2623 113)⟩,⟨⟨(R u71 Z723 71),Z3763,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1383,(R u71 Z2004 71),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z3246 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z948,(R Z3933 u60 60),Z948,Z948⟩,Z1530,Z2294⟩,⟨⟨Z474,Z3467,Z474,Z474⟩,⟨(R u6 Z1077 6),(R Z4010 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u128 Z1629 128),(R u48 Z2439 48)⟩,⟨⟨Z618,Z3629,Z618,Z618⟩,⟨Z1275,Z4089,Z1275,Z1275⟩,Z1866,(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z777,Z3805,Z777,Z777⟩,Z1411,Z2122,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2917 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z852,Z3841,Z852,Z852⟩,Z1442,Z2170⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3333,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z986,Z3954,Z986,Z986⟩,Z1559,Z2334⟩,⟨⟨Z512,Z3522,Z512,Z512⟩,⟨(R u7 Z1126 7),Z4033,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u36 Z1704 36),Z2559⟩,⟨⟨Z656,Z3686,Z656,Z656⟩,⟨(R Z1321 u122 122),Z4126,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),(R Z2726 u49 49)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3014 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3898,Z892,Z892⟩,Z1482,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1013,(R Z3976 u62 62),Z1013,Z1013⟩,Z1579,(R Z2381 u112 112)⟩,⟨⟨Z555,Z3574,Z555,Z555⟩,⟨Z1163,Z4053,Z1163,Z1163⟩,(R u36 Z1751 36),Z2586⟩,⟨⟨(R u7 Z695 7),Z3737,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1365,Z4153,Z1365,Z1365⟩,(R u7 Z1974 7),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3209 u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z924,Z3917,Z924,Z924⟩,Z1514,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨Z451,Z3433,Z451,Z451⟩,⟨(R Z1053 u69 69),Z3994,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1609 u64 64),Z2420⟩,⟨⟨Z583,Z3603,Z583,Z583⟩,⟨(R Z1215 u120 120),(R Z4074 u60 60),(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u36 Z1803 36),(R u113 Z2632 113)⟩,⟨⟨(R u71 Z730 71),Z3778,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1392,(R (R (R Z2063 u100 100) u112 112) u120 120),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z3294 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z954,Z3937,Z954,Z954⟩,Z1535,Z2300⟩,⟨⟨Z481,Z3483,Z481,Z481⟩,⟨(R u70 Z1091 70),Z4014,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1647 1),(R (R u48 Z2458 48) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3642,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1286,Z4095,Z1286,Z1286⟩,(R Z1876 u5 5),Z2675⟩,⟨⟨Z792,Z3816,Z792,Z792⟩,Z1415,Z2135,(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2922 57),Z35,Z35⟩,⟨Z860,Z3868,Z860,Z860⟩,Z1453,Z2191⟩,⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z995,Z3960,Z995,Z995⟩,Z1563,(R Z2354 u62 62)⟩,⟨⟨Z521,Z3539,Z521,Z521⟩,⟨Z1132,Z4038,Z1132,Z1132⟩,Z1718,(R Z2563 u49 49)⟩,⟨⟨(R u70 Z668 70),Z3710,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1330,Z4131,Z1330,Z1330⟩,(R u70 Z1938 70),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z3097 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3903,Z898,Z898⟩,Z1487,Z2227⟩,⟨⟨Z425,Z3390,Z425,Z425⟩,⟨(R Z1025 u5 5),Z3980,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1584,(R u48 Z2385 48)⟩,⟨⟨Z562,Z3579,Z562,Z562⟩,⟨(R u56 Z1172 56),Z4058,(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1758,Z2613⟩,⟨⟨(R u7 Z703 7),Z3746,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1373 u123 123),(R Z4159 u60 60),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1979 u40 40),Z2788⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3231,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z929,Z3921,Z929,Z929⟩,Z1519,Z2276⟩,⟨⟨Z459,Z3439,Z459,Z459⟩,⟨(R u6 Z1060 6),Z3998,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1613 u64 64),Z2425⟩,⟨⟨Z596,Z3615,Z596,Z596⟩,⟨(R u57 Z1226 57),Z4079,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R u36 Z1822 36) u40 40),(R Z2645 u123 123)⟩,⟨⟨(R u48 Z743 48),Z3784,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1403,(R u57 Z2074 57),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u128 (R (R Z3315 u112 112) u120 120) 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z963,Z3942,Z963,Z963⟩,Z1539,Z2306⟩,⟨⟨Z490,Z3498,Z490,Z490⟩,⟨(R u70 Z1099 70),Z4018,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1670 65),(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨(R Z632 u69 69),Z3654,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1292,(R Z4100 u62 62),Z1292,Z1292⟩,Z1886,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u1 Z806 1),Z3826,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1419,Z2140,(R Z2857 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
