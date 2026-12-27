import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 1835104) (lf 58827831877675) (lf 58827831877675)) (lf 954875284611965122) (lf 1585320401457250336)) (node (node (lf 47830836387863) (lf 3440961) (lf 47830836387863) (lf 47830836387863)) (lf 7583703087) (lf 5167996997) (lf 61030211084363)) (node (node (lf 837756402579759250) (lf 3342703) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 6107619411) (lf 1957999)) (node (node (lf 11208532131) (lf 139649252048936) (lf 11208532131) (lf 11208532131)) (lf 34638576148511) (lf 15101288653) (lf 1153058409375531192))) (node (node (node (lf 13423149193) (lf 3211543) (lf 13423149193) (lf 13423149193)) (node (lf 1053937981860438178) (lf 2080894) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117661570228418) (lf 7181459523)) (node (node (lf 118209782210711) (lf 3195211) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 5436465227) (lf 131407411962027)) (node (node (lf 10805813397) (lf 3424633) (lf 10805813397) (lf 10805813397)) (lf 33539064422427) (lf 1761367) (lf 140203773485263)) (node (node (lf 125905424130211) (lf 117660227125306) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196232862) (lf 1008926177527169180) (lf 210015244632158))) (node (node (node (lf 1543675923) (lf 3211553) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 119311039013061) (lf 13134568224772871192612)) (node (node (lf 101715094462613) (lf 3424599) (lf 101715094462613) (lf 101715094462613)) (lf 12416606357) (lf 16040714443) (lf 68726792478797)) (node (node (lf 6375858207) (lf 3408255) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 119311441764505) (lf 141303419363537)) (node (node (lf 96218610196643) (lf 128656283091016) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 52232909938719) (lf 141304359002337))) (node (node (node (lf 46731190509587) (lf 3178801) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 12175256455500821782594) (lf 132506789388489)) (node (node (lf 1269787) (lf 3539297) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 114912858317001) (lf 130307900350637)) (node (node (lf 6509830175) (lf 131951596797976) (lf 6509830175) (lf 6509830175)) (lf 139100906021037) (lf 136903761928345) (lf 1859763)) (node (node (lf 128104447402121) (lf 123159664394326) (lf 128104447402121) (lf 128104447402121)) (lf 55530505150531) (lf 140202699612375) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 138553498501216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026937276964864197) (lf 17248821471)) (node (node (lf 10256632915856673923090) (lf 3547567) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 7583703081) (lf 7315497029) (lf 61030076801067)) (node (node (lf 1286173) (lf 3457393) (lf 1286173) (lf 1286173)) (lf 12416639129) (lf 6107586579) (lf 69826572574799)) (node (node (lf 12013854883) (lf 117659958689846) (lf 12013854883) (lf 12013854883)) (lf 69823216672815) (lf 16980336853) (lf 208915598770236))) (node (node (node (lf 1679517) (lf 3375385) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 139653681234026) (lf 3020251173) (lf 3020251173)) (lf 1477220814650114056) (lf 15369789635)) (node (node (lf 963870386419859607) (lf 3178833) (lf 963870386419859607) (lf 963870386419859607)) (lf 11289668611578869858322) (lf 5302214727) (lf 1071986469458690218)) (node (node (lf 1286293) (lf 3539321) (lf 1286293) (lf 1286293)) (lf 11584834534455804051498) (lf 122610110881943) (lf 1080995317913600174)) (node (node (lf 11611218085) (lf 1523770) (lf 11611218085) (lf 11611218085)) (lf 4228358177) (lf 1135030265628426396) (lf 1720444884026638398))) (node (node (node (lf 3422740499) (lf 3227941) (lf 3422740499) (lf 3422740499)) (lf 12684992677) (lf 119310502109321) (lf 128108474425509)) (node (node (lf 119309428007063) (lf 3391835) (lf 119309428007063) (lf 119309428007063)) (lf 12685090981) (lf 8781650092566125297862) (lf 62129722662957)) (node (node (lf 12819112095) (lf 3539327) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 136903762043081) (lf 141303419314353)) (node (node (lf 95668787273890) (lf 139651399532616) (lf 95668787273890) (lf 95668787273890)) (lf 6644359235) (lf 69825364418591) (lf 141304224751857))) (node (node (node (lf 86321931657363) (lf 3408183) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 129206509478091) (lf 128108474212521)) (node (node (lf 50031738707987) (lf 3424613) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552530086) (lf 132506252353743) (lf 132507057823949)) (node (node (lf 10625756950164884652056) (lf 100066832859176) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1135011022429847708) (lf 9150593986187843141784) (lf 25233924152)) (node (node (lf 128105521160357) (lf 131955757547606) (lf 128105521160357) (lf 128105521160357)) (lf 55531042086981) (lf 140202699579599) (lf 3350935)))) (node (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 131956697071716) (lf 102815948431523) (lf 102815948431523)) (lf 1468220762757849154) (lf 17248821465)) (node (node (lf 100615582834835) (lf 3342661) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 15906480331) (lf 13355938164705535279146)) (node (node (lf 2214830101) (lf 3391859) (lf 2214830101) (lf 2214830101)) (lf 136901614297241) (lf 186922681647124) (lf 13503521126143666798638)) (node (node (lf 8338730055520019054755) (lf 1490998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866551) (lf 15101239501) (lf 208915598770236))) (node (node (node (lf 647199) (lf 3522841) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 138555109113976) (lf 4094042157) (lf 4094042157)) (lf 119310502125765) (lf 1053967672365564066)) (node (node (lf 13745439023113) (lf 3375445) (lf 13745439023113) (lf 13745439023113)) (lf 1466515) (lf 7449731143) (lf 1941613)) (node (node (lf 2214846487) (lf 3391869) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 999917878962077846) (lf 62129856946257)) (node (node (lf 1026915284316102818) (lf 138550948364346) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4094042145) (lf 69825498701915) (lf 140203773386943))) (node (node (node (lf 10403094675) (lf 3309863) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 8560226109437932765320) (lf 130307766132901)) (node (node (lf 101715631349897) (lf 3318163) (lf 101715631349897) (lf 101715631349897)) (lf 103366442500260) (lf 62127843434569) (lf 68726792429613)) (node (node (lf 14966579355) (lf 109961363914776) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 136904298930389) (lf 8892402629997261095088)) (node (node (lf 26940786663461) (lf 125358553464916) (lf 26940786663461) (lf 26940786663461)) (lf 15235326147) (lf 140202833862875) (lf 1157564759124410592))) (node (node (node (lf 14295408787) (lf 3391803) (lf 14295408787) (lf 14295408787)) (lf 16040452267) (lf 129206509461699) (lf 136904835670185)) (node (node (lf 120407194837147) (lf 3359083) (lf 120407194837147) (lf 120407194837147)) (lf 855784546461073558) (lf 1008921229322191048) (lf 139104127590605)) (node (node (lf 123156108132504) (lf 117659019165736) (lf 123156108132504) (lf 123156108132504)) (lf 4228341791) (lf 1558297154224275482) (lf 141303956185305)) (node (node (lf 128105521160329) (lf 123159932829786) (lf 128105521160329) (lf 128105521160329)) (lf 125907571876035) (lf 9371954918371161194654) (lf 3514795)))) (node (node (node (node (lf 145140367032329) (lf 3227925) (lf 145140367032329) (lf 145140367032329)) (node (lf 129204361715875) (lf 1917034) (lf 129204361715875) (lf 129204361715875)) (lf 118211393151171) (lf 1859683)) (node (node (lf 118209782161559) (lf 3342663) (lf 118209782161559) (lf 118209782161559)) (lf 131953275027624) (lf 1679557) (lf 130307900334283)) (node (node (lf 10805813403) (lf 3539315) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 14564368581) (lf 132507192090831)) (node (node (lf 1315075283132653602) (lf 138550679928886) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 140200551833759) (lf 16980385949) (lf 16980484285))) (node (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 128107132035271) (lf 59930162274341)) (node (node (lf 10330428896601853558792) (lf 3490133) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550824099) (lf 14966989007) (lf 62129722712109)) (node (node (lf 4228112411) (lf 3506557) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 122060220711062) (lf 1657386792527724592)) (node (node (lf 30239724216359) (lf 119860189937736) (lf 30239724216359) (lf 30239724216359)) (lf 1441185969377509408) (lf 53332690001951) (lf 1153061708313116862))) (node (node (node (lf 12013756563) (lf 3457321) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 1663051) (lf 1044961022799544484)) (node (node (lf 7969822190145161576596) (lf 3440993) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442385556) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 8191210140627843104918) (lf 123155503644696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658900734477227884572) (lf 136903762026649) (lf 811091)) (node (node (lf 97318121824421) (lf 136353669906516) (lf 97318121824421) (lf 97318121824421)) (lf 1017924579749298371) (lf 123710025162911) (lf 3162371))) (node (node (node (lf 954848893111279762) (lf 3277117) (lf 954848893111279762) (lf 954848893111279762)) (lf 8781505959783715651750) (lf 1053955576194228418) (lf 1117020815994978472)) (node (node (lf 102815008776339) (lf 3211631) (lf 102815008776339) (lf 102815008776339)) (lf 8120639543) (lf 5839167571) (lf 8855504637150434525356)) (node (node (lf 3422855203) (lf 1376296) (lf 3422855203) (lf 3422855203)) (lf 8523341879) (lf 14967070875) (lf 140754200363224)) (node (node (lf 8560118005452542083208) (lf 131956025983066) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 53332689952801) (lf 3211529))))) (node (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 128657893703776) (lf 58827831894059) (lf 58827831894059)) (lf 1026932878649893058) (lf 193520556703776)) (node (node (lf 47832447000599) (lf 3473729) (lf 47832447000599) (lf 47832447000599)) (lf 3288703017) (lf 7315497035) (lf 61030211084331)) (node (node (lf 981871590655615122) (lf 3375473) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 5839151171) (lf 69826572574827)) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 16980386011) (lf 1153058409375531192))) (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (node (lf 1053944579064422562) (lf 131957099724906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1646665) (lf 7181459491)) (node (node (lf 819742003801809042) (lf 3244363) (lf 819742003801809042) (lf 819742003801809042)) (lf 3691405331) (lf 5436465223) (lf 131407411765419)) (node (node (lf 12684894365) (lf 3449251) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 1540282755446358086) (lf 140203773485231)) (node (node (lf 11611185315) (lf 119859250413626) (lf 11611185315) (lf 11611185315)) (lf 1144019320927797406) (lf 1135030266031145116) (lf 210015244632126))) (node (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 128107132035269) (lf 1603340847750348836)) (node (node (lf 119307280507029) (lf 3490135) (lf 119307280507029) (lf 119307280507029)) (lf 12685041829) (lf 14966972615) (lf 68726792478765)) (node (node (lf 86441664369572614550798358) (lf 3441023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844155546) (lf 123709622509769) (lf 141303419347177)) (node (node (lf 100616656707747) (lf 131954818023496) (lf 100616656707747) (lf 100616656707747)) (lf 5570601027) (lf 69825364451407) (lf 141304358969585))) (node (node (node (lf 46731190542357) (lf 3227955) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 12175328513094859710530) (lf 132506789388457)) (node (node (lf 32437673631771) (lf 3342691) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835849238) (lf 132505178595533) (lf 139104127639757)) (node (node (lf 2214830105) (lf 136349643374616) (lf 2214830105) (lf 2214830105)) (lf 139100906021021) (lf 9150593986187843240136) (lf 1851570)) (node (node (lf 101716705222821) (lf 125358687682646) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 122610245099679) (lf 3260675)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 139653010145376) (lf 96218878664867) (lf 96218878664867)) (lf 1630279) (lf 123710025179345)) (node (node (lf 10256777031044749778962) (lf 3178821) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11216124826914795126824) (lf 14027432139) (lf 58830516477995)) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (lf 16711622839) (lf 1744981) (lf 69826572574767)) (node (node (lf 15235080355) (lf 119858981978166) (lf 15235080355) (lf 15235080355)) (lf 69823216672799) (lf 14698586269) (lf 25502392380))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 136355548954736) (lf 4094009387) (lf 4094009387)) (lf 1477224663142154248) (lf 15369789603)) (node (node (lf 963870386419851410) (lf 3211601) (lf 963870386419851410) (lf 963870386419851410)) (lf 1499315) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 1548445) (lf 3187075) (lf 1548445) (lf 1548445)) (lf 11584834534455804051482) (lf 119311441649815) (lf 1144046262788145326)) (node (node (lf 125905692598437) (lf 128655343566906) (lf 125905692598437) (lf 125905692598437)) (lf 4228325425) (lf 1826911) (lf 141304358887647))) (node (node (node (lf 5570224147) (lf 3309861) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 128106595131529) (lf 130307497681093)) (node (node (lf 101715631349909) (lf 3440987) (lf 101715631349909) (lf 101715631349909)) (lf 12685090965) (lf 1712209) (lf 68727060930637)) (node (node (lf 14966595743) (lf 92369177608216) (lf 14966595743) (lf 14966595743)) (lf 4094124077) (lf 119311441666201) (lf 132506789224625)) (node (node (lf 100066833784994) (lf 117661971955796) (lf 100066833784994) (lf 100066833784994)) (lf 6644392003) (lf 105784551419033653416149022) (lf 141304224751841))) (node (node (node (lf 10268876947) (lf 3424567) (lf 10268876947) (lf 10268876947)) (lf 16040468655) (lf 129206375243971) (lf 136905372803273)) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552530070) (lf 132505178579145) (lf 132507057823917)) (node (node (lf 123705863938201) (lf 102265856147496) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 9150593986187708924056) (lf 25233924152)) (node (node (lf 128104447385737) (lf 136353804124246) (lf 128104447385737) (lf 128104447385737)) (lf 11953868503918762827842) (lf 140202699579551) (lf 3416479)))) (node (node (node (node (lf 40134926082057) (lf 3326223) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 136354743648356) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 17248821457)) (node (node (lf 118207768879251) (lf 3162439) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 14027432133) (lf 13355929156955920744490)) (node (node (lf 4093911069) (lf 3424627) (lf 4093911069) (lf 4093911069)) (lf 12416524441) (lf 1531270608053633044) (lf 13503584177088541343790)) (node (node (lf 1351717) (lf 128655075131446) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 16980386005) (lf 17249050861))) (node (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 7315267629) (lf 139654620758136) (lf 7315267629) (lf 7315267629)) (lf 128106595147973) (lf 1876069)) (node (node (lf 18143619768329) (lf 3391829) (lf 18143619768329) (lf 18143619768329)) (lf 12550856883) (lf 7449862223) (lf 62129722712165)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 122060287959190) (lf 1657386792662171728)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 1441185969646010416) (lf 53332690034719) (lf 140754603065566))) (node (node (node (lf 12013707411) (lf 3375401) (lf 12013707411) (lf 12013707411)) (lf 3288719403) (lf 8560262138234951729288) (lf 128108474179749)) (node (node (lf 119307817394313) (lf 3342687) (lf 119307817394313) (lf 119307817394313)) (lf 103366442500244) (lf 62128917192783) (lf 110016382146554406048989228)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 123709622493337) (lf 9445818464107209818288)) (node (node (lf 10920724719606218145828) (lf 1736788) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13624729795) (lf 123710025195679) (lf 1157564759124345056))) (node (node (node (lf 10537345173) (lf 3440955) (lf 10537345173) (lf 10537345173)) (lf 12819226791) (lf 129207314800843) (lf 1117024664621449416)) (node (node (lf 102814874558611) (lf 3391851) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 1080978823360118984) (lf 139104127590573)) (node (node (lf 123156108116120) (lf 119858042454056) (lf 123156108116120) (lf 123156108116120)) (lf 8523341883) (lf 1558297154224209946) (lf 141303956185273)) (node (node (lf 6789194545579406164104) (lf 125358956118106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 9371954918371161129118) (lf 3547567)))) (node (node (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167055019) (lf 1966192) (lf 129205167055019) (lf 129205167055019)) (lf 113263121064130) (lf 7181475939)) (node (node (lf 100615985488019) (lf 3408201) (lf 100615985488019) (lf 100615985488019)) (lf 131953275011240) (lf 15906480325) (lf 130307900334251)) (node (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (lf 1116994424628641944) (lf 14564368533) (lf 132507192090799)) (node (node (lf 1315106069726666786) (lf 139650191573046) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 860289795624386718) (lf 16980287693) (lf 140754468831420))) (node (node (node (lf 1695919) (lf 3391773) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 128107668906183) (lf 1603340847750594628)) (node (node (lf 10330428900450345598984) (lf 3539285) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550824083) (lf 16040730831) (lf 68726792478821)) (node (node (lf 6375596059) (lf 3539325) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 123709622509781) (lf 132507192107241)) (node (node (lf 30239724199971) (lf 123158724870216) (lf 30239724199971) (lf 30239724199971)) (lf 1441184869865881632) (lf 69825498701903) (lf 140203706269886))) (node (node (node (lf 801725406134829203) (lf 3195179) (lf 801725406134829203) (lf 801725406134829203)) (lf 4228243499) (lf 58829979623499) (lf 1062975421309026468)) (node (node (lf 7969822186296669536392) (lf 3473761) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 62128917192777) (lf 132507057873069)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 12685107373) (lf 136904298930377) (lf 811059)) (node (node (lf 92919941079177) (lf 138552693194836) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 140202833862863) (lf 3187075))) (node (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 1053962173398221003) (lf 1117024664621220008)) (node (node (lf 120407194820755) (lf 3244399) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 6107603027) (lf 9298240007368015970476)) (node (node (lf 2886000675) (lf 128654135607336) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 14698504347) (lf 140754200363192)) (node (node (lf 8560118009301034123400) (lf 138553095848026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 193520556818512) (lf 3227913))))) (node (node (node (node (node (lf 548899) (lf 3293453) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 131956428636256) (lf 58827831861283) (lf 58827831861283)) (lf 1026937276696404162) (lf 15101321433)) (node (node (lf 47832446984211) (lf 3506497) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 5436448837) (lf 59930565173323)) (node (node (lf 981886983952629915) (lf 3408241) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279021593) (lf 5839151123) (lf 62129856929871)) (node (node (lf 15235063971) (lf 109963377180726) (lf 15235063971) (lf 15235063971)) (lf 69823216705583) (lf 15101288605) (lf 2072701))) (node (node (node (lf 147339658756124) (lf 3277079) (lf 147339658756124) (lf 147339658756124)) (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 13060772240729089523746)) (node (node (lf 963857191877664914) (lf 3260747) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959840803) (lf 6376005711) (lf 129207851638955)) (node (node (lf 1319069) (lf 3473785) (lf 1319069) (lf 1319069)) (lf 32439015923739) (lf 1540282755446358038) (lf 1144046262788374734)) (node (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (lf 4228358201) (lf 1135030266031079580) (lf 210015244501054))) (node (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 114912455598217) (lf 130307766132963)) (node (node (lf 101715631349911) (lf 3539287) (lf 101715631349911) (lf 101715631349911)) (lf 12685041813) (lf 16040714439) (lf 68727060930661)) (node (node (lf 10805829787) (lf 3473791) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 136904298930391) (lf 132507057856721)) (node (node (lf 100617059377319) (lf 136352864600136) (lf 100617059377319) (lf 100617059377319)) (lf 6644342851) (lf 69825364451359) (lf 141304358969569))) (node (node (node (lf 1243008891927830546) (lf 3277107) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 11879702699) (lf 113813212455107) (lf 136904835899593)) (node (node (lf 50031738724379) (lf 3375461) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091735) (lf 123709085573321) (lf 139104127639725)) (node (node (lf 6509830173) (lf 138548666662936) (lf 6509830173) (lf 6509830173)) (lf 16980091053) (lf 8265118743802991411352) (lf 2039929)) (node (node (lf 97318121808009) (lf 1753174) (lf 97318121808009) (lf 97318121808009)) (lf 46734412161093) (lf 140202699612367) (lf 3293443)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 1867876) (lf 102816082665643) (lf 102816082665643)) (lf 47834058006599) (lf 141302345490593)) (node (node (lf 10256777044239291965458) (lf 3195205) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 97318524526761) (lf 13758980293) (lf 13355938164705535475786)) (node (node (lf 1946378261) (lf 3506545) (lf 1946378261) (lf 1946378261)) (lf 101717107875993) (lf 46734814781461) (lf 69826438324303)) (node (node (lf 12013887651) (lf 123157516910646) (lf 12013887651) (lf 12013887651)) (lf 105015911309487) (lf 16980336845) (lf 208915598770236))) (node (node (node (lf 13691617436) (lf 3424537) (lf 13691617436) (lf 13691617436)) (node (lf 7315234859) (lf 138554572243056) (lf 7315234859) (lf 7315234859)) (lf 1477224663142137864) (lf 15772442819)) (node (node (lf 1253401) (lf 3244369) (lf 1253401) (lf 1253401)) (lf 1532083) (lf 7449731147) (lf 1062978719843958954)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (lf 11584825526706189451290) (lf 122609976533143) (lf 1144045712696787118)) (node (node (lf 15369314469) (lf 131953878499386) (lf 15369314469) (lf 15369314469)) (lf 4228325409) (lf 53332690034775) (lf 141304358887615))) (node (node (node (lf 3422773267) (lf 3211559) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 8560262142083443769540) (lf 125909316706469)) (node (node (lf 119307280490633) (lf 3490139) (lf 119307280490633) (lf 119307280490633)) (lf 12416491669) (lf 53331750412365) (lf 68727060930605)) (node (node (lf 10671579287) (lf 100065759117336) (lf 10671579287) (lf 10671579287)) (lf 4094124061) (lf 136903762043033) (lf 9445818464107210014928)) (node (node (lf 100067236438178) (lf 119860995244116) (lf 100067236438178) (lf 100067236438178)) (lf 13356277955) (lf 123710025195735) (lf 141304224686305))) (node (node (node (lf 117108257235091) (lf 3506487) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 129207314784459) (lf 136905372803241)) (node (node (lf 10404368998033204142098) (lf 3506533) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 828762948696850582) (lf 132506252353741) (lf 139104396091597)) (node (node (lf 88521290514584) (lf 109962437656616) (lf 88521290514584) (lf 88521290514584)) (lf 4228341815) (lf 1794139) (lf 25233924152)) (node (node (lf 101716705222793) (lf 138552827412566) (lf 101716705222793) (lf 101716705222793)) (lf 11953940561512800755778) (lf 9371954918371161194702) (lf 3449251)))) (node (node (node (node (lf 145138219417609) (lf 3178773) (lf 145138219417609) (lf 145138219417609)) (node (lf 129205167038635) (lf 138553766936676) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 17248821409)) (node (node (lf 100615985504407) (lf 3211591) (lf 100615985504407) (lf 100615985504407)) (lf 97318457409704) (lf 1712333) (lf 13355938164155175485482)) (node (node (lf 4093878293) (lf 3473779) (lf 4093878293) (lf 4093878293)) (lf 16711622825) (lf 1531270608053633044) (lf 13503584176538449985582)) (node (node (lf 55528088969251) (lf 131953610063926) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866527) (lf 15101239453) (lf 141304224653501))) (node (node (node (lf 148439304618014) (lf 3195163) (lf 148439304618014) (lf 148439304618014)) (node (lf 4094009381) (lf 139654889193596) (lf 4094009381) (lf 4094009381)) (lf 110514274869385) (lf 59930162520133)) (node (node (lf 18143619751945) (lf 3424597) (lf 18143619751945) (lf 18143619751945)) (lf 12282388643) (lf 14027448523) (lf 68727060930667)) (node (node (lf 6375612447) (lf 3441021) (lf 6375612447) (lf 6375612447)) (lf 103916399583387) (lf 118761685827734) (lf 1657386792662171696)) (node (node (lf 25841275035683) (lf 116561655005256) (lf 25841275035683) (lf 25841275035683)) (lf 1441185969646010400) (lf 53332690001999) (lf 140754603065534))) (node (node (node (lf 10403111059) (lf 3408169) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 8560262142083443769480) (lf 1062977070778040516)) (node (node (lf 6789122479188201341064) (lf 3375457) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167016476820) (lf 53331750395977) (lf 132507057873125)) (node (node (lf 14966579351) (lf 117657945423896) (lf 14966579351) (lf 14966579351)) (lf 8389107757) (lf 136903762026697) (lf 9445818464106941382832)) (node (node (lf 10920724719606218145800) (lf 128657088397396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 15235342531) (lf 123710025162959) (lf 1157564758855909600))) (node (node (node (lf 14295441557) (lf 3522875) (lf 14295441557) (lf 14295441557)) (lf 16040452263) (lf 129207314768067) (lf 1117024664621449384)) (node (node (lf 120407060603027) (lf 3457387) (lf 120407060603027) (lf 120407060603027)) (lf 3825655849) (lf 1080987069898670284) (lf 9298240007368016167116)) (node (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (lf 4228309039) (lf 1558295504352788506) (lf 141303956054201)) (node (node (lf 8560118009301034123428) (lf 1785946) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311491) (lf 9371954918370892693662) (lf 3383707)))) (node (node (node (node (lf 11275534473) (lf 3326229) (lf 11275534473) (lf 11275534473)) (node (lf 129205167022243) (lf 2031736) (lf 129205167022243) (lf 129205167022243)) (lf 117661167575234) (lf 6778806339)) (node (node (lf 118208171532435) (lf 3424585) (lf 118208171532435) (lf 118208171532435)) (lf 1466419) (lf 1941709) (lf 130307900137643)) (node (node (lf 12684861595) (lf 3375481) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 14295802005) (lf 140203907735759)) (node (node (lf 95119098552483) (lf 109963645616186) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196298414) (lf 16980287645) (lf 2089087))) (node (node (node (lf 13825851550) (lf 3359007) (lf 13825851550) (lf 13825851550)) (lf 11611234469) (lf 119310502125705) (lf 1603340847750594596)) (node (node (lf 10330428900450345582600) (lf 3359063) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12685090995) (lf 13893198023) (lf 59930565189709)) (node (node (lf 4228112407) (lf 3359103) (lf 4228112407) (lf 4228112407)) (lf 102816351084699) (lf 119311441764553) (lf 141303419363561)) (node (node (lf 1324083581899038754) (lf 125357748158536) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1597507) (lf 69825498701855) (lf 141304359002361))) (node (node (node (lf 1220629) (lf 3260715) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 7969822190145161576584) (lf 3490145) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579666835947558) (lf 12396644407632502292552) (lf 139104127639781)) (node (node (lf 2214846489) (lf 1245208) (lf 2214846489) (lf 2214846489)) (lf 12685107357) (lf 123709622395033) (lf 679987)) (node (node (lf 128104447402149) (lf 139652204838996) (lf 128104447402149) (lf 128104447402149)) (lf 46734143692867) (lf 140202833862815) (lf 3195139))) (node (node (node (lf 30238247673875) (lf 3375425) (lf 30238247673875) (lf 30238247673875)) (lf 3288719401) (lf 1679437) (lf 1925227)) (node (node (lf 120409073901723) (lf 3285391) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 5704933443) (lf 9298226494919463764140)) (node (node (lf 6644097059) (lf 131952670539816) (lf 6644097059) (lf 6644097059)) (lf 8523341855) (lf 122060489179290) (lf 140754200232120)) (node (node (lf 8560118009301034107016) (lf 139652607492186) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377215173) (lf 193520556818464) (lf 3178765))))) (node (node (node (node (node (lf 141841429446674) (lf 3326221) (lf 141841429446674) (lf 141841429446674)) (node (lf 10994520702001000833058) (lf 136354475212896) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026937276964839618) (lf 15101321425)) (node (node (lf 47832447049751) (lf 3522881) (lf 47832447049751) (lf 47832447049751)) (lf 7583703085) (lf 7315529805) (lf 59930564976683)) (node (node (lf 981886983818403986) (lf 3441009) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416639145) (lf 6107586627) (lf 62129856929839)) (node (node (lf 11476983971) (lf 116560447045686) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 14698586317) (lf 25502392428))) (node (node (node (lf 1417373) (lf 3326231) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 138554169589866) (lf 3288703019) (lf 3288703019)) (lf 1477224663142154308) (lf 15772459235)) (node (node (lf 963870386017198226) (lf 3342667) (lf 963870386017198226) (lf 963870386017198226)) (lf 3959840787) (lf 7449747535) (lf 1071986469458690250)) (node (node (lf 12684861589) (lf 3506553) (lf 12684861589) (lf 12684861589)) (lf 94902964506261946789871642) (lf 1540278906820018198) (lf 1144046262788374702)) (node (node (lf 15369281699) (lf 125356808634426) (lf 15369281699) (lf 15369281699)) (lf 4228358193) (lf 1135026967093543068) (lf 1720444884026638398))) (node (node (node (lf 1812127763) (lf 3195173) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 128107668906181) (lf 128108474425541)) (node (node (lf 119307280507017) (lf 3359067) (lf 119307280507017) (lf 119307280507017)) (lf 12013838485) (lf 16040845519) (lf 62129722662989)) (node (node (lf 10805829783) (lf 3506559) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 123709622509721) (lf 141303419314385)) (node (node (lf 100617059360931) (lf 138551887888456) (lf 100617059360931) (lf 100617059360931)) (lf 5033746499) (lf 69825364418639) (lf 141304358904033))) (node (node (node (lf 1243039678521843730) (lf 3359031) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 11879702695) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 50031738740763) (lf 3391845) (lf 50031738740763) (lf 50031738740763)) (lf 105015642841239) (lf 132505178595529) (lf 139104396091621)) (node (node (lf 6509830169) (lf 139648178307096) (lf 6509830169) (lf 6509830169)) (lf 16980091037) (lf 9150593986187843240088) (lf 3080313)) (node (node (lf 128104984289445) (lf 128657222615126) (lf 128104984289445) (lf 128104984289445)) (lf 55531042054213) (lf 140202699612319) (lf 3326211)))) (node (node (node (node (lf 13020446866) (lf 3260687) (lf 13020446866) (lf 13020446866)) (node (lf 129204361732267) (lf 128658162139236) (lf 129204361732267) (lf 129204361732267)) (lf 1468216364308684866) (lf 15101272273)) (node (node (lf 87421443301523) (lf 3293509) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849709) (lf 1679563) (lf 13355938164705535475754)) (node (node (lf 4093878299) (lf 3359091) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 186922681647172) (lf 69826438324271)) (node (node (lf 15235113123) (lf 125356540198966) (lf 15235113123) (lf 15235113123)) (lf 105015911309471) (lf 16980336797) (lf 208915598770236))) (node (node (node (lf 385055) (lf 3490073) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 139654083887216) (lf 3288703013) (lf 3288703013)) (lf 114912455614661) (lf 15772442787)) (node (node (lf 18143619768341) (lf 3342673) (lf 18143619768341) (lf 18143619768341)) (lf 1466531) (lf 6375989319) (lf 1071985919098699946)) (node (node (lf 2214846491) (lf 3375485) (lf 2214846491) (lf 2214846491)) (lf 11584834533905444192282) (lf 122060287959238) (lf 1974385)) (node (node (lf 15369347237) (lf 136351925076026) (lf 15369347237) (lf 15369347237)) (lf 4094107681) (lf 53332690034767) (lf 141304358756543))) (node (node (node (lf 10134659219) (lf 3227943) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 7969930299079227113608) (lf 130307766132933)) (node (node (lf 119309428007061) (lf 3211615) (lf 119309428007061) (lf 119309428007061)) (lf 12684927125) (lf 53331750412361) (lf 68726792429645)) (node (node (lf 12819095707) (lf 102264782405656) (lf 12819095707) (lf 12819095707)) (lf 8389107771) (lf 123709622493385) (lf 9445818464107210014896)) (node (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 123710025195727) (lf 141303956250849))) (node (node (node (lf 10537312403) (lf 3359035) (lf 10537312403) (lf 10537312403)) (lf 12819226795) (lf 120410416439491) (lf 132506789159081)) (node (node (lf 102815008792731) (lf 3539301) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 132506252353737) (lf 139104396091565)) (node (node (lf 123156108132508) (lf 116559507521576) (lf 123156108132508) (lf 123156108132508)) (lf 4228341807) (lf 1558297154224275530) (lf 25233924152)) (node (node (lf 128105521225897) (lf 139652339056726) (lf 128105521225897) (lf 128105521225897)) (lf 117111478853827) (lf 8265145767599913156766) (lf 3482023)))) (node (node (node (node (lf 145140366901257) (lf 3195157) (lf 145140366901257) (lf 145140366901257)) (node (lf 102816082649251) (lf 139653278580836) (lf 102816082649251) (lf 102816082649251)) (lf 118211393167559) (lf 9445746397715736690848)) (node (node (lf 118208171548823) (lf 3227975) (lf 118208171548823) (lf 118208171548823)) (lf 131953275027628) (lf 15906513101) (lf 131407546245347)) (node (node (lf 10478020867438799962132) (lf 3506547) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 16711622809) (lf 186922681532436) (lf 140203907735787)) (node (node (lf 55528357437477) (lf 136351656640566) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 16980385997) (lf 17249050813))) (node (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 119311039013063) (lf 55531981545509)) (node (node (lf 10330428900450345598996) (lf 3473749) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12282388627) (lf 14027448519) (lf 62129722712141)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 999917878962077846) (lf 1657386792661942320)) (node (node (lf 30239321546787) (lf 117661166649416) (lf 30239321546787) (lf 30239321546787)) (lf 1441185969645944864) (lf 69825498701911) (lf 140754602934462))) (node (node (node (lf 12013723795) (lf 3424553) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 8560262142083443753096) (lf 1062977070778040484)) (node (node (lf 7969714099905612644488) (lf 3408225) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366039732372) (lf 62127843418185) (lf 139104396091627)) (node (node (lf 14966841503) (lf 119856968712216) (lf 14966841503) (lf 14966841503)) (lf 8389107741) (lf 119311307448473) (lf 9445818463007429755056)) (node (node (lf 10920724719606218129416) (lf 131955623329876) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 15235375299) (lf 140202833862871) (lf 1157563659344281824))) (node (node (node (lf 14295474325) (lf 3195197) (lf 14295474325) (lf 14295474325)) (lf 16040583343) (lf 981897982156300482) (lf 1080992018976014504)) (node (node (lf 120409073885339) (lf 3342701) (lf 120409073885339) (lf 120409073885339)) (lf 3825655833) (lf 1080987069898653896) (lf 9298240007368016167084)) (node (node (lf 2617548835) (lf 125355600674856) (lf 2617548835) (lf 2617548835)) (lf 4228309023) (lf 14967070923) (lf 136904835801273)) (node (node (lf 8560081976655523119240) (lf 128657491050586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182403) (lf 1843297) (lf 3178761)))) (node (node (node (node (lf 13423018121) (lf 3162391) (lf 13423018121) (lf 13423018121)) (node (lf 837765199746654370) (lf 2064508) (lf 837765199746654370) (lf 837765199746654370)) (lf 117661570236615) (lf 6778806307)) (node (node (lf 118209782145171) (lf 3457353) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 1695823) (lf 131407411962059)) (node (node (lf 1286299) (lf 3408249) (lf 1286299) (lf 1286299)) (lf 33539064487963) (lf 118761551593620) (lf 140203907735727)) (node (node (lf 11342749859) (lf 116560715481146) (lf 11342749859) (lf 11342749859)) (lf 1144019321196298398) (lf 1135030266031145164) (lf 69826438225983))) (node (node (node (lf 1204243) (lf 3522847) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 128106595147913) (lf 1603336999258325028)) (node (node (lf 88520954929301) (lf 3408215) (lf 88520954929301) (lf 88520954929301)) (lf 12416606373) (lf 14966972619) (lf 59930565189677)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 136903762043093) (lf 132507192074449)) (node (node (lf 1324087980348203042) (lf 1638472) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 4765294659) (lf 69825364451415) (lf 141304359002353))) (node (node (node (lf 46730922074131) (lf 3309867) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 58829979607107) (lf 136905372803301)) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835947542) (lf 12396716465226540220488) (lf 130307900350669)) (node (node (lf 53328528793625) (lf 128653061865496) (lf 53328528793625) (lf 53328528793625)) (lf 16980091067) (lf 136904298930329) (lf 203416228479026)) (node (node (lf 128105521160359) (lf 119861129461846) (lf 128105521160359) (lf 128105521160359)) (lf 46734412128323) (lf 122610245099727) (lf 3219847))) (node (node (node (lf 30238650343447) (lf 3408193) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 5436448843) (lf 61030211084387)) (node (node (lf 120409073868947) (lf 3309935) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 5704933395) (lf 9298240007367613317292)) (node (node (lf 6644129827) (lf 138549740404776) (lf 6644129827) (lf 6644129827)) (lf 34638576148527) (lf 15101288661) (lf 136904768684216)) (node (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 1585320401457250336) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ab401a492192421d9a610c5490efd307e26d85fa983b0b7460dc94310d7248c4354c19928e2b342874bad975a1db260bc09901b91fc65e887f11219243e46188df10d91fd63fa890f0ebd2e16004800b0c6122ce5c288b2982b0c0c58fc1670ed617f4490cb1f1241304e1b587a498230d243c548bd8106059c29288bd0fea23542fe4c0f82ce17f2606c31701bd29b627c8a6c98172d5c48e4c098106149258dc5251636230a603c2890e6930161f3850e980713e42874c0189b62ffe2d685fa97fb06143b14bfb8e061e825fcc30f05d92fde5c48aa297eb0c543bd4bf389f214425f8cb890c792fbe3b78a7f0c792fb627c8a489693059c5a44beb8c3618f25f4c4790af92f9e1b98ada97cb1efc3cd4be386061db25f0c6310ec51fce3f9888697bf1c0c5ee47ed926a1fb4474863c97bb16dc3d04bdb89f21444597878e978f292c5e34bd981062f5e14f82de9497292c4744bd586160aac1684bd389b61cca5e8c4db0e712f3e0418bcd86da0b7a5e5c4fd09fe29725e4c61b0d7a0fa431d4bc78d761e225e2c34905a12ae655c882c9787186c5e0c6b30c752efe003884d0fbb24b43ee4bbd82ca1ffe3ff8034977708d411783ba977305841bb83b88ffb1ff40124bb786922ed65be878a97672b9c3b54a4d949a24823edc3e70c751f663ed87d897631aec3c34baf949a22d25d6c927159a14425d5c63b175329344744ba78d6a2e963c38b7d96fa24c25d1c63b11d6143a47fc0350e22204446888fe9743080410285710ade03940748b9f88be116c52e47a786e61e9a5cec3cf091a101a5cdc79b0b3a2c4a598c4ed16612e662478476972f127401685990df92e5624c8400972712642034b918de629aa5c7c6ef14d52e362be853900aa163c08044378a6610dc29c4a6b8b1e29aa2aec55d0c2d2e2e2a08534971329fc3b34b8784d61d325c2c7eb11ae17f25c1c1c305d92e062898b7f91662df63f58b7b923e1d9a5bccb0f0ecd227e485889e96ef175420b853696eb1ac432a4b738c1a03725b8c5ad0bf92dbe563891e96db09240164b6b86f21e8a5b4c3170ef92d9e18b877a96cb1fd445e852296c71e1c5b0cabd125d2d7e2a6877e96bb1c5c5454b5b8b6e2d661bc87a49183248c4604b57927e22f25aac28903ad2d4e0d686630cad21de496887691a70d9c1b288d296a3189c3b14b4f80e203fc02d4b4d835a198c31386d50cad2c662528b189697147416b48d38dda00b2409c8d30fd300d43f488129693136c3004b478a0216b42b84b458ec21aa25a1c0ff0af92c865908516968322cc49988d6967f0c2c3bf4b3d879a106a59dc0ff068d2ce6374802c90af248c42b4b37957a239259ac15704e60e82565cacb15452cce1fe865496631ba43ab4b138dda2c4a597ca4b11692cb6159839106812cae2db87a496531e8c52cca5912792c9e3d08b25957a235256bc7b515ae1eda591c27300792c8645a8603163f1fb446c48b991721e2c3f88938963b0c2c3be4b1b8fe2249c3b54b19894e1e8258bcad10f412c562e685329137226c473c93311cd2c4e377802c905f237c4174b118cd61de2433c867127e21f2587c7ed124120ce4958832961b22043f689210ed12c2e3388ac49613055c1d14b078f4a12cc3d14b058bd200f241ac92d10692c0e3b58b01957e1e9257fc52309621e8257ec7f5127a1e9257dc35f06812be649e87f512061cd257bc3ff00592bd6155830b05d52bce1a7878a90b31fbc42c4af18bbe2bbe239857c95db1bcc0164aeb8eda2ba63c58ae7923e2b96499893095c71fac498878a95c314fc3bf4adf8a7e1df2429c85312792b762a4877895b716c43d24ad98b5614ca56bc5eb15ab1c7c01e4ad391661fac48f876a95a32afc3b54acf85560c1c1764acd8fe222e2565c51311d723ac48588b69593226c563c93311652b1618a877e958706b40fa4ac18ede1e8c55fc91d157b24fc49e4abb92422ae64918906956f1d841684ab58bc214e2427c91b109d21be3fa886e95671b743cd4ab18aaa1de2557c8c11246250a556c80d112f246c44b4aab8a7a14d2554c2ab06160bb2553c7cf0ef1217641c88fd10b92a9624c802c95470f9c31f4aa18f8a157c3be4a9f89f61d7a54ec53f0a652a6e32c865709361bac0164a998cb2195c24d8400952f13145464a95843a1aba549c61b0d661a3a548c61b0d761a32547c92f11e324fc4784a8d84ee00f2545c7c30f65214e49f8852951308341a14a87872a2a161c9803c950718ac3b14a818e3a1efc3d94a7f91ce24cc48f4a7d80ba144253dc3950bd61eea53cc63b14ef1fbc4754a7581060b7a536c5250a2229b445e4a738bce29c62f2803c94df1fac459851094db1fd44584a6b8b1a00b2534c2b914cf0aec00744918d521abc1268491005929963de87b694c71c8c405c72100791ffe40587df804a1f7c3ff47d98fb2001a530c62d08ea1ab252fc62f001d297600380250fb224ac3fe4a5b927e219a52bc03509ba295c4044a598fea24743b34a57925622a2371c6e50dc600b252ac3830f45294e1f389ba8827104c23783d894a3001c01a87dd125a202a527c80b006929363c38a4b8fda24d2524c75f0ed2243c49f891c948f0f441e786a6948b026429a4a4380ea147a520c2f90ed528fe0d68658947b28e417c81ad14770c044b44a3985e60b4251bc11b0059) (ReplayFast.packedGroup 6 0x113a69bc155015534d61578763030a0b42699c2d305b20abc0d84d319a6225a417b894a9a630bfc17a894c9a5f1ad43628a0e9a5b255c041898a9a5700340c684770d5d348e2d2893f8252147a48cc587123124ce04f82ea925b08ec354492b80ea0362491c3cf07e6246a48bc0090562245a48dc6a7119a1bfa48cc5770b162334016491780e2245616a82d3049206c2489c36d05ea0eca488c2b5056e003a47ec62707ee238e23a83d891bf1554468c6650efd233635382410d5d23260b382ff0775231e2ff89090e7121ee1328d22804b21ec012400790f6001a413c87b104d207643d881c806b234401a47e591a21f92401c8fd10051f9e47e87e68fc723f43f148a591fa2292407c91b101d1f8648d87e09093246c42448239236208a40cc91b10311fee48d87fa914324b4450485b925a216a423c92d108d205e4968816903f24ac40f483b924620ea461c9331221045e4998116911324cc4644871926621c2403c93f100d21d649f88c6828722240a14865911221d2418c8891061218e46f88cc907f237c461475f92321d7a41ec9170ebd20ee489875e902324543af462591c61892154c8650551203e43182a8828720fc0a14807907a050a08bc83b022d00d640880349007203c01a4025900e0092400c80100491f9e4018024800f1f9c00347e58fca001a3f1c7e3000d1f863f080069a5312740164a958c5e2a523f6c6c50fd930ae02c8c2a99e30c646784afb855a2bea693c665184132662468c989a4b199c3bf4d2384760a5a690c93d0f45347e3a784bb0ead347623984c892172c9430048f5921623d2624cc490ed523ce49988f29a37083413c4d1987f6197268bc1510681345628089ca9a271c6c38c803c9a231b6436d802c9a1f1b8c3cd4d0d842a0cfa404c8090069342e12082209a13126432d4d078bae1eda682c26304c20b72681c38b1a0316f43d24805804a23444024cff8eb218ea67ec6b50f1133ee3a784970ea933e613d81fc9213242448588da99ef2d8462647dd8fba001a447c8d1111d2d165a2833e84ab095c12a82dc99eb086c19f4cf38eba3022446c8ab125a2232678c6710ac21e0a677c6710ef533b635989d4831306240c3833e99d7020c4a94931926624c43c44ce9828e02aa673c5610efd339611e833e8f0319c42a4878099c7087419f4ce1882a14d266fc3f10ca9337620a852e99b717843dd4cd98cce1dea66bc67118413356338877e99a711c41ec4cd18a022732667c7350f122b944824ccd87f6195259cc347067e047424846f78dd62ce237ac6f500561bda449c92b1125332e14f83830655332601480270df1331e247802c873f054c0ab8a9c873b0e7c01b839c998b24d446c8c850f15330e2e487a49883310452a4cc18b3a166c0164cbf8b2e16640164cbd8b62305265cc311013232e465dc0dd087e14d265cc12102de052c2994cb582ae0e82657c2d505a2049c03c4ca5869e26aa651c49709e12e8e14f8ad786da0b7253cc66d17e90af665a87c315ae0af4134871f0f861ecc2eb8cb51962329465187530dae1ac46578a79193627d44df8b1306ce2e6c4e983e709f62e8a488c9110ebd2b2621285fa857b32d415e803c94f3197c506489b992a10a61f389be857b1f0c2f587b302a62a745ae8cb5195e32c429985390a9a102c59e841b07aa1d8c14e889b17ca0b0c15e8cab0ef619b450689d313ea26fc4ae897909f60f9c009850f159210a244dc6b10dce1cec3bd8315141a326c53c89d3137e25741f380130c76226c2144caf996a1f0c2f087b70f662d7438f803d029e054c2be85390b1a32ba65bc71f07261ed265ac5e9150132ce2f58b04980b13ec6024cb18a922c42657c3d308f132b61f38c949957197c32e4ca987321eda653c11d005932963a787550dda13c254fc397007929e664d896d12e625bc1f38a79153d328e24a84f0993f00f45438c9e994300f41cc8c9f8bd61eda64ec1530a71326e30d8a18901324ac4044a7994f2245264cc3cf08f1325e3eb87b2904b00d4044880f11fa209264ac50f11d618fa649c7bd0f6532463e18778991f1ac43c34c8d85121ce2645c6c507ce32263c38b2f0a1d22d649188b48fdb1fb43c348e9924623a2416c9231059321e352857c913b248c44e4c85822617f2560c37905f22b02641c00b00aa2fa2640c059020131fe155876298fb1b143c34c7b85661d8a63cc36b0f4531de26d8c7582ce180a639cabf0f4131c61af839a98df31844414887910e222447085fc98db1b145d24bb397662bca635c7010f4531a61568b5098cf19243b14c6585ce1d8a631c73718c3242c4844c5f89b6109a5b7c76716de143a62ec7c10c2d316e158876298b319845994c258b62309262bc3730f45315604182f718120de448782de98a70b7c52d88b0901b203401a4c518dce2f92627cb250bf9237646f88dc989b1ad43c34c4b801603fc5f44c4995ce1e42623c6c50c7531163b386b114991fae3f589310f0d310e3b486c514993106399893d927a24fc4814c3f855a0d0261ecb610f1530ee3c38c3996c21e8261bca4d0ed130d62fe878b18672b9446b4c3186220372490c921183d1fbe48487ef11b617ea3f8c7f111b930be03882d6971702645c543a9875217f2616c075063530ae5c2876298531a841a34c278a9a2da2612ca590f41308e39586a6955b)) (q (ReplayFast.packedGroup 6 0x3a7460f4f0b829e15f2784c3e907c62972783c7f5125d3c160a5816e9a53092c69447918da20d543c84f038dc21b7c0164f01862e3bfe03a82d29dfb00a401386fc9df70d2416b4ef986ca0d9c0164aa58f360d941b38aa496db1e6c32b812b16d93bde1e684209deb1c043a74ef3823e0d12778c341047e0d1a777cabb0ed1342e61f834504de342a776c1ad0cad3bae30d87030c76301c774c8e712093b9e1ab816307753b963d3893d180d3b8e1c8833e87d712041f54811902218ea770c39901493b7e18582e89dbb053405142e185be097c1704edb8a3e04ac57b4d618ec2358276ac66107fa3b5432e4ed98b2a16440164ed78a6a130c59e4ed58b2a1bda769c5c30f413b462df89e29d9f116c3ff4ecd89f615c275aceb5126d2c6e27c8b1a8d0721cc4a18682918b02ec41888c48d070ca434187a29d9724bc43a856e96cb1da427c8b649d9338b44a14ec7959a20f2762c28107653b0e2c88ec188660f3420148139026172a75fc62114a13af62cc8d0e9d771acc50c4eb997f6286275bc5d90baa00f2408ca7710213ad66308732870b0e14759c70b0f452bb62cc86f18de22bb2758c3e717853abe48287329d5b1c0c3d14eab804a22ba312c0070c493aa61f2850e9d4f36cc3d24ea585fe392a751c6cb0f0d3a861a9878a9cb30ad472c4e9f850a1ce21a8c3510d9a1e2274ecc330f0d3a6e36187889d330bfc74bc16707713a5614f82df1c0a13fc0208bac9d27152c6ec4e91879e12342014e4186e63902747c7fb10013a2e3f988e09a13189c6848e8a9d1b136424487329c07064c7014e8b8c4e196c32b873d0cc2291c2004e8989f6143a743c6210fc13a160b285fc9d0701040454e818ac2234273fcae510d139f632b865b0cca100273dc3fd0a3d39e628185229cef13e42914e7581360baa618c0990a9a30c2739c4db0e6d39c643a88d49cdf12dc27a4e6d8daa1952735c4d90bf539a615b87629ccf296450e44d789ae1adc3994e65856a398e31787629cc30ad45414e5f81ca15c272ec15100b5396e23a800e9cb3071c1744e5790e221fa72ac58913e9394e2c48a1e9ca30f4c25e841a9c9f1b7432d4e4d83fe1aa2116c3510f1208b41944e3b9c76332a6d5c29f1b55392e1b98e429c931e941c283870f161e1c2fd8e0106a2121c3ff4e4794c2003a722c48b09e1390e1a78e4182ce0ed271fc12501bd38f65b087a49c7704dc02380ec9c7337f449c4d538cfa354a71bca4b0f11141602085050a4938d6313865a9c67133c5274e318a7e15644aa4e2f926a38b6587876b143938ae48887629c53141402385249c4f1a241044e258a9a376257fc5c715fd38062dd8e009c47018c05e4e2197221e6a030c809149e13f45d6850f07d20f8c3fe80610fb9387e4048a4f1c3e13f45d64e1f80c6017c3fe83df0fb9387630f861d0fb9386e2db8df689fb13f427f87dc9c33189c32b4e17901220343f083df0ff938560c3821e95b321a44a082df0f4a01ec56c4dff8ac237fa709c4f913dd38461b6899a9c1f202414187fc9c1b29643d24e0b87ce143c3ac8aa29c13096413081d29c0f0f1446143df89fa0f7c2874e0585be3414411808a9c070f6c32d4e01963217ea42ec0ed10ba08226ffc6650ef137f646e85fc9bf7152422b4df98c5e084c3544df789f214926fac85b149d37ce31386e10cb537c6009842c9b47186c3878da29bdf1c3c3d14ded8eb2143431f4deb89fa13fc3ec4de989f6274a6f3c5ab00f62a726f2c5090fc1378e1b98b0386022c0a6f0c79b0b3a1b8a6efc769157e352a6eec53f0ef1376e2a08dd9813214ca6ebc5b113e9375631085071185374e26a85fa9ba30a241d94dcf81320baa0dfc1d703aa05dc0df4dcd851223226e5c9f51b9316c45004dc19b8233026e3c5090a0e039c5284dc585121cda6e1ca2309b627026e0c6f30c4e1e6c124823f0cb61aa435683f709822e626dfc65f1b5e136c50d4dbd9682143a5b2cb65123936ee46e85fa9b731a9c3cd848f1b6f04ac2d04db5955e1e826d9c7f3129136c626787fe9b5f19944df4dad903220da6d5c38305bd36a61fb83d89b4f1ae43ef4da591862dea6d1c63d149e1af43ef4da18ec20baa6cfc0af0bf936762ac8d9b86221df26ccc0e914b9365e3ee88210111365640c88009b2715843be4d9187da001c4484d8f80ca224c40a4d8d90ea23c45d0868e9b1704c4023810b01d536261f1840e9b0b187c6c244a989520fb444588939126103a411c8231019361e6a588c312813616254840f000e22626c1c3e90a1d36063f088a29aff16b44d04d7d949e205c0324d7b8a0214926bbcd771af227c42df89e09af316c42db89de9aef282c4f785ad13f935d614f82dc9ae7083c3554d718a3e0f3429a4d6f801e0f5429a4d6d86da0d3c1d94b39843a2ce26b5c4d909a61ffa6b4c9930d76263a6b3c21d1a221aa26b2cd110d4d358e01d84bf1ac31abc466821e9abf05540544d5d82ce17fa6adc4c3084135466a88d5986e61e926aacd551aaf28a435d8a169aab28a46a78a169aa7326c35d863a9aa32d644c14d4f8c3618ea697cd2f14461aec5084d4d8c4e24626a5c3830f4935264d48991053e0e0c1944d47806e1caa6a2c4c70e56350e01b85f49a8318bc2f8c2af0ec517b62f880390bd934fe39e87430d4d34f631687629a7705540524d3987de) (q (ReplayFast.packedGroup 6 0x41b450d503384d207ea809c153152d402600d81fc9ff709d401e4eeb814214ca58fc6b31dd524ce1808b1e88cb18b4232472785ee40ca392c2b71265168e392803b0e4d167e2cf80290b45342636a8d0888cb1194804492387a2248a695c7611a55361630d8ffa87970f2c6c24d63898e358a7fbc62f1fed0fae1e083ea9dc70acc7714da98c5236a270ac26d1c29192e32590129f63060c7d84edd80aa3b72856c453096e115a7cbc0551f2d42ae1888e80a1530f6c32e50a7870635d2852c09f1f39428e02e82d2a14300240d38caea13f29646ac5017a02e251a84ec2b90ec52ef60b08bbca1371e2c2fe8239213304cc2674f739ee61cca84bc01305fe075a84ac2b307220ba2849c2ab01320c241765091855632bc81780091f39423e1a78f0ea11b01d4845c31305a942262d6856ea10f0acc5a84c8b89f2322a842c5610ced420e6308c8ca1030d3c81d8f751e1d41fe0c181b090f321e41ac507d80ba0b6283dc21d0d5141e603a82d699ff2b1c4738cfea0ef070c174507586da2f5a839c67108ad41c63628cff99fe143a837c8890add41b61f38baa9203187c0bb863c8e2b240438a506b8c361acc5f8506983262fc2833cc3d0f45419600982ff02ce0a2426d860111b2236c42b889d18c2075c6f8863917a1418e1f48b6e846708cc11c83ba8517121c301423184620a2a830c5bd20bf0df43d24edf85563b7a82ec1810361416e1808768a0b31b243fe4d218e063484603505784fa202282acb6320a716c45ac4f6591823d92491c3f7124541463d2813d0a49413e1ab878aa09b01745d6504b86221dfa7e2c2811f89412627c8b6ea08f3c841f6504580f62bd2821c3550d9a312257fcb57157a2bfa820c1a705ad2d5600982ff16a940fe4a18941116a2b94287903d8f0e2dd61ed8b74a0770d3c3c4503986aa0eca81bc2ad05ad40d625284b30e6540ce1bc8a74a0630a241dd502f85aa013c657502d87aa106a815c3d5084140a611983b283bf0bc40ef82eaa04f1d9c53f863ea04b03fc1a24b7f96fe1442811c6bb0c793aae75584de97571b145d54c898d6a3222810c5f30a65407e0b38c4ea03b0f44203501b839a07da80ccae518993ba626d83e70e663ba431d501791ba307a80ac3d10805404e1e88fc0a023230c4348a74a01f015c3b141b584fe06d40ea42a98fc60aa2806c0df01ba013c055500b88420f541e986a6a0131b7c1fa86a7098a0f62803c2ad055640161a78982a00719b4800c30f0ef53ffe1af8ffd855a0cfa7fdc6b30d193e767ce82ec9ff304a45ca8e57801601e2489c36d053e244c72b83289fef08743564fef85aa0b440938fee9feb0ab41688ff386b60d740164ff1855e18ac16a82d10cae1964093849b1fdf093401649018fd224027f6c3930e461eea7f5c315062e00727f4c5651fcf00742284fe58c56196a7f1c49d025600b26f2c5071bc93f861568efe9fbf22242b78ecd0f4a12b409c8043021a098c401880d149e20e43f08e1d01d60a944614fdd8b3232fc5898fdb86c21e6a7ecc83901d5133e6e985fb0bfa133c08987fe9faf18a4315800e9fab05540514fd3855e0ac40074fd1804a23dc3694fcf8ed229fc5e14fcd80e201dc08148a588c6229441c4fa589b23e927e5c7b71a760bc27e4c9e505be020c4ae4fc7888e2e527e2c2870ffd39e61df8e789f8704ac08f83429f83126c2014fbf8b7e1e827dec61b1b493eee2ab80d69f73123423b4fb7848a0a5a7dac3031e313ece1b28cc09f6308f410f4faf87ce2dba7d6c70510193eae2df8c729f53047c0814fa785a60b5c18a81b09f4b16dc2fd44af8a4e12bc2924fa3832e065452e4fa1810602da7cfc66b1f293e767bc82ea9f3702841754f998cda2a9a7cbc14d01493e562ad87789f2714042d685229f2302047c8414381ce0dc40a14f918b8237da7c7c0a105e13d760e482751eb93e3627d8b6e9f1714042df85249f131c043544f8787221ed27c2c37d0ffd3e0e2df87a49f031efc3db4f7f8a0216b42924f7d898e1a9a09ac7210bca1eea099c133026a1e927bdc7bb0e7a1eda7bcc27303913dde1d987891eeb2b9443f4f7396f2241a727c6271c9d3dc615184ff11853dbe30184a509bd3db63588c489ed7020c6fb4f6986be0b5a7b3c3e30a1d3bee77d83b49ecb250c5ad4e73851239ca5dfcbbf03793d8e11783b29ec31c5c3eb4f5f8a82147a747c21b068d005674780149ebb09b43544f5b84ee0e8a7acc21b07260d1a7abc22106893d563d28b0710252b9e5738a409ea716b46044f518e1a20221c5c38b05be04fc3d24f4f8d9e1e1a7a6c04301d53d2e13682209e930e2c7a3c07f05bd302e60585269e8b16c43d2857106d603841a048798fce21e27a1c3c108c1292630d8a489e83021c2924d018a7214f420d4387870e340279fc4fb0a213cf61dc811307653cee3e087b29e7312146014f379e6a0ed40888bf29e6b04545f94f338a9614ca798c7090b761e82797c7010f513cb61408d050e693cae2e887b69e532df43c44389871234143d14f2784361aa2792c37905b93c8e2808a489e432b943c38f1f958e230c31a850e9e3b055c0a883429e3701ec0ad80d49e33059c1da8881161e2f8a78bcdeb108a066278ac61d0c3e1f62789c3190ef93c4631986769e1f0a244894f0d81be036c0a3816e9cdf114c73784569d3b) (ReplayFast.packedGroup 6 0xa7c3f9898d12d245fc4a652418236040291fca15145a2f0c513523d93ae13e44f4523b934213e44cf5239888e48de219852ea46b16ac912522b91d248aa912d225245948ce5128a131aa628c2918cabd245f48743d2522d946628d43b38a7f1aa948ae31f8a0ca45328cc5b789dca44f2c3c904522596024822911ca33204e285a90ac3a913c93ae675c8a1ea2fb0c548be4eb9a42e34bc50d8a21242a3ae2910c31505a1487e90e8a20a417482c4f1521d940216dc4f2521b945e27a42db8a04a433288450089e512f228644ae8bdf1b6645fa58fca1b141a25e458f8a18966f28b451a89ed144e285450486b30c762cdc5ef52179936283290ac943242723a4908c63b1419483e5158a2519122762906c9eb0b6e281a905c5b713fd48263b38a1ca40f0b4416b831300f1481630d9026a407278c4f48bc313cd48062208493080147fe2f1803ca3fb00b42368d64a3f70ab435486d91a22440e7f99102a3f3054c0a68346a3ef053402a80aaa3eb037c692802087030aec1a3437f86fe0e0452744c38a6a14cc261902c82bf057c2fe813f017547ce1b286ef0f353da61568f68a3e33f4c16b51ef8ea61d34132823b0cc60a528f6cc030a1e13ec4ef51eb806e00e4394455d89de15728f4c663228d479e5be8af2a3cb0a9c3fa51e39fa61d8a894c4db225147863b082d48343068454c51df86020a246cc4b7598c2227c3998b75084d477677780750932330477c91db83520b6200ac16502ce0052777c0751ebd36667778bd081cb03946cc51d9860237428ebcb9d08a147563df88d2a3a7024c02d51d182a20acc1a38d17047e08828e7c0fd0079473641980eaa39714f488051c9838a0bc28e3c399007947160e282eea387176c79d4b05a36e17ac5824f51807a10647a851c18732026c1784b05960a46da7c7c3991f1d46fe46e8600a37b09a43a948b3916614428ddc4c702ae2a328dccf630506075a711c1631c4546de04f8538a36b1d543a68247052921264248800a36711d488d51b1869e1ad4667c289199d0236020808ca35f0d346b551ad8fae1eda586cb0d22fd46ae0d68978a3530d3c7218ae310fd45e638f9178a34f00f41cb8ffb0f7546960fd81f904860a5a8d1c2ab060e42ea8d0ccaf233f01e401381b0a33b20c449d519b834e0b528ccc39705d1465e010856301b546560d78fef0cb53d466598538964f0e443dd45ff964e17fa605c70f1ea11e6627c8c0b0ecd0ebe3cc82d300e62c4a1d4c5b7232a1e2c1d7876b123a249c55e88dd07522caa1d7c5b7074a0ebc6278b2aa32b16dc49a892f12722c3c55e88dd0ed62cac1d685fca3271d243a1824ea32313ec5d6508596ce42145b4518f86220c3c00e518d8a7e14ba686c3611a19462e3388555061e1dfa8c4c30705563fba8c3c30305f225328c2c30312bd2e6e0e1800e91a72e6c4699180a30715543358c90a3033ecc3cd4dbd87ce36f45ff517f85123a628bec19f05a145ee60f89b6a2f31c7401e4219843200f28bbc5ef0f7545d61b282d6a2e7177401e51718e1e1ffa8b7c345029e040a421c84302d145b61b183610059351e01c8d46a2d70d84660516985a230b416b4fdd8f9a3f728b3c7a3160e23fa814c23920513d8e11a8f62a2cb0bd415081b71e49458e081802d029e0d84108833ea2c3131c01e515f867644528aec345067e3ea60a78fa8982f0c3460b515b8dae1aaa8acc92f157a24d45878a411ab2266a8abc58b0b0e00b28aac30922a701d489f40e39002038c40650238c36408a8a8cef90f36453e12582d6a29b179c01e514b8b561eda8a4c7b51ff60bc28a3c1ad1dda196424d8feea28b0de451751438a5a357a29bc617092a13ca21cc5d71a0e1ecc13b839b219e052429b84390c2d45062eb8d070f660e5454b852e99631f3c658513f9dfe0b5489ec249227704ac1b45139849a092c16c51379c9644d67ba903aa26717ec7428eaaa26318a400750fba1f62902897c6e30d5144b629785390a96028a895c36114d544a635a8eb51899449e26091258afa2ad4891c11f218d4486299911f809e028a88ec393067e09c43dd4d1782ae345a88dc6ad0d4e09c410f51178d4e445c35551198e2e359435587b5222f18bc88ac26f043d444e2c6858f22233be4687510f82520b4a694c3fd0caa196449f8d289cbb1d840aa8e5ca21b12f41e98476a21700342388220a21316140165107813e0bc2882c00b0149431e0a690c6a20703dc1a25101882e14ba87fc399153d43f61aa8287076543ee48f90f995ca2bca7a6c5750ade04ec7a650f78e3a1eca87ac28f0ea543ce04e800ea1e3054c02d41ed83da0072877c4b51c8943b6047800ea1d71e1c5b08b58a1d31d3c873c23b052943962a48e50a1c7315c5b0903aa1c3151429750df98722ec286ec5cf0079436e81d90d996c2356286bcabd10ea1e943d0856f04c612b447f50d5879a2e4a783c29f1e0d434e2478478a1a313e4783cf070f0d433e0a9839aa19b15f408f8100a197009c2d450c9935a1b144d350c780aa0402809c7b720261eca862c2f706da390a861c9bf18bf0f9c62f50c1a17e15f408f84950b5142fe25a848b09e942f65ce857d023e12642d450bb838a0ba20b8c16f02e2048400d80daa16b0e5c85a50b98bd242de39087b2a16b1c8c3da50b384ee1ca2858c45308aa124c20350af937e)))) (q (q (ReplayFast.packedGroup 6 0xb441848078a577276c82489eca55f304450f52ab825204ac16b52a9860e4a1292ec2770f6510160558647080a38ac2c592a5073600ec64c857d18b60402202c0ab0ca6191c2025253933e48ec5b7522d899200f2911c2ab05ad101624c840514d638ac952839b04de09a4716cef9049d2b4e5698c02961b0c0c5864405893239f42028e2b254a49042be928b1931101624c84050b0a00b471592a5143e0e6c952803b04de09a464c824f0afa0d2408080591c5a0bcc16a4e2d9c5e1e2a3a4c3092509101624c85a90252047c09582d7055e0ac4943857c815702ac20285772532055c1d0815714e110163a480ab09323b041ed92a9088e112c22192ab0afe14742c4915707de38b4957839d245a10149118d1d1bf200f49229299001e494c964522d807200dc916872b1bf11016202922384ee0e82202c36b1a3a37e492e8b2304d2491494c800f0c321d842bd867500b60b940f981932446496c20252af8b1215fc335839d25763994916c153029e003c15b805a9c5b02ac95492ab07de110c24c8ec11c5a4abc9638671258a48b2965cc5b001d48b68ab8df90f661dcc91652c98ec215ec02d52c78b1215fc3eb87b3258b09dc1cd814f0afa4b0e34f92c198b64afe6a0800ea567016c00752af87320e5c405925d9a3a00f2716c0ab2552110c225844709323b041ed8717148e101c28e858922ae34746fc8717151619bc87f8e2d0736433c0a480d7063648b648b800e9c5b19bc92286190ec218bc007891705e638b449a8a1f0f160d2416b8193244a18fc53b89250ed22bcc4d7522595e6269a3a4c0ab0e92055c2bb85df253200f23a4c4991d821d24223852e8e9312642048e910b16146493140ab815615fc3a4922d02ae4acc912922d02ae1d2405585890a3215fc24c8ec10bbe14d401e92af24ba0e72957c4991d8202ac28c92250a6a1d243359015255d489691685ab0e9202ac2c49224a5770e843e891bd84ee46f2916c7490156162428c857f245a4aa433592baa57b068c00752bb873a4ad63e98b1ca553126474892a9080548b63a484991d8202ac28c852f07b616242bf836b2459498e29890c70af91d2605585890a3215fc24c83db0e92055c3d787b10bca49ac90b9263007a1df490b8269072e1d4c95a83ef25730c5433b52b587b6100c3388a1f2543492c3c39261126a21fc474863b134e263c508908f12ed498e2f287b10f5e055c01e82690ea6498a3a4c749251b002c1e792a68e9302ac95291570b12146428e858b0afe12641ed8403089610cc29792a1256a1d241cd816f251a24443b18631170a062c0528aa8a56f485c931d26308091d261b5839b02de38ac9468749192e13047dacb85254d1d2638e86310f66063c0c28749049e0d247da8a13135e289451892658d76499453b8d529f6b1d9c48f8ae50f1628247da8964a56b00f4952c039029e32642be52a18156162c01d8037193215f46158100880b284c5188bab145502ae24c8b9d080a2e4c80e84090016111c95080ab254a15f2959c5f5256300ec1d052af8ec60b9c1ce52a5a54a055c1d08583073a055c01d85f50ec60b9c29a52a58f5e3be43cd526793a248d68248a129c7b23b453b8acd124a23be3b389d9180627aa055c4990812112c223901d172649645ce836b07b602ac955815711de00f491a85cf0bbe19ac59bd267166d23be9528a1f04d209dc01d81570b560dac47785f50c121d4c92587871c7a2e22477c26904ee17344778d2f255b1f443a952ab973a2e4c954c00b254f4a842be52a58cd64a8e50f9267a49623be90b88ee9783276c4f69049146123be3c39213126902ae00592a106d615f40ab87af0f6217842f285d1007a43fc2d48269015604a409292170ea6035c9258bc10ce2499c4d88a15145a276c4f684f911dd2f06925920f2492247c4738ae50f0e2f02950c11f029e040294fc3370ec54a767f982d69ac7055c6b1803ca537405488d529984ee35cc88b4c2f856230ba948d23d09f24a4294bca210f4a250494acae50f16287a949c5390a5e153476e448d891a0f3c200527b8a6649ec29752918d6a279a947d23b134230244a7528d81ae0b9406f528b80760e6a944c1a9244148961b583db24494a1e1e7800ea50b0aac16a5283a506003a93ec53b24f94a0e0278f9ca503013c007527f8bbe00f2916d22d24b6287293ec5330a5e00f493dc09f0832003a93cc071001d49de21983ef155649d604f800ea4e7269c50b897713fe256c927d24f1ab149c602a80a4a4df26ac4d389af1f9e26b2936c31305a549ae221849309e1490e07f800ea467490c6aa87a512862c3c3b49232966f2854513861b166d49a650b89dd1452272451a8a2f0c3641b25c4ca331712285c5148bc3145d49060289240a4cf1d8c14e8a0d0c76204453b923b24cb24dc81d52638ece247c930c8e724c1483e4ec8a3113d613e4907526195ca2f046978786978328545138bc11459497e6978788a4bb00dc01d92530a5217d26abca351aae3554525903aa4b729649174d559aaa28d292cc4430926102292bc02900560da2202c433079a101292ac7731a69494e17292518fa61df2927cdb31d4948ae9158942a49734bc9258a14a49b0e5401e524b944e1acc5165249a30e1da2923cb1f1441491613b826f0d51490e4728a77157a24943d28769146523be31d881111de) (q (ReplayFast.packedGroup 6 0x4b349894d69926a24bc4748abd26c635a29d1ca2113524c3c62b894310d636ac4c853a1a62e2882963c9d309f2279273ed2c703be1ef42c4879b09322e4c53582490c8e39f2963c1df01564b1c96693a10f863dec56ac7b50bce179456a53a1a63e287c33889a90a3a4e7c50d8a0d12f226443629080a73f0aac18592850ec6061448a539d9a8249e29cdc9a925930db44c852c7a58e2e4a64ac4f919294b1e0ef866517293cae16b82d1062e01e26b1c7c51e55077e0ef92c70b122e5433092c9258e16241ed8d63143a16249ccc9e52092274a86cd0d915e54b1e9638a1ca72b2bcc5b08c56a58f077c32992c7172a14749ca52c78ca60f6c1fe939909324b1c91c5399a5764e5e8f39252a72b287c3b3891f15ca30448f85393a5da336c262841aa7234e2c50f538f943e4e365be938b8f161e1c65286b527132bcc4d6538786922ed450f4ec9932225e46a882fd1d914e164d58a27140625ec752895ea7070aac6e79090a6e728d44ee8767123e2b1c572851726e61e2a9c0c37313394b3e904891f158e4b3a9bfc9e7180627529bec767123a2af49bdd3170f494de635a8734a6ef247455e932798ae4c9c3d1537585e60b629b9c34900ba0b5a9b8cb1714394dbe9878767123a4db655e936ba62e1e8a9b4c055001d4d9e98b8e119c2226ca9b2cabd1aa148a67099228a6c729544d4520da41a28ca709ce1313b94d861808ad0a5b7315c96d89a49efb11cc7be525ba62e496a9afc2ab060e0b429aec6470ec54d6e1448912a6b327949abcc0912b94d564a98dcd12dd4d4e818897884130cb4195825b04114d4699f802ca69f1edc3da872314e54d36391803c909321240cc533186da2652961c36d130d4ade4c8928f853e230a0efd31503bd48ce48e92489e334a3c4c14e67863624525c4cb8908874c3c73341dfa626077a219c6a704e21ab20efd2b7246602ac9988f190b56110c50e8433006e055496e87610ece077c9614433a4664adc78c8443172610cc6a285f5007611cc35386ab0ec218bc7d8821f047e2d2a219d233256e4cc43398f19088610cc50e52c3923a49de55e8c479aa22882219c5df007a111c2198b9307f216ac1ed92c322ae15dc2bc820f265e35cc356800f24ee1c0430c876100b6024c8c38769162e247c4738c46a587177c961934d00e206a401e800f055e4d1e1079347001d4d3603b802ca58718bc9614443a4664adc3398f190866110c68e8b930bce455c9a5c577007a4d263918d72a68f07040c85345a54e003a78cd331143a42f428e91571fa606a49548f18a68706740c853419362315c51a4f1983520b5c16a834905e60c4c924891f15ca1e2c4d88a09133225941b68f18a67f1c8c10786a8a67b03ec007533b8d8a286a938c03d038a0ba4178830d24e14ade91983db256d4ce60d482d099d333a450e533785a607a416b533589823262999c23f05ad43762e990dca66319d4919d31524654c9e1bc8982a64b3b2462b52c3a50214d2953c62f04321aa2919d327246612645c9851d22ae4c4c2018443254e4c94961932f001e03ec2be81550562016a997c62f04261ab2992c7d10ea608ec12182450d521d8416b52a78fa2344c3a9823b051e4a9a078c0f101f64c92996c20f00794c96992802c94bf14d43b1809f14bd4c9e91984991d82100c2218d1d0e2e2e4c8ab9327265702ac7bd53298e2e3dec993c5e70aee35cc01e53259bf2003a029c053001d48ce98a932299d348cc3b493192642247c4738ce89ccf399c3d04ce99aa6287a06dc0df122e33a406d4d55942e28a451a8d5514962ec26b4c98f132635a46a7532387b628743b3891f11ce287c98d8a18a6430dcc4d3531f8932100a98ed21d1aa14c6e6a98a0ca6330dcc4d5531786e626a298ac58917254c4e2bf8b92a62348943c58bb119494b46968930f94361c0c50c52d18f462514630873714354b3e96889d2815702ac96783d108094c362e784c8a6170e3c984c38d00792d0e5a1800ea4ff49fc8c653078cbe19ac201530584de09a41274f57871a0acc7ab52678afa047c2d4516187a20f3c3569245148e0cec2be815722c1480e71e920313a2275c5e189d4a40738f49019267209228945e18a2aa46b274491a89e2a6070e4c53853018352093a97fc2150d59311e50b8a2f188e28d297cc3a3254b055c95251718d8245c2967c499259e147497c80aaa5fb1d8431792b2a5f700f468984730d554be68ab92ef855a3fcc94e823d03464bba97bc5e125da2a5c3d952f58c8e4bce5348762a5e300f468ec5e50e423472977d24306894a9e95386aaa5db1784297529d855a4a72975c64708094ba692282150d521ab4973c4730e554b967fb800ea5c7054c01e52e193261ad44ca52df94d60d8471052cf9726191c20280aa9f8f08440074d638bc23f1a202c2ad0ec502ae0558647080a4914967800d1ac648da96ec5770d4e131c39552db97ba268296cc2d105b24b5e1588078a54f11cc01e5237801611d49534fc7972a3f1c91b44058156191c2028c7f0739405e80b87a4880b02ac96783f7080a055c1ed85e10ba21ebc2f2803d24d646f455292d593a6287c4f28c03116a24d4969ca190f0e1ad450d52d198062792967c0ab259b191c8f152c98b061f5455252c78b9a16a47e992aaa51b276c60189ec880b4a3420248ef916a2c3c47752c585ae) (ReplayFast.packedGroup 6 0x498446b9391126a23a431d89bd13fe307c5084d539de21d8497f83db007a08341a183491aa535169ae83f714d2077a606cad511de15e424c80ab181a29ac2c785830b123b246a1800d07a235142048447089619c496e8afb04463c1414c8aa51df21dcc3b1824f058e0aac06f93aa992b485c50689d3192a27926a2cc0d0b0629ac76483d1001a350c56a88ef0932194c33392dd1a8a088c14c8e2c9a8b30342bc80ab15f5303656a88ef0b5612646068d711a86351480e92dd27b135166b89157181a2b542d58d451d72287c5108a19261e437c5064ec98af202ac6394eb98aee291c355821503bd35c66068ad50aee16ac1ed931307a243742198eb899d34ecc9308940981b2b5447785770b56191c6068d450d4e4f62639d3e303bd303647786650c8e2b542bb85ab093202ac2bf85850b9e174c2008fc7007a28849d9894115ca4e4433393d695ab23bc24c80ab0cbe19ac33693070812008400585190b1614742bf8ad518e6178c6b8939f01463c146064ad58f862b52639c8ef0cbe126433584090afe16248ab851d0b161464983800b0cda00842bc80ab07b631cc674939f1a6e3c146abc0d71aad33a61568ef098e723bc32f84990cd610242bf858922ae147428c866d0042405498385ab148e29847be8701042a17d40aa814b01ae2884592d2db128e23745928b89a6e617f2592ca0921b22692477c8ef27da178467492f51d92160c2d583db164a16ac5c44b2587e231cc5038a2b138a28cc60f8b25276531ce6398767123a2af49d98a0b12422722639cc73145d43d650e89d3209227a44f08921136d3b2647790f5015615e46748a6b22b247fc544932309323b24204866f143a16ac510921707b628349bd894311d22c3c31f876903260bcc17c938312d2378c4c14ec9943a33a43318653015615e4535915923fe2a2499185ab1d9243d45104a8986c22a228acd0f519d229ac99185790156456287acce90b0629ac2f285e70f7e49ac01e871f21e945662d583db22b2483c50e52ad85564b12907c767123a2af49bd89ef209227728acc361187d33a699188ef0b560f6c67491590bc24f528acd20f25764f1c3b3891f158e2b94626937e99d3126499193d30b5204ac094802711de4bd400685790b5602ac1ed93ed0bc245642048d550cde06c461f937519d145669e993ed0bbe49ac2f091ff09324c8c2d4812b025215e42d580ab07b6194c33192ad279e28cc4d98a3526360aac8ac52ad8bc20d0c132827125594fb699192cea7d7035c18d52cf87b64b3a9e9c3db0b9a174499193d3178223bc2d5920f27d6494c86c8a20a7d712642c2802d21ba15e4055820d27d54f4e24c8585005a181c30490dd264623bc1ed828f0ea61c049e993ed0ba217342d58bc11aaa1e844a08ae526214fb624c90dd0c12181c2c2802d051e1d4c138857901564fae1ad8342a7a74374304860709321614016828f0ea609c42e885cd264616ac1ed8653049e4fac5e093d3125e30429f5c4990b0a00b486e828f0c12181c3a982710ca60d6c127532391de162499192f4a7d3247c572931127cf282460a8964a6470fdc99148efa5ea0f442bb83db148e3df4219870123fe00f49f388eea45334fc3cd48ef8bce16ac91487a111de250a9f3d2f50aee0f442198f7d007a179c2c48a6122ae08f411f821507de0fdc28e8a470e0216ac33c82d905e64f949549370a7cb28c458b8a34a6e34dc451989b322b3456457952f581564bd40ef4a67a7c2299a97ac49927ca4bd420353e58af2455c9f1d3e114ce3bc29f0c2b904220d1a9efcc0712fd4f7603c8914a52f288450f89a906e60d3c94b5213a42e484a8ffc5df23fd4f6e2f1927ea7b328849d98941128e2b9446e8a1f27b2492c3c353d99402286c60f8daea7af0f4400683f518f6168c0e5802d041a09e41228ffca5431ad450c4d579aae2bd495053d588862882764d37b12862c3c764876905e64e0a9e9cabd26f628829e8c36d134d355e6ab89b2a79f4f3c4d790d914614f3e9118ec898e731cc3b353cd957a4f2e9c287a4a7933fcc19f53bf8f4a4efc5fd9144a78f275c82489e8a78b0de44cb53c396b2263a9e0c1c504f14e9e10693a7049d28ee17c8a3aa77f2d644c953bd8f8632da19ec33d0d59338e15c8ce299cb0ae467253bb8e2e1eea9dcc2950ea54ede0e08278a76b283435d8a1898e74c3c63953b3a61e1e829d8ca21261e4e229d7c37913252be65fd870315f14eb69878c38a757288450d938524314ea64e98c8914352c069c28b00a74f077413c5145a28a26529d2c767123a2af49c4c7a3270b0de44c8537382ce2572818ca23206225ea672c21d068d28de0ef80ab055a28dc24c851d22ae3fcc672929ca6c70ffc94e4a3783be02ac24c8b93172a3fcc61f80ff146d354e90b924b141a18ec53b893724be287a5e3cbc71aa54c7650d89d31912286298dd37314654c5638b91fc9f8f1a9c219872a946f194c15683fb1fe64a7419f8c3f1f8e28da0efd2cd262a077a939ce1b13c9077e0ef931b24e5350e01d8d42a637126498352a1a6364c72939d2cd263e39f49b187d303be19c422392cd07b62c7450f9273242e4a82939c671088e1f4c58e8a1f07b649cc9c28a21243a49ce5108d5112822b943e99085258218649398bab27114e162d59238a637287c4a1894911d21fcc98d9384a6c7))) (q (ReplayFast.packedGroup 6 0x18a431592810a7239445a141dfa11e31bc64640bf807a03f42be40ab91de02ac05f855d14ca02fc2ae88ef03be12646848409080e48e43388ad5173a15f42c78a6b001a002c80e83db088e040401c80371f8e0a641118ef9049e064c64a444791de077c24c8d090812157491c8ad5017e160c3388b9d0afa163c535844b088e40741b092ff01fa31ec3cd816f23ee1dcc06e93aa8abb077c6848b9d0932101c47780bf0afa29ac2c7800d001610242258447203a3b041ed855d25da1cf408080371cfa19d49018a61047e08ec11e8763053a4d7c0e681f305e60c4c9cc89d9132e27ac4b189af06da300c0418c528e7b0d8497f8be5240515760ef8d09173a126420388ef017e15f42c7800b0812111c80e8ec107b61574931810100721cf47e392028e7b077c6848b9d0932101c47780bf0afa002c2c7855d020200dc7608409088e498c535901d0e7a298411f92288e7b101c00683db242e088c71e8aa51df2464c0c9863f246915760ef8d09173a126447780bf0afa29ac92c901d1d8202ac1b092ff01fa157433a85a3099200f414693a68abb077c6848b9d093223bc05f857d01fa29ac1b092591d8202ac3cd873d18e63ff205fc1df1a1223bc05580bf0aba358c85e455d8aba077c24c8d09081202fc3388ad5080e0034005844724b240745ce88ef01560f6c85e857d0b0a431c0808039006e05147e381c90c2e1dcc6aa82ef143e4c3c6b493108abb077c24c8d09081202fc3388ad5203a2e7447783db217a161401692ff163e355205fc1df1a12126476088ef01560f6c85e80bf1a0e2f04055849903be342447790bd1d8202fc6838585005a2e742be901d07b603f497f92031ae21f1c01e871f0f7102fe24c81df1a1223bc85e8585173a10242238ec107b602fc9318bc0817f077c967849903be342480e8b9d080e23bc85e8585005a4bfc2be80fd0812111c92c8ec1015631ec29880bf0cea168c264803d051a0d6c9d340bf8afa3b74006866f03961d2c39e855d017e33a2684c8ef015634246a98a651aa6077c97592cd11de34242c783cf0afa126456a86670016040401b8299001a00e453586530c8e3f1c1118e2c9aa7342496683cf03be23bc24c80ab1aa6358c9334d53893223bc0ef92eb259a0f3c6848ad50016191c2be811f020200e47e38a21143e4e2c987936d125d342697592cd079a0f3c005864703be23bc05583db1aa6163c2be80e1020200e401b8d09224a39f43dd935d0e520a7453081ff18fe28749298767123e21c44c8836d065d39f63df8aa49a134bac9668d530b060fc40ef83db1cfa342487a920d24b62882684c1df1aa64bac9668653001a0f3c535800b0b1e23bc2be8101006e409c6848a61047e1e6a813c6530446126477c91931549401e77c92c49cfb4bac96683cf1aa6163c477857d218e0f3429c4e1186e638426abd2271269354e97592cd079e23bc0ef83cd0afa0f6c6a98bc197824e5c50e4d53823e431c29c4d45939e136c4da4d079a0e18449764d1b95ca2cde6268a18946f3fcc1568f2a8e9715f407e874b146e346c01e4a3789d24c323a5c74b051e48b20efc8ef0156162c28e9157146e077c3db8f7b0f761dcc59b8e7d00160f3c2be8101007200dc3948a61047e08f416c4b37893202ac8ab851d19d12c960d482d483bf23bc6a28b250b12162c1ed8b3703be002c1e783d10afa040401c8fc72545303650d8bab14192cde51b88ef09323514760918d0afe2c942c480ab07b62cdc8ab8c0d042a2982592ca3711de126432f8ec1231a4c1c005866b0cda0084748857f0b12455c28e858b0a3202ac1ed857d164a33a48638101028a355a674d29d055a08f49e44b25946e197c3358e9111de15f407084991d8246343368021202a4c1c2bf858922ae14742c58519148e298421992ff1a7e1c0438c81ff047e08f401e90c7028a035c58e82d705b20bcc6748a0913da28d42db8b2499d30a746a9900719d2250c4358ec994424e147e44ce9a5b633a26a9c78b125e2af443792db065a26ca51bc8ef015628dc6a98a3711de4caa75cc717148d35c638e87b90e8e13226a9c57f0b1246b20e0c1c1268528de28c88ef093228dc6a28ec10a5d31ce106922c946f16246a2857f22ae147424c83db146e0fbc33c8c73242e287c50e8767123e2b949888a0d204e064c94e4c7387a20f3c5238a6125fe1c0411f823d25520b64179831318e64834924891f123a2b9455e934125b61e2c674c34f136531ce9b893e4981b455c10a8c0d0ec218bc9218ef0981b455c356857b27c52b5632f866b0811299e11f86ac91df23bc2bb849907b62b5460685e10bbe299c63986650ce240747e3924698e7299c60685df0bc2173456a85770b56126420486471f8e31fc5108a1b277e251c46e89bf183e2802533c5790156455c53383ef18e5299e2c488ef181a178456a857709320f6c5338ec1202a4f6c2198a21242e16ac6744a67a2ae15e4055935d07ee299c0ef4c0d91de30346a987bd1549318e26d828918c6236a6a9cc0d0bce179405588ef1ac62b542bc857709320f6c6a985a9025635c480e803d0866283490b924b0c7623b453b8acd126e30fc9c5928c9ae330346a985e70bca2b542bb83db0c8e00f421992d49aa72b546068d4522ae23bc2f385e50156358c2bc857707b6354c73e83ef007a4d2492592170b56) (q (ReplayFast.packedGroup 6 0x2d658187de8167247c572879113a6413c49487f3123a2af44928859158e27942e385c909f24b543ef91ad1082225413e837b07721e8c0b4826103aa02d40598b811b121e6296ac9d307d24e62966c543162a028468992cd259f1b6c6b441139152044c26f860291c718b447152cd8a5e14cc20b8415013e4d12962c5bb0b7a293c82787dea577085401652a3923e2b948275039827a2832141c28320714a362448786915f00943ef88af149e137c0998600a50708f483f4f85a09e3e12030c061143146b62e48a4f0fbe2d0e79a878a96070fa4367863a80c304f433c8979141a01845bd8e95143e49ac5814061941a485c211872f0ece247c48e892711ce3a5455e88dd143e49ac3d18b070e1e16244e98bc90b0628042de806118160654454863d09be1afc3ff81650c05018690b8a0d0ece247c48e8abd14b649ac4e9928313220aac3d1870f06022b1c473876300c22e1431e91ad032613fc46182a713520d7c5a15283a2ca1e8c3878301158e239c7b88061235b2c1c6a783e30fc246b440640618f461c3c58386bf235a0182935c36b270a4c5c155835f1ffe2bec07f8a6b0b1208f45a151ad8b7a46b2933c145023205b28d6c58314013a565728bb098a71da45c8c3010606252a116ca59241d04f6510864f045a2e4436e86270cb6314c09e91ad04921b7431381a71df211b488d4b919722287270fc44305a1370e5118a031b861cca5c8cb79128604f46299317241d04f61168b910279314e116864f0dce314c50e822d0dce04f42c186610cc6387c3b3891d157a4dec2d5921d055648d463f835315060c24816927b0b1215aa70fc9a906e625e450c899114020be45208de3264a247c48e85b70b7a16ec3878ac714b645945358589044a274c70f8e9499ef189c23a8cf724c715f408f8f02999f0d3c667422d845a2872526c557148508b61168a4d0ecd4986048800ea48f0aac32d82d50c5218ac9414a4da48e287c313864f149a1ac492cccf724a7196c0d392caa48f287c7c4ca1b25422932622c539087614ca439c11f0af9112e358844a845b193c11686d50c4e196c0d78c45034e446c23a92ca889721cc4a183290f4607fc7c4422d845a28820b1c1630ffd08b650f8c450cc608b450e8767135224a43f9891d157a247c57286631432112c91ac2ab0d0731fc314862b0c924a0c8f0444b85e60c2498b895d18ae0d3c81d83b502c640a4583844a86a7342463f422d943a1d9c48f8b0f15ca26a450c8991053e0e0c11686830f1108b648e8abd13220a7c4bc82fd14b6247c4388ae5070608b41a992352419193e32780aaa46b28644c886c1053e0e2c52a8c0b0ff948b69068768957f1da455f920ea4531dbc48e9227957a2884907d30f0f45311650e8a1f188a04f2906c91f15ca44263c38a1e94674f145194f278c5618a43b08f269efb009c778835b01fe4b12793c00f01fe3c9c1a04c79996e00f2609c5e521ed04f6055813d1826314e3138f7c9827288450e910918264c3c09e8a6b06c21d9c48e8abd18f2314a8d6ce210b061f52609ca21143a44243248761027a3f74330866306be3da416882f30ede247455e91ad0b5615e46098afaa35b18ac314800f01fe01ac57d857d06360dac72891b7246145c615c834704f2473a884c13d204b02ac7bec4430cb538b615d9024888706bc535413d8886189c09e8e2d1efa38d62bb8fc69c5b02ac09e84431c6a189c67b8e2d25ca44242368473043a0694354802d0e5649147e14e2d857603fc84d857d25d249142368473005a38b401e51098156003c67bc47507b21a9c2628fc68887288409e840508860ab4987910919ed45665b187a2a213192431582ad22120bcc7fa802b14ca3f5a884d30f0ed2247455e87a306d6426c7eb4a65855a03fc53250f5882a0f6286fd2810a3d33de5158a31144a3f5c84d836b19ee1e8a221c5ab0885432e0d59156a13703fc77883410afa455c6b4812b2133123c2d450278af20d1a793d3871439104e209800e9cfb02ac32d4e3d95ca33f209ecc69027938b60a9812900b5383e38d8f269ae3491467a4d698b02442258fce510a71101e23987190d4d04f651084070cc2198c6b88a1d0b5635a42d58b1f0b9e174c50f8979137e28644e989e5241200f427c891f124a2474493825115fe2b1c5728859157a2d5c4178ea90f421e946fb813d1816205470780ad17e61e2c08a804100c9383e4f28df7027a203442784f912ba4d641828013037e388c7074d69943e1d9c48f891d124e26fc5728abd11ba15fc6b48a009ae3198420385ab0b9a287458fc767123e24744938b0f15ca2af446e87a10f4a2c7c131870d143e26fc5008cc50f0e374c2fe86c302c21ffa6b4c7a50f42098c8ab878b0bfa089484c4b1f8f4a1e841318a271382280c84d8786880f101c0558b1f1aab0ab400480ff00e229942c38d53835e4a7258fd157035e2c7a684d1b71fad341e7789156992b11bc0074c7381fe3f5a629c7611fae03fc1a04bc18056432a5a1d2ab25892c7e7eb865a880f101c15687630c5218ac32492ab0b5200ac9218a658afa123c7f988ef987e0d1413782208e970f64007473d855a15767eb8762889704cc8b844078b02161401684071fe60ab40d78ff505ae0bcc02e8a1d0ed2247c56389d3088f2fcc4f244078cc216042c2802d1fe60ab40d7876305ae) (ReplayFast.packedGroup 6 0x11b4355915f1ef6336c6ad93418ace113a8f8c66f264a00bc9a091f0a6bb2bcc4d251f1978243c438b935d025204ac9b686a920fe47c29b6c7610c5e06c4955535d978243c498a83690ec218bc0d882d7268b01ac0075341805e4c943378bc11b124d049a1c2ad25562f0438b85a909d632dc9dc53418cde4c945e08d89055a00bc38b92ab262a16a4317846d0d56086c8af932b826a45347bd515f8f5e457c2be5325805e1c5c2e887c70f6500be0178a209c8f08549918e469b0336042305323842a38b298dc58f0dc54b6e3ae8510a5b3092412281f2805f00bc50e413d83524b62017d2db027a00bc33a93230faa444c987931b062616345358ef903521d9c9af8ff526ed4c8e2c192daa637444c987858d14d63be40d4879b26be0904924891d157a483c993836b1ffd4c1e1558dd92126373c2ef85e316454c064669156a36703fc15d91b2a5eb44e48ab520d80ea29349069156a5d746b48ab41918c5e064296dc02f027a4b5650e92cd943628346368a1ea55f048409182d299bb33747e9526b929e2bcc4b24e458ea63914355520da27202aa8f2cdeb23ca1f62581c6d9160536260d8818503063622017c02f1441464e10881a3232542662be81292131443e15c83449e4b09bc1a04f17841a0cfa5fbcd110e3635ca1d4c00900f100be0178a1c82272e1415d8762805f04f4017866f0752044c90b858d14d616241128767141a247452d891f158e073c4df89d307ce2fdc28b8b6f03263c5c02e875d1df20b64954817705e63c944c84113943a443c1d48767123a2af4089937aa21f443c50e520b82ce0192887c13d075200bc506866f221d47f60a2803ca21f16244df89d307ce160c500910f0eb22dba887c5bd07ce044c4d48767123a2af448f8871158e1b5c3978bf7221e49ac3d1510f8b5619f4380879f22ce09740c98a6b16de145c6fc875d00ba0cbc19480e1069215f423a800f05620b5a1d4ca1d027a0ea483bca1f119f443c50643a987522872388c2b520ed0ea652c83a9119e4dea1d4ca59143e0ea446787a10f4a1c041b58767123e2b948ab86db0e21474e69e800e875328741d488cf26f90ea650f802f115e233c09e866f075226fc4e983e70ece247455e87a10f4a1c041b587f7016600a48fe862d001e21049cc43a98ece247455e87a10f4a1c041b587f7016600a48fe862d0b02003c4ff88410752278a467c8cf143946ce03691d2915f1b6c45748cf827a283450f88cf221f443c3b351ad86b606a415682d0a21f247c74a8a18a2071f6c4df50f5a41a1d9a831c62f080e418a0f4c129255607a4169507d832641f2878c00d0c5a46ca84dcdeb16dd418e01e871b254d40e63b39037923e3e165728dec919f2df44674f4f8c5a11d446648cf919e3a4e6f68a1e9c9304ec4094ded95e626a24cecaf31339233e4678767123e2b946478a1e919f04f46f6802f0ece247c48e8ae5157a233a581c46d1fed233e50a85ab1a0a22bc467920b0f160d24581821d0436003c07f857d15e2378c2368129005937b60178ded115e455a6f6c02f0cde1d9c48f88e7158e2b944df89d3143e0f9c3c5850f0a2e0d2402e8ded032640da704c36b068d378e15d909b21e200f26c4c8f908da1ab2682c62d08ea101c70780be979700b47f9812905b12ce6887802c96070ab447c833f08da0dac63586aa91f30ab4881802c919f160446781e703de3fd2457c35b052622ba467cff31ad222be10a9300805f00bc50e484181fe0aec84d8af1068e178c10d803c8fef18bc15c8b388f330aec84d430586f63e120e9c4df0bf500be09e802f14190186316847521e900be017858900c200bc2e581d3027a19e4030802f0b0e15fc4bc8a1f140202ac5bd8a4d15ca25741828769123a249c5878abd11ba33143d2836b016639244d44711a2ae1e2c10a8349168902ce1568ff30165074e030802f03a6172e36d915683a7287c4bc830103a6097e5d989a883a700bc50f8767123e2b943c8891d157a15fc50081d306f63d3c96241d380c200bc3d1870122ae08543548761255e455c10a81d30d550756036800e805f018409e8679005e25e450681d50ece247455e926b0f490756211872f143e075423e858114021d9c48f891d124e2c3c6628ae5157a23743c387a10f4a380412f41d583aa287a12fc6d104c622ba0ead05b1bc6247c48e89a915ca2af43d2836b270a0acc60880b283a715ec1a241699152137a05ac747089d02ce1a0833f01ee4aea017c13d00c219e4211872f207200bc2c1897913a628043b38301124a24744948859157a1fcc08989a90b7a19f40598c57016a459c0cb8e0882271b5c535821506c22984716800f0c5e0ae42038d71239e0d12059c36b262e02cc9c240b58b7a459c3d1827d1c12098479e8e99032a075400b87f70ff237ac83187de81670acc6868a6a805f40e42d5813d00c219e4211872f12f2274c50f8767123e249448e8927005e2b1c5728859157a2374500921d0f0e16ec2de878b0d9e1b4405980b502260bf418289911d262572089ce090f46095c12f81d2816b065431c851716de04545e540b39012044c3ff402f8602247452d8abd123e2b9447385f713a616ac33e84230e5e15b48278791016614849668991270a1e8c5838169005e34142e5875b016a233a0b4c91d14b62af448f88e710261c441c588f90eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x247c80582f305a20a74963500ba42e26a48058767123e4b1e96388c2a51729ac3d98cdb26821e4ca014c8380724a2a5f4cc4517d2152c64180a2a7ab0e5c3dd53419796336a812c3990f75329e01c800b08de04042be485d8492329a34cca8503ce1a6433a86270dba409234cca850d32193c9f18a6a8d332a142c1802f0d321c8c39081e70ce62a142c48a6b0dca444ca008365035235040e689a90ece247c438885d05e6461c168801b0ec207cc43d8a612595217642e900b853a1d7414f82d7209a261a42ed39b10ba11d4530857d03fe4f5242ec03d25821a7c99e4061988a018404e803c825f0ecc1da8253025e2172030c061001d1a660178a850b12079c33986992802444a34cc699222600bc535858d0f261e5c0d480ab1bf2501401c84f52016238c00782b105ae0b4403581f1268150160d487bb28074c141cd4699a22648e40308c4519b63504867800f056201543b1857d0d3229ac3cb81a926095006535879727ff06a49af53fd861202929fdd25708f11d2e26284c10e954fe626090b2a7ef40b429c53f5849a0b5a9f9c5851e054cf62be932f2679449e2629126950b2a140f38f899f12287a9f8c05526fa320a9f7cbc124c52a16542864f27db4f9431392c0a7cb498c3708df3047a2982931c47524c643c29f1c1ab1be53e267c48766a7b7105c97653d99a6a1d8c1588412a7af1d8432482d0a7ab0384197421f8c4e00ec23993cf0d5e087c0c68762a7a7162c8ab8f031be608f435453cf88e62332111cdf30cb6088c12753c7a78e1eda9e4c277238d4f1e13b8bcb152e449c01e53c5892208fc1b440dd8292054c06e53978f0e1e2c1a790c8a707247c5728fed94363c9e63e8a0c97d3311497690c7082a2fa2785d24b174931e650d8c6d98da2832542d2cd03cf28740f3802f1e164e5c54285e70bca3c9c63c802e9e4f00bc9cb87af1e4e1012542c1e71e163fb401784050c5218ac793939915093fb601781e71e163fb46099383005e1f1c9ddc405277318a431593a7a64a003a7f6c6270e2e1b547f68d050d52101c10e803d27330e543a353978f7e4b7a9c1d38308094e1e3759156a70700bc9c186290c56355400753838c4e1c5c36a86a922f308548ab44078c4e101a785c1e70cc200bc78585e50bce174481c86e70f7e2f94535858d048a13c48bc87529e17079c330864f005e40e437385830f7e4cac5f28a8114d61634122824909e2196c3a986290e3e3dec01e84791e154dfe0d79156a38326a44c8834f23814df6247857ca6ef1c5c36a9374a07340e450f515585564552111c62b04454dd631392450d523ec432d537394d61bbc7ed53298576341a439c47310e64ca2980c4732601464e1ad9192a6571efc48b41e783ce2872994cd11080d39361a78ae510e240ec19486b11c99079e0f3932b26e228343b39329123d4dc68f98a6a83cf079c50c536d923e2b949a5ca19143e4d0e5d88a0c9a0f15e4683532b83ce1d9c50c8a0d005e247c3df93299d2a287a992cbc114c94bc620b811322592f5e4ff89e3131e2f5c4ad522d941226644f68bd712c9321e64389e6a3830a7c1955119872e1ed272dd03b134d36262f0931518263dec38f803d179717840a9814f179615f2643ca0312be264c5ebc1671f412f2e6228b1e95d30e4c3fb800e922f1c5c3d947478f32003a21dc0ff190e38b20f4c6a90ec20d1a0f3c1e70b96079c0f48767087619be0139156887719bc0178587005a0a4c0d488af0e2e37e448e8a5b179610ec1a4823f14c21244355800f0ec215dc2bd807100b64eec84592a900f60dac8c38ae913322f5c4d8443b835237e49af824f041e073421d82d70562396c6b0443b80ea01c400f800f03e608661608d3c83d3079c8ab802f03ce161c38b8d8903d21ecc609821883d31d1c01787171bf202ac0f48135265108662f3934a83d319e4526802f0f5e3de491b800f122e01c418d851f056247041cb843b25e1079e01781e71a2248b40f486db1a221d0c38b91190f6a1ecc60985e70aee1abc10c911483d30ab41ae81e8a45b00bc0f386db1a221ac45e58129025648b469953158bc21eca916c2f3245947c68f889ec84bf097c50f51f195e62682723cae51d2536267f98df91c8d079e01781e717971efc88941e7a64a00bc0f389db179619e43b3891f15ca2bcc6c4899e9e3304d48a641e7a64a2f040178bcb0cf2079c6c490f11e3204ac8f882af03d126764ce89c6a3e304ac00782b103d14466095876103d13c665e090f10ece24745ab891f15ca2b1c38b93150b521d84317846d222e1aac7bd8cdb043e16ac2bc91a3001e3c646af805b00ba2fcc57989ec9b130ab46c4812b03d136265e08717262a16a4317846d0d56086c995839522be304c01e41e797820c4c0f390f11b1204a4095812505b2067c0f580df01aa158c83fc093001d36265e090f1262a0da43b0862f268a49b20f3c2ad03ce04a4095926c83cf0ab41898bc10e2e4c542d4862f0c5a11b424a86ab03ce4d1484541e783ce07740f58753212a457c7bd8cdb0bce3c142b1900c97974c945e0802f0e2e19bc8f88bcb1b1204a4095936d080e1aa4353907f0aee0b6418d90ff1ef536265e0802f0b524dc42369118979719bc5e0802f1b124d0c9b88029023e04ac5e58b2d06354dc63a3866f003a2f04055802f0e2e4c542d4862f0c5a) (ReplayFast.packedGroup 6 0x4cbc9a348cd94362834362867712f2333c81d870112761ecc3dd87f30ee60dac8bf920d12b9087e10f82230396193c2bf8a011b7e199c06d8a1f144226a450d88cd14324c3c35a8c4113220c2c15586450b0e46548ab48cd843e072c33780db2811087e0e5857f1402287c06d8a1b141a1b1451081cb0446087c33892e7137e286498784db1d2a3aba10fca1f141a036c50d86c51442072c4d48979248e4c3c66741cb8396088c50f89a901b6286c67b864f0cca199c4668979043e1f143d987011b5e46c450c4daf8c4e1c8420f93f32089087e1118cf70cce25e46d78a1f01b6286c50084db043e286435a8c4d210624da10fc22319ee36bc06d8a1b1402136c50f81cb0cca23343278627043e1c043908ea5083e1ac4822c8e324a533de11181cb01b6286c5068bcb13ca33dc33889bf13a6322c50f4cf793a6072c5e589e509f2287c06d8a1b141a1b1411189a90f0e24d447488b50a22017467b8a19242e408c0c990451e0e2642822c30b0e92424267bca1f1436283436289a90f0e24ec3f98979151e423c4c841cb81b6287c51089a91436088c0e58a19261e1ad4822866719ed411611180db1436287c0e589d3141a485c822867120da26fa822c9a901b6286c5108a1f0396286498786b519ef333c4bc41cb81b633dc82281cb132226a406d822320e219c48408b1513c942064e98a0d0446036c4d48a1f039626448388671137e322c50d5071943e286c50686c5210225e2822c0db208a33de3278cf6a08b26a451081cb13220e0c06d8a1f13a6286c1118a0d1fda24d449788e9116a2af491780610ce226fc1f390708397036c50f89d31436088c9ec8a0d03962794822867127cb322c4df5045844638ae9ec8a8e8397036c9ec81cb00c1351e1b59044951b189c9f28e2a919b2a34111481187ce204202cc57d119a01646a38100a81b127437f45f18c5617c2a05c1af23c244e432d54098c9e3c0c92c53c5855e34d43b1818b25b14d1e1118d41062a2f2c338866f164a501c00752e784460c5433880db25ce4cbe98f80ab07e61bfc28e9138a5cf088c3389403062a036c3379407164a003c31782af033e45f42c391571fde4d1c99792e727892c961588071164a455aa03c8e3194e107a928c7b70f66320c859524781b619dc92380ab07f20fbc37f824d049630bc95f524781b6088c33b85550a3e01c42bf8d41001e34f416092508c8b19243229246a7f30aac3b18ca707ae43fc54f8af49d6b1edc3d993f91d69087e31382230cca193c10f841f11c64b02a02d0a11f3933de3138cf723c54fee15790a082d70c5c2af807302d647d292cc62724b14f663138c7ea4ab0c2c9ec4bcb8446036c92a8671151b44dc3b887b722461ecc5e590b91519495611180db0cee1524622852f19ba2a7c20b841520261d8c3b993650c5e4fec92a5365a502245291cc3e71391072e1118d410ce20aac3b1862d001e46dc04f8e5108362aa42be803903ba490495440618cee088c2a4852f082a105c66e8c4524722a3c6a08763153e01840e592810d3e1a941ce8279053645d6121824505ad3ed62ad8b1c9d6b0aac7da87629d4b3ad43c347438326017494240db844619ac32f866d00421d0c5ae89a912f22884752857f28064874547899101b635441c1829f12ba250c17d886b1f913a96111865f141a19ac4df89d307ce287c7528b1513ca2cbe6018b2f1bd93a963a182230cda197c3358ea513a6088c33589bf16ba288432f8a0d07ce48744f28c03116245d49b24ea5a26e1ddc75240db80ea0c5c2ac80daa80714fc89b53418abe366a83ec3e715960a743fa88e511622a8c83e851295970f9c16982d100ba064c56551758cda197c5474ea59a823a94728857d023e2f04688836903622adc88d5137a2ea14ca547c30b151d3a966a090bd0a72238c54f928108da2f042d4812b1a652a3e6a082ab273e1d8c7ce862d25011d0e111866d0cbe19ac54791370ee21d0c3e780ab135225e45068a01144228644df8a1f0d760d3c81d8bc712760f9c3f989d31d4a290c4ae526582ce02f289bca8f0446197c9a09265135228345008a211432287c35d9137243a1aec86d51378a7e1df41798b69226e25729f1ca0d1432274c4df8a1f0d760f9c5d88a4b1a9d4f667129090a68315fc932c2230cbe19ac4d48a0d1432274c4df8a1f07ce4992945c00b01452c562a28b1522eb14bc7288a9e951f088c32f87c30f6e304c3d987010e3e00f40a7857d08b226a45068a19143e1aec5488a8f2075448e3d987b7224e42ca54fd1230af9088e1118a1c950b2a7c3dd41a58de6069432d469994d61e4c339c1af0cb5088e0f38a850d3219cc327822323d629ac2c686f3035e196c3b08629240615f49209174a407130423c500b9406059c4af4c67835a4aa2111c1e7150a00bc339864f14d61bcc805822306ca06bc32d87610c5218ac9eb82d7268a0c6a111ca6b0de6163c81293d50f6600f414c8797194e088c4888c66a01729ac379864f0356196c3d987bb0f2e4c1411181ef27ad2fa695b89a88ce74d040f38699251647ac33a8673150a00bc2c48a6b0b1a163c5f4920307b60d940d4900b05e6461c168801b0ec24f643948ffb04d607ca5f4d12717d14d060f38675150a29ac1b293fea58f0be44c9528b83ce19d45428a6b06ca06a49af85890d32485c017928b0ece)) (q (ReplayFast.packedGroup 6 0x498e0d683151fe207f40fc829103993bd61b9834f110224d44a183b320761e8c13d86b11de944e60308d630f8a1ecc8db82772272498a871ca211432286c98786b521c5498e03087c50ef2156c6b187b304ee494431393f30caa195c24692e6a383157c3bc519b86321e0a7cac7cf1f29217642e8a1e947f189c931485d889601844d489d31402279427c8b2f1bda0f6c49a8939127622d446e87f317e6017442e89bf2382286c26d860302ce257418b940b147e0aac63f82d32336189c1b4811d25ad28fe4c8829f211e20ec4bc8619147d47068e0822290bb37b449a886b044627944d4844b00c2470442e8991179e42844ae4a99834e2a62931c1ad1dda2a643709262a65f1234989c43325cf3ec435650a1862e3a0242ec30b05563a04850885d27b24b5a968c5f100c24b4496b885d023e320296bc57d1782123c2d4913b0df604a4169876105624a1c32a52d1807247ac3dd814f254a15f45e0848f0df611e492cc6290ca949565e78958a4a70c6474052038c4e4fbc96051c18f861edc545871d21fe1f0c3db844b15161c7c89cc39b20971f0c3db80610ef62a2c38e8b5d029e4a942be848f08f218a43b182bf0cb1390e7218f0790ce2f3a225ca1f1352112c5064e498a8a14cc87087c52025112e8258f07162a412c78385450a664384290844b0bee01842b6841514361b1481d892f157a21bc90187c51442392404f800f21c635049874e4994424c5c50d93cb23820e145838e48a09728344d489d30896412c89c51b786161dea825c44b1e0e01842ad92531436412c362903b12761fcc2ad8991211e25e418c801b0f06184c8db8456a4a73c1c2ad844b00c2286c4f2895d0d8a0d3c3c48935125e21ac55e8bcf13222c743e28a2118ae4c3c5628a8e979f0a7c17b8bcea48f01843bc520d8f8a1de2225cf070f9e018422592038a8a1de27f6c617024a051c0b6444b9fda0c2c4d48fed13a60bcc506899113ca0db414f84f9089629d418b895c88970d3c434886b15ca230c30c8c9b16ba28842258788a36f11541e69312a1071d5c3aa86db0e593fb65068f0700c21f3c3c1855b0a8a274c4f289bf07ce2cba783ca1f1e0e420c1858317135228047f691b192ba26448cac93b0fe64312841ca0d140201843bf8f07210615342b089d32273286c9f289e4a107018478389d31352286c7f6895d0d8a0d3c0b38939127623743f98603218a136c4c889bf055630844f28bdb00ba2f0489d82d29e0f287c76387c30f6e304c545871f00c2324458f877b16ba0c2c90b89a913a6283450c89e513221aec27c8f06963f152401e814f02a62c7c2be508187ce2f1a42ecfb505a60b5492b885c9f6b014408d80789dcb0c2c3bf85491dc93b1e76380611f6a088a838c54d208b0c643bf4fb59f6a1dfc803c2f3062e36ba7dacbc122761dd42a4854d1b5e257477282f7132139060b38373110223644a18e4107723804301838718ae0d2c1a6825909aa1ffa7d1c29d0eba3c6e53e82d29dcb0aac169812900f2002c8db809f0e4a106c554827300720e82763c0610ef60bcc11187790a9a36be4d48a1f1442280498b895d1bda3dd472142239352287c510921d21b1072e24e84950ead01860e58589044636bc03081cb0f7a33da75acc2b1d5f002c901857c9b5f01840e582230f7a077c889858d1b363be46d7935f24a136be0e5822300c21ef40ef91131b364214928830b2121366e2c68a6b1df2092c3cd40618396160c0e5822300c2348632f86670c9e23346908a1b14424e144bc8a011b7e0a249684d218dba496234cccf70d321e5c9eb4cf79c42163477c48cd8c9e23325e5c8b5113a230446e851319ee10b209ec5611b3502c6763850e80c3072c111858301622f2c0308671062a04f44d489d3144228345008991137e279490e838307ce136c27c8b2b1286251c45a889d11822374289842d26b233de70d860100ba004478d4061979602c411181cb0b06077c33b84231352274c5108a0d132225e414f838319ee018410f8a1899ef288450089e5243a48bc27c8943128e22d442b88c1107623746c18e1b1812187430f80850fba1fe414482f51d0a005c7d181d69797088c0e581df143502c611181cb0b06077c18589a91436274c5108a0d14020dcc5e5867119ee26fc4f2921d245e0f9c26d84f91286251c45a889d11822374289842d1c36180402e801100f602c40ad80d512b92f2e5068a210446072c0ef8a1b1352160c4bc8bcb151e487450c930f0d663b9209ec223062a19c40e591370b1a163c535854d1df204f267bc2ab044619c40e591370ec61dc48898b850b1a163c53581a9200d333e125913925ae0b425e5c2ab04460c2c0e581df0cee1d8c92a8c45153e06141eb9364964b1f2c7da4af9934226cc4d3896b134a26ac2db82890d662be210fc6b31a41077e3e493708397087c11181cb0c9e15fc5008dbf143e036c50d866712f226a49f68a190d6a23340ef8990919b199c185864518fd087e50f80db1436088c0e5857f14022834362821f13522f2c4f288cd0ce20c549978ccf164a264414f925120760db43b88935148621ac4ae82f714e92c9666781cb01b6087c11189a9143e15fc50088cd0ce20c54997866f164a0aac75a93f90ec61dc4007818b148634d400f92d922ad333e06d81cb043e088c4d48a1f0afe28044668671062a) (q (ReplayFast.packedGroup 6 0x386c2918fa51d0a01ec1e48af5132202146f68a0d03ea25e48b28f0f0fc20d2c4004ded8c3e3c543f087fd106e0d2c71d4d7d8b5617942f3803d04a242ac5008a1f1bda24d449c88b5118223745f98df71d0a2c542fd85fd0082134c0b38d7c965f27944e98a01135201642d5872f03be287c1118af30bca179c3e19291165e24d449c893b14f2264445a88c111ba1fcc4bc836d0a4617ec17a828315923ce4899c4a3226542ae3de911319ee485a408c0590b5628044e989e5135213e44088d43144232d46ac89431282230470d807b15ea4ada408d303143627944e98a01135201642d585e50bce00f4408830b05560e5c8d18e591dbe25e413a82890f6a1ef450f834f15e624d449c893b116a23743f98bf3183e232402e89bf12ba42ac48a481193ca13e44c8829f121e4b5c4ae8a1f0f7a444c67b8b69143228342b086b3102226fa981c9a913ca274c50080590b56077c96b8a1e9a4317942f3929083eb0c5402c8d431a4206b472681cd03ea3edc14b82d1048e1d847764cef862a33ba97ec95b131e243e604890f179d3e565638ae51f2a230a96bc4f915e624d449c88b5118220ec46e8c0317e639e415382a51d0a17f43ec8167102a0192968caf31c73059c71c5291807a4a261cb91dca4ab468c54744619b0a2f2423051c5861a471291dd0d9143d480e2c18a1e99471d54651874ea3eb259c604899aa3bb1f0c38f87b4a3a30c6466c50018ce240028d3c6270daa4912308c7c90cbe18443bc4497892e13d286ac45521aa115a7efc4fb1fbd44a605091a6a14b0024894464780124292322c6470c89442e0ab910aa33718b497e517d862647728b1c4fb0ae9441e15b91069b8316246e047cd8f9a47cc65f4da38e1a368a21cc543087145463ce93be9bc703fc6f14dbd89f236f265cc561197144a68b1810699d7160c67550a5856e4292892c2ad11dd442e01b91d0a1e33a048fa50e580564542685c2ad1a15428e31393d290e717944394ce9805633a27fcc50b25213f8e2f091249f730c249834bf7804e2fda574c72315d13d0e0ab93029c330abc8be4d678c5e359a0d2c62b0349384601d910a993312047a14bcb8a3a3fe25ddc3cf1f7108de1268fe2845f08bc11b8bbb0bf21ce2590c6dd1c312c7e38881c3072e469258ac5b9156f05842fe4407950243fc7c043b78daa101a02cc3b7163e2adc0308b150b06438c5e58d41222632643cb879300b2384450089d3226e1dd42a689bf141a4b2c4ae83e709b61d840b390a31641384658a8a1a99331524299877f153e3fac85f8b9d08ad0166316847521e21d8c2c7805897970edc55b8b1500c243947089139143626a44e98a0113ca4c5c90e89bf141a326426d84f9245e0f9c18b89431796251a64ccb1f21ca44a464c51398c4e1b7432a932f0cad38460308e11062e339a708d0e5163e44a44d48c999c2248bc64c89d2a25301841db8ab721c6444ca008a8ea1cb2c7c51050e38c4e1b74803c4430cad3fc690b8fa3941a274c772ca011c43286c50c8e21137d3b1e90b88c299ff14cc87285388f2b1e5468c8ef89933250c4f288c109f2487457cd35913212ade1db8cff162a2c7c0308a6b0f2e1e4c57c83171d8e2d7c64c81af156e195a64ccc9913513b1e18b879714d65004155877f05a20b4c0d180c31f393266510930f242e315c4a189d313ca264427c829f10752be667f83b70f261e5c535858d0f962c540308af9035e195c32e87610c52488416882d7080200743ba8fb50afa42fc64c84bd08a92be667f83b70f2e1f2c58a8b1f00c22be477289a914424c3c7088c571286252447487f31436274c5068a0112ba2864758917f137e25e45b6c54915892be63cb8a6b0b1e1f2c5108fa31d8e2db457c829d25113b1e9878ec69f470c2c155876305a62e1403c4ec793ca315c4a388dd128621ac763925513193b1e2db8b8899ff0edc0308583236e0edc67b806116ce0edc2c68b15163e01845fa8ef90f361ac490b89d327561de42a48a0d143628849878cff0f46315c9c08ee9134933fe4a0842919fd2be657c89ac9c431acc77446118f92388437386110c5229ac1248245195648043ab4ceb8b1a163c5358b130f36091462ac7571a3e13c25b6c9a5134248ec4d9894f130616dc62a4b1f876e01843de877b162a444c1859250962b077c1db46118b1a1b9c5b6444b99d6272a1dbc061089618441db85451c921de43bf85330f9e0bcc03d830b2746189c58a8cdd0ec50ede1db8611089601847f58b1f0eea14cc2978ec7218244dc54f8dfb19ba105c5a88c989d8f2c7c3e18ec69c972bcc7ba8e4a963f184403087791f463b1c3d991230f6e42e43918b1e9f4701841db86110ef2401c6d7c7b30f6e304c38f8b1e99f34c3c5008a1b143244a44df43b7943e28044d48061089618443bf854d1a4e007c7d18a21262e25746d78ded069e059c17f893b12f21fcc1db81ad19f13e8e308844b00c21dfc2a6877b0f86480c9684f9598223e8a764c1ad26bd39360d38ff098d719641f88fd2947f126432a46118c22287a42ec55f2335184642e8061147e0c2c8db86110efd28fe4d480610896217489c8ec921c6189c51f8a2106e6264450d8979053e423c43f887d1c9a2af46354a3f947e3bd62ad8b0a9d9344e403087cf1f2a47044d491b7003e498c5108d311dea21ac4c8829f1d91) (ReplayFast.packedGroup 6 0x87c4ba4d438eca22e40fa4b398c7a2832581c91500ba2c0c2db8a2096072fcc4588abd14424c3c3d44afd855a44941a2802b004e4a0c51b48b986be0ab451f922088971d940fa91f5105249342254829855a18bc10e92e523f61c6401e80fd068a2c0c7f9444b8eca07d41568f4b23a61a6c6a191f50eca07d4156809103be3d2c2258a8f23a620a4689869b01fe0e8c01e8ef1068212e411b829506921d4c3a88de30ee6287c48a805d11722fca414c69b0b5603fc156808f1a2e39741a4805d24aa378a34dc0ff0876457c2be444ba3ea1d940fa82ad115e474c07f844b1a86086c2be846d11f1112e3b281f5055a02448fa81df1e961a6c8e980ff062a19b43bf844b07461e641a085ab0692378c4148d7d23c2356c02e925490531864167805b00f613e46fb88bf1f2a287a225c76503ea0ab404891f503be3d2c34d91d301fe0c5433688af0072023c59c8d5f1afa3fd402e801108da15f42d5925513ba261c225895306f20bdc57e88290171495627c8bf311622d5c57c469b8c5a1d940fa800f0d360e3492a469ba6ae344c18a862d055a00f4239869b2442478411b92810d560cc457a469ba6ae00f407f84730afa12e4689866d062a18b415692fb1c5a0b4c34d92810ea2076455452fba6ae00f407f84730afa12e4689866d046e4bec3a8833103b23b7a9abc38f01362bd26f1c9cf13ba261c4ed8c3d16b52ce607f82ad0072023c6af82cf1c5a345c59c4d5f81fe016c6af8de2811f01ac047805aa5cb1c6c10d91faa3eb47d43b281f501224efc3de9112a3eb02443b281f5055a3d2c30c862d0c5e4b843e9800f13a603fc8578a8f210a4b948fa9357087630fc6a18d1707454d5e07f82ad1fe60b2c236805b1abe15f28fac4f923c23fd402e846d17e615f445885ab157a2d5c9e591f4a5cb4a0c0d882491c5942be4e98cef143e42bc50652e186be29ac94ad323001d457e2368ff2967303fc15687990afa0cc42368b389ab701ac063805a947f06a453540918eca07d4048924d147d33362f3939894cb1ba46664a3f81221d940fa8e1f147e356c7a5862b22be274c7eb92951fae18ac15691e105a20174035834906b62f7453285ab143e4b8427c8bf311622d5c9ab515fa2be274a94ac3172849457e7a5862b0eca07d40488a3f1c3e3f5c0d7876503ea0ab407f8a65224a16ac1a482cf00b601ec6fb9295117d3d2e3b2840503e93a9e01480270df5356e3b281f5012228fc156830b0722425457a8d5b0c5218ac7eb928101fe33a47a583469ab71d9463d81f497bb2f6c50f4a3f9c3e457a048c76503ea387c7538bdd0cbe02449728d5b147e18ac7eb94259782508e1568a6501fe357c89282cb00b528fe1568a3f034e4aac54d4a3fa5ba28fc7f452dd804e06bc54d4fe99fe600b407b91249ab74b947538bdd0cbe1d940fa8e4d284200ac51f86290efe159496e83fb09d606b47f48d5b14ca003aa10c2ad1fe63fd416981af1f6a449251fc6e9147d4b964e98a2117ba1d940fa86df0dd2197c18b8ea70122387c51f8619140213e44c88a1f16b63e544a040918cbe1d940fa82ad061639343bf8c7b0c5202442b292dd035a06bc326801d1f3a3e5c7eb912514ca3fcc6ad84eb08a14b767fa91618dd20fec65540918cbe0c2c7268c7b0c520ab48b081ad01223e728b0c65f061639349a2874897bb3a9c3b281f51c3e287c50d8a21261e28045ee8d1b12813a9e3b281f51c3e0ab431393d91d4e197c1db94110daa383c32b81a7035e12640598ff3005a45841d18d17001e01bc6f14ea78eca07d41568627283e4f644c8846501660dac36f8a0125ba275c4ee896f12a616dc753917ea5bb13e4510895d0b6e22f236fc3172839119631386df08da10cc7e392dd08ca15f407f92e4a83f199c18a9146a83b0ab47f98ff505a606bc039802c9c3f0ab467b835f25be38ec70f87930b1a163c53584431e563fd407f8e2d0ee62bec10692f9a5f2197270fc35f055a0c2c70f4e3b8c4e38ea743c57b068505fe2da85b9101a1fa44538c990d221a340bf8e86a79f00f42f387b6a2bf189ca0d8a870bca1c849e784730f662a548af86aea8372ba409a9373007950667788220a82f0dd414083b8a827136ca09541585660ba2a09cfc50e6d02460488fd6a823197c408540f8bce0e543db540b8e6a31bc1dd52df8f7a4b7a86ac6710036158486a5409850e1b245e853ef85662fe29f6cb851cd14f961408734a25744ac3cd53d7807a4f4e1ca9372a77f4c1c9d1ca8726e600f4574cae9057603fc7ac537381fa33949b8c0370bce02fc9cc53478ac241163389044817f11d405f4ae98e46086c574862d265f11d435753078bca04d423987210afa2f04a06930386761aaa96bc7c926e54ade23987191a7a2a5400752918f4a1e841b587010fed339e3358ce6a49b4ef43e18c13229a1f0c9de9203a49a1eda81ed03d1351438e3338eeca157156c468503da40601642e88a210b5643620fac1f51439361e14f8d86a00f2b1c572903d18053e9637390069cfb06b4736ce4d1af938ee36e84431bdb39f48714d7d83fa07e413381cc996b15dc535879326912cbe3df93709023189c73643c98996180a111c16702ca01920fac0590b5615b440887591402274c4f289a9165e286c6be8d431442088c65a8d59128625044a3894910d6230443888dd0fe6)))) (q (q (ReplayFast.packedGroup 6 0x354450d89bf12ba059c26d890a802b0a6c02c849b0b5602442a683191a4a0052216c9ff140a26ec7588a02802b073c5108a0113a628346a88a1b137e250c4a2894707ce136c44e8c6111ba18042168dd32812005224dc09109861f4c24d85491639126e3c084c30536016404888cd0a9a14a4710849b05560c2ca024e218f0238aa466c4c325691e0626187d301220a6c02c85e30bbe0c3c45c8781007a126c0e28e350a521df2261c091098638842a48fa305560c2c84888cd0ec6191c9cf8185233d3e8e2a48fb89c43024414d80590bc6177c71085291df73e8c5544e2189860c2c4668cd58cee1dfa466c30b119a1dfa261c091098615245cd44c3861e130c048829b00b2178c2ef8cd50a9a14a400f8efb0cce38827d1cb2315e93bee01e81c520660bba66ac30f098634947104b9b861e3352261c29b0122130c5cd8a8e9c6b0bb41778761056a0adc1d0826f04ee4cbc0074b9b81220a6c02c91ff038a35041558acf1a7a49d2261c0590bbe189c36e8e34853702448fa829b09861524510849b17360ab42f887631fae4c942d592fb2795336618a8cd897370acc048829b0fa631ec314862b001e027c45c830b1f3922e61878cd889870a6c3e991f5012222e4261924b09362e6c50f90310a5e14cc20b8415210a3b9676e8e1fa1a615f25cdd1f50536130c24d87d31f59130e45c91f505361f4c04887790efa19941798a21173616ac8a889490fe628044c88379055a17c45b4876312ba18a432484c302ce4a0477d4b9b81221de4332852f0a6639442be8b691db922e614d92b48f030c3c3c0449b93a6485c9348a0d261e3b9214dd1f50122387c089829b0a92388224bc52b07aa2e6c9f7429ba3ea387c04888b90536125c2d5849b141a288498791511adf2514296cc61279a286224dca21261e2b1490b86711f45125e29992271dba028c2be803921a50a6e45c8e1f23ea168c04882b318f642ec14d91ff071a35bc296809123fe177c00e8c7b22e24d5c85887732256125c227849b203935be6b7939983160bc2858c45307a242c29abc38d282a09b47ff5171812247fc159867726ae1de214dcc7b056614bc1ea800f0316063c9cc8417261645c419f824505354e6629982b30cee1de43bf879705ca0cfa85dce1f23ea0c3c3bf86711c4338844e94afd85660e3485d48b993a647d470f8091117238849d4831706be4e642bc8afca79b286c4bc93bf8d66301a9d4c52f082a003c18b939986be34d2710ca01141a485c510930f1c414d5e53585790f2e08341a2531d931e264c3598994a637163c5358b950de206ac32e52fb928e237450092e19436495660f89bea44f14bc29983d323f73b742be51f581220ab46a08b510ec634f4970800f108203fc34d8af10bc64c2c01e8f5b043638b47f9835b08da503435550eba13a003a818ca210b5640c286acc3d2795434613581faa0631e1c9e6892e970702645c14e25a0623892857c2b31c4a0c44818cdcf0bbe4c2a7d6c6710ef13df698d912a9e970acc63d830f1a7a18bc007872501fe027c1c78af11d0f2c8c1764d5f8a9a389404c8c7b0bbe40b429a4d439d0e4bfa60ecc1d0f452ebe941833e9657274c5068a1b143e1b145d78bf2812302444f24b03a6e200f2536c1ad244102464e98a6d0eca07d492680908897503c01e4091812229b40ef844b165629b40ef844b09f2024490b830b16052f763e18a78965728345108a191322287c90e86bb21d52c0e5008a21143e3e5445f89411c36351c5954a6d93a6357c22580910eca07d45818d432496485c27c8a6d14362f740ba8a01141a28644c88979143e4ea45d883e321a224dc49c82a318c223743f08c07162a1c1c7d64bdd94da13e46af844b01221d940fa8b031a86492c90b8bdd062e3d2c5068991143e4c741aa835707d20f8c3fe90d105460a843ec4f4b940228644bc8a1f12ba31341448e5d9eea23226f1d00b20612f766af844b01221d940fa8b031a86492c156891500ba2f741a482d1178206c2536c76503ea2c0c156830b212a29b40c5876294db1d940fa8b0307222bd403d830b212a357c04882ad122a072402e8275164e16ac5364d5f96061d940fa831513a6357c6f1871187221c426afc44b01222c0c6af8de394021d940fa844b0122485c5818d432496283450d84f91432264450f931d17620f9c1f18935127224ec86889bf118223743f982a305422c2c2b09359162a1f844ae85b5101a0bdc0b394169b370a8c3f04d5f8eca07d415683912346357c110823d1ef9357e3b281f507222bd46a1924b242e0ab41a391f924e23e5c2f28b2721821c0486a8a1b141a26fc7748a009a870ab41af87bd0f3633245358d9b048238b47954b03889602445818a011abe2884925930f0b6e1e844a0894515ca31843c393df14592c0e581876503ea0ab41af80090b1e29ac0d18f2a9607112c048876503ea2c0c9258a010fa6357c6f18a1f0f0e24bc55e8d429bc70ab41858f9d122a42148178f9725060b3e16783449abf1f4c90b90ae9a8728842db93ca9607112c048876503ea0ab41af8f4b170a350c57e80f71e564a0c7ff836b1bc6357c5008b03062e4eaa6afc0910896350c3b281f5055a3d2c5c2835f15fa03dc79592831ffe0dac6f1939f00ba357a6f1c9d113ae27744ea821f12dd357e5f992271161356e4ff8a051406) (q (ReplayFast.packedGroup 6 0xf461648113002a3f741e8840100760e8c3cc85810b0a168c6b44401802a044c20085810b0a35a462585a28e8f197c3e791c08803504436a8d0517290f4632f80150f9e00e401b877907a21cb42c2860f0dee1d321e8d411017e2e52164c1130cbe00543e787790c0a005408987cf0cbe0b2427485810b0a35a437b8757048632ac54d83d108010b2600a81131fba0b2498487991e49044e00a903d002a044c2c085790ba6173c1568ff3121600f236fc7cb1ef9168e0d78a36822700542c186df13a6044c2d1924b14424e149078943137e28341f392128b4719042d182bb0d361d8a2d1c00f0c5a11d42c084091236238c3a5841e82271d1c00a85830dbe2884987924b143e044c1b59158822731ec3a386df022600542c18a210b460acc50f87811736003c0c7818b068e0bc47a5941497374c3c925801507aa0f5c2be8a1b0f0e24dc6308b9b180e25e25cdc30f24e20bac9868f970c264d023a3c0150b060acc69e8641001e03fc3cc857d08e64c2a36fc0150b021d1c3c08b9b0dbe0e8c01d8c4b0e791b7e00a85810e8e2db418586df28413fc631484049e970c447cb4f2596da44c463d4747802a160c31385851ad23c0c97f92e916da11d43a34daf82660ed267fc659049619523c0c0150b060b243c08991143e33fc697cd2f1b1328843c3892f157a2dae9878b6a99ff005405f85811ad2190410a8cbb801e3fcc7164b03817e03f43cc8ce5001d02fe01b8039017d1e0600a8583197600e43c08a21261e2c0c1b587a312822b9450f85810b0a35a43c58c4b00f20d2415681af05ad32ee00a855f149600845cd831701b92e6e00a8b038b063c92525c3191a491e0601c80370e5603f431385851ad23c0c10a92e903d10b2607e82b3071e02467788d68802b024400a85e100b2292c2a492ed0a66105c20a90130f7a1f0c8608fb9007a0e4c5748cdb0f321c047fd800f05722db485e924b0592028c3c08a0d143625e450f8a19180e3a5448242c98a920b245cd9095003a1dcc6fd4a4b812200542f08a4b0f8636246d787789497024400a85e100b22c0c5258f4b1f723fc49838113203a0ab45af8763014632ec55a8cff001e13142be818519b60ccc7da82d6a03b2c0c04880150bc201645258ff1260e3d2c0898fb9203e4bb414d901d1ca2106418b8d350afa0ccc9c9501f8a9a1dc40519315098a2ad27f8c091002a178402c8a4b1f722c0c01e839315d2336c3808ff09f7300e453d839526e647aa7a5c091002a178402c82cf012200542f08059164e1c045818f4b1fe1292e2f087bd19263df43db940f072242cc54b84c114952c0e04880150bc2016496f8b6d1f7240bc80f8b02a05f024400a85e100b24b7c9dd501f96a204d419c8af0a03b1784976829b0a66106483f4fb9a5be17847d1c3931e4b1e6439e4ee5922a1d8c5c291a09d0f28bc3628a169cc74eb43c34c3d987a1e8271aca1f067e0d24715c9d3141a286484089be8c23190400742c981320c447438dce83bf0a440e281fa813f306c6a84015802a077c04f80590b564a5a04fc015013e19ac048854925ae1dfc30882ad1fd60c5c3b182c92162105c20a8e250936044c50f86310b56178c01e81851c560d247f984eb1bf60f6c86a8a29178e285a715c2ad1e5603dc4854e25855a1d8c320800f01fe1a6c2f19143007a016c675c2cb12150b2618b82ad0a92189c2f886290936003c2ef85e301fe00f44858ff3059245825b6c62b2139242e79283448d3314cc2978093082a3f5c87546118122027c2a480150cd62cfa04fca21002a4b5c48586110122027c16782ad0ec62db434c809102260b3c156876325ae0a6c5e08cbb0c6206140c78caf11f21dd43bb849d092a33863ab874d04d60a5265dc3d707aa292a5b6d3b90d3316ac34c490b8c22024404f82cf121616ac510869994024e144ae901f0f49191e8af86aa8c23024404f801525ae153418b877f0cbe4f8c15686411a7a4d1448a42cf855a1d8c857830b0c8e42440c2800f0c524e7c9418fb5059d027e04880150cda2db404f4497801e028c670409f944200543368611013e024424b82ad062a41c43b18699022632bc0d4819f1fd218c401483d707aa01e41698349143e292c2d590d494974a4c2be4699803e0ab43b18d411a7a1a62485c2ad1a7a21066a087630e4b1a6c0074699801e210407f869b15e2178c591803d052207ea320c2b91cc518463e48cea892f027c00a86990122184418782b30cda31ec7a5877f0c322e1424b87250a7240bc0c989d3141a26fc50f8a1907ce1aec5d88a4b0c811c961878afd23fd1a663e490028c230c3c1598e24813f0244485809e893714bc2999227082e3b9204fc091002a19b48388611013e007c931429b8a5e14cc72891fa813f0acc1878c7b0c5218ac00780ff013e1c9402d930b0bbe426200aca21002a1a6424d829b00b216ac6a889490fe632ec50d449388aa114c24984f49977280498b897922fe257234cca210d3202442a6801509360a6c02c85ab062e1dfc50d8d5112921fcc4a1886b262e25e44c889a905ea0a246d583b900f6056c65d4699802a024434c8e218cee2d7e18b8b5e8d3302442a68b69062e1f4c3bf864f0d31005604880151217152458548cd86f20b7a3c0c67120e114a64a982f7130d130e33383151cf90056500829b002a016424d85ab1442) (ReplayFast.packedGroup 6 0x26a4862899084d700dc13587b30f6a4c54591884104d20e5c1c9836b12361d8c47c85550efa0b0432748f98b12287c53b88f91351246e1b58393072e09a448d85891fae1bd451b85550efa193c16582cd260a455a51bcfd70b5629dc5068a1b140225744bc9065137d246e2c48c5b170a217450f89a911c623e650089e512ba26446988e4291c7007c261426b84d621062ac8b688c9f1de42c4851f0c9e2102135c58912361d8c135855510ba1de43be86f501560b0428f426b923600dc38082771ff609ac13888f90f6e178469d8af50ec6162453b82ad11c5246e01b870104ee3fec135827111f216243db85e10ec23f2c51b891b006e1c0413b8ffb04d609c447c85890f6e17843b08fcb146e29de00f831503e606a48ab4a378ec2341c47148f983d223e462d491b8aaa3eb2057c0af12b923e65c2885d003e23e433390cb03ed23e62c48edf11c5193e3bc864f0a3d238e4d48a1f14360d3c6988a190d6a25744bc8a010512059ca05485d8cca2ac2420c6f5015520a62f28aee8f031f2c3bc4755a34224523a5c57d023e329a3a2c0fd072a00dc15685d28e774abc0b7471b939e4d544eb4719846e1d4236fc3a30ba51a6e94183448c8f27a491e85228ba750641a345cf842a1b6c35445a3946a26641bc873a8a5b03fc296455d84220d12296d37d18950e061f389b6812316348b68a6b0b1e1b8c10a8d4280b3005404885d100b2493400a80910ba201642c183810f8a1ecc3808d63150e1c8490b924b143e16042c28d6914363ad451b8193035214b44748b388a5b241c49a8c07189a25ea232c31715410e0600a80910ba201646b187c50f662a1c26082cf8afa03fc19c855c859300f4062c30f15f902ce25e844c8123005404885cd00b2151429990e10b0602cc156876307aa031420b8b0b059e0b244c88a1f1a5e0ab442042c98ec62d449f88fd6818b00542e68059055a438472885810b0a35a42be8ff301fe4af479540b38b9a151429990e10f9e32c43be80b30536031430b84e9205a1012059c5cd21c232c4728857d0f9e151463d8d5f205a499c27486168123005481e80150122156c05987cf162102ce38c852d01660dac164838114421026506930f1ade483a1c0c52d01660b2404880150b060e0475384091fe61bec2d182411c5910262c0801487031994156871b0c563f5c85090ab01fe508c1ad81af12164be2164c0150dbe0e0416485811fe61bfc01393230f010b2615682c90c5e18b400780ff0d36173c2e9803d1eb609bc323890a81671c6400a84090a5a024405984648e37195c32a81a7035e0fec7f44465855a005485090ab0e7a002407f8ef1284502ce23280b28a5b1c6400a80910ab62c9418588d10e360dac547924b0e7614b4510473b946a2854516897f043e289a38dc0150122156c18588d1081310242c08ff28e33005477a80908a5b2d8c90743d18f96287a1c0c62727e60b269748d6885771e24296893683d30aec59d4091802a024481e418583fe09e2089cb030079024608980151fba0b2404882ad030a1c6c13882771c69061600a81130f9e0b241e8809104a23f740c2836b04d209bc0f483810e3213b43a28ff311f208949828193143e288490b8a0d137e274c55188e511da29dc55e8acd126e1e944f28b0709f217248278ea90ffd1c6608980151fba024416483d10f9e06141378381237a3bf413782ad046e38b43a58f2a87034b9441485810c5a32ea0f4ccfb0e9e3fcc47c8e2d004e1e020c2c03b083e00542048349070206140f44381802a10247f984ed055a0e02204c2ad187e0cfc07b80ff25063caa1c0c03b083e00543e787550e9a09941c08e3483d338ac50f4185843616041c08ad503d203fc0c243818db2344420480f707020612375cf97068d06163fb88e3001d02461e882c9022600547ee87cf21ba1bac156818501221c641d187990b0216147f98baf146d1c6639d80ab0072107c39688290b02238c7f9800f264635a2048c01502261f3c16483d1030a4374375809109da13a401e8ff3055a03f41a285851ad24a0c10a8c4b1e5502461568fdd0f9e1c6404883a30f321d1c3a985810b0a35a43c0c24b146d024615687cf007202440a486170b0216146b4855f0eee312c51b81a327b9024607e82ad01211c664148581259e3fcc3a98d05252a0a520c2c2ad002a4d04547830b212231ec0c28ee48dd70f4408980150f9e46dc37583a3007203f438c872d017e20a400785811ad23fcc9914719855a46d42768ff3068a43a41208d688dd7005408987cf23820ab41e882c91fba1e643a387810dd600f468f87191dfa35a43c1c07919d11e061568cfb0e9e3fcc05986fd1dfa092c7954747852a08ec122833e8dd700e4581872c87a3044c00a87cf0cda217400f83d10b9e174c01e8291062a1e0c0fd860b04ea1d521e8c1130dd60a4401b803b002a1f3c336885d003e1de41e887471ff607dc3a5c24b1ad11d1e307875487a30a4400a866d07a11bae00a81130f9e19b442e90031fba0ab418a87830dd60e8c3cc8caf035235a2375c0391ad2183c149908288031d343aa82471ad10f463e7860f0ead0b2600a81130f9e197c16483d10b9e174c200803d0e8e3d6c134826f16621d3c37588f88e8f1d1c07b8fb50dee33a401684ed170e2cc23a3c2ad187e0d1c7f982651661100600a87470225))) (q (ReplayFast.packedGroup 6 0x451a58fd0fb143d2c0e50d92a1189127162e885ab01b616244e24a91923e239c9084a2793da2f3c4cc4a15a4962b944798a1524be32945488e5a942b28b45138d851429267648f892715ca23744ce9311141227b42fe85fb162a059426ac4d51b6127169258b03138a281c5158e9d14612c0e3b3891f15ca1e1c5168a091242271a56ac6b31ee52a86038880a951b0e4c994800e950b13c43a84a37a2ae161c2bc820d051e13c438c834288f32a7c23c8e1f0052431a471c1650769234657288e290170ab494e835b047a0d12177c16712b50b061b68f0722fd0aee4058a2c81b70aec06d85e1153a0b048e590ff22523b7a160c0db0bc2463429f82bb28060e4463d83d52725036e15d80db0f861f14177918b11a22a3c16044939dee124a468c55511a219941fe918f215a28da392c2b31a0d0bbe177872501b62a143d58d4c950b036c313876305761ef43cc8a8d07ee2442177c2bb06161c9455082bb01b62a141778a8e950b036c3e182bb0f7a1c943cc8aa116061dfc73287c50a322b548ab802b004e13dca03841d1a3a003c15b8e691f3a2a7c04d869f15092b5606d87c305761ef43cc8aa116061dfc28c82bb01b61f0c3de879915422c0c00f8b1f0f8a455c015802709ee501c20e8d1d21fe2b544888e75001d2c0e33b82ef00c12a8606d87bd05761e643e1855906221dfc33b80610bca179c3d787ab007a071455091568f330e44a0d47258576036c3de82c10e4a3984155830b18fe18a40078071250a0b4c0d7866f06d11c9615d80db0f7a0e441598f251a0e1e62160c8f905810f663b083d885df17942f387af007a071417782e9056e34ea160c2bb05560c2c3b18b850582062c0078725038a19bc53992eb27f11c960e482751ef23e7469d87ba85830c2c1558aa91dc20ba215dc0db0f7a287c16080db0f861ef439285e10a7e46347dc8b031672126c8e58699082a41148d9803d2496003c5068393042e0ae466d833f0e020d2415d4b398e4a178429f88f905352c0e5748641157200f2392cb030e492cc650d8c8d12f12c462ac8a4a96070b045b680db0f7a0ab447c87630c5233347eb80a9169d1c9639282c101b61f0c3de87c5105223e4925891b1a62286c4ae8a0114322644506897902ce0a2474a887f120a4d4ca0b8bb91dce1ce4577c3551ad52ae62f2872108e64c042be862d24851c9647c87249053190455c8ae9105200f4316872126012ae601c93708e4b0b04558872490532ba4666800f007a03fc4144ab18896455a471c4db11ae180a392c2c101b61ef4156876311c62ba43208d3d199a00f42f2872491c7036c3e18a1b1a621ef43e2924b12ba25e450089e5137e26440b382890026020c5e88ab901750b0647c82c08c97264484789788583238c03080db0f861ef43e282c10a7e2a74a018a9f093629c43258a1e94e3189c694464b8a7e246c85f801d1bf633741ed87630c323032160c0db0f7a287c160891b01b61f0c3de864a858329c406d87c50f86202c00f84c3058129c606d87c50f86007c4718a7115621eec030831515aa00dc8f591a51a82073256ac7bb00c22b5409a84c10afa30ac8664ad5807a3fec8684ab180c20c545588037234a455c9e281cc9563320c1cd8b232065238e47c88e29543083c14682789537003c036c06d0a3d29de49c8a4391ba495247cc075062e4bd42ac8317148602ac3bf48e381b61f143de87c30b5617843d588e31a9a23e2498d0c5110221ac5e789e491f323e44d88a09133225944f68167179e37f443648f994ee26a447c893094ef202c86486c513fe256c4f1864f131d24c64f0898d134a25645e7834f126221a2538c2c1101528de2aa83fd1a52161c81584f50899238e06d87c50f8617843de88e291fb39fc5e748e391fa192c48d88e291fb492c50f88fd1401246e2aa8b0a91fb26a447cd1b12075202e4b08995140a27a44d6864f9e0e4312325ca1f14360b064ae897913ca26a44c88f07211d036e06d82c10c9e192c85a830f0ef629cc030464f81b63df4a0d864f01b5192e16080db062a2fd43be80610bca179c325934d0f690b0606d82c1216a202c78c87b6901742d41cc88f910161eca47cc39914e10b0606d82c11efa506c327c64f1e861eca327c721150d0b0616085510ba2491a160c8f901b64d3c160864f1fd6364c00e48f99bba17849e387b28583036c1608c830c9e15543bc80610bce1ec41cd826f22ae161c2bb891909ea1aac3b0902b089e08dc1258b4a8c9f320c06d8d41083e193c31388fd2595193e16080db0cee1de432587b3246e1c8c1cd90cf2582053c28d919a8c97179c3d8839b04de192a135ce9104d61aaa325d1570aee246428d86ab0ec2172e12593f48583493406d8b5d1a42036c5ae85d123061c5c3da8c130c9e09bc13485cb1c8909ae748864b0d5d036e06d803b0bca304c3db87b3098215f48ab826b059e0ccc19d844b05811fb62ac8f1288970c548d642c18b121bd414c824f0326287c90b8a1b0fda2832135c0db0bca304c9288061236d036e13580db0e5245343d940dba49a0b042ac8c910b1209ac8a680da858309ac16091c71a421eda160c26b089609ac32782c1279e0e6c3d8904a858316242bf82c08c9f2a2c3da85e7073509ae420857f04d6460c65b92890e3e47741348ca30b12197c160ca1f262224ec3f98a0112ba) (q (ReplayFast.packedGroup 6 0x1b60e3820d00da0ff45c28c5a80db071c047820d00da1984158807122ae172c148406d8bca179c0e3803d0012002c54685e10b56162410680db00da4fb40f641c78bce179401e820d03be0fe41f783fd0bce17942f085ab011e162406d871f001e0abc10b851d0b16455c147820b0b96071c05587511e0a34dc2228fbb03d9077e2f385e503be00f2148c1af0cb9077e337808f041a077c7eb86f718b1077e1068a4d0bc234ec06d85e50b56023c2c481e703be07b41558c7f072e0bac20f902b05e6007422884cb05221dac5038a310bf630cc9884291923e249c57288dd26222a120f6c1ed04f326bc51889eb132e258c47e931083db4fa492441df872632c20e3c397038e09e20e0c397038e0ad417840fb861a006c0ef409d85224f02047c57f03da083406d81c107fa0fe448c8a27056201c42c4882900c21bfc550874b007203ec8ab808f00b6146404e8493136200723a5c03d0e421d2c8ab4aa183da24642c480db0e46325a37fcaa10dfd289e0e081ed041a0fbc95f491983da17942f38919056201c401e8723144d2a86126824b185d289e8ab85770b9635ca48cc1ed041a07041f7800f0bce1794317803d0e4624624d8c071035230bc954834913621d9c50389af1462258c4cb91950f1526c648f891d15ca296c3c5926b0827289c4d841c183da07042c4915701b6104c0308cbb25a9104e2c481ed15d2104a036c55700d91bd601c84732199104e0f68ab927ad07062f285e70826161c27a803d041a29340f685770dea455c2f285e10e464d2448c8237049618b48158c2f03811bd68ab858b0c4e428c7818df30e464b9a0e0c1ed041a036c13f8a73001e083c31782af0381107e1cb91c88827107c0f6c57f01b6287410681ed07fa162465741ed83da2cec5c380610be2455c0d78cff0cba18a411b8b4a853312f41e98e1e849f47ac0a787ba83db2cec0f68d55055a455c1ad8cfb1a3a341401e41ef834e3f920f6c0db143a08340f683ef07f2455c28e92ee83db0ab41068a4d0b121bd48ab858719f607b420980ff154107b6156835b1a3a08440d1803d049e3fd494e829903da146c0f790ac88270ab48ab835b1a3a33ec2c380db0b122cec1068a4d007a472c209800f07aa1d9c64b891f124e12ec417827f035246b494e935f05e601749168c871d2a2f5a68ec3931e2d341610683fd1fae42742094cfb872a03f47784ccd82ce0bdc7d04b3b999a083467d83fd0b5616245268b3b0ece247c572938b24d630545044b3b8af2455c156835b167533ee5c38ccd81b62872657c3db195e2dea10bcff3042d32c61568d06995f492c4738ae50f0e48fa5c3c589170d323e5f88a0c975f063c3b14b75890a17ea542c5fb141109fe33a8fe6841b036c50e857f041a036c13f871703ce2a1401c858b22ae161c6888df909e21d4411d8245048629845a54a8584fe2dd41068717175e162c8ab8d11150a1d2e6fc803b08e61d2c00786ab1ac201c47d89332950b09fc06d81e7007a083438b8baf0f7609a42c585871a222a125bac20d175e1c5c55c8a870f7513de0d78df284ff32bc658827f0b122dd427b8b1e96eb08342c480db007a1f5c85c44f7975e083406d8c970556399469e92c106a3003c34f80fb0af909fe06d8767124a318448f8ae5041a2ebc6578cb109ee394c01e812d00c216244df8a01143626a44f284db1d420d446368c970c4e323c3808eed0e661cdc5ba89790d96103413f87fe9977189c67f4ab98e4211cc54a8ab889ef2ebc10684730e96161c20e84f71a392c7e4d48b1f132132c6657820d0b1232c439093d699632ebc2c480db192d32be06d820d006e2ba42c4803b138b1f5c4e24baf975e083406d85d10bca1c5c0f3858b22ae161c2bb8d1109e23296355823b0ea12ebe06d8baf1439312e1a88f7521f92ebe06d85890ba208342f285e70fae107c4e2c9a9007a2c7c85a89908a5b0c24175441f95d229ca106c57f01b62874106841f0a5a01842c480db138a312c50f49c58fae448a296c20d055a1d8c2c38ff30b12455c20f80db138a079c54b852d202a3bbc14d851b253a0b4c0d4831a8a5b4e1c5b6852d001e18a41fb8cfe952f0e445d749c581b61f5c64b8fb90f6e0e448598a9725ee130429c854123f5083620f820d00c216244e28e5318972df45a7d15726221e2c96e81af0c5618a41a48b4a938b2d3c4e289910ed64554615c30312b92e6e0d790a8841b161c8ab858b01b6083428c851d055a3fcc674880b253a0b4c1ca839123ee06a40b7802127d514b607f852d1d5e15f425a875104760914716420d81b616242c391571736079c10683911fe630ac9c3937f0cb930ae9b6876b24920bcc7f04c0da6862862106c0db03ce107c5d782ad1fe633a419f8075041a08f411d8211003e406c8b44baf85662c9c778871f0e3a473a5cdc589083e0ab45c38d550ec63f5c5c3d24b21e928de1a4925e924326fc5008921143526760b08fc4883f036c50e841f01b6079c2e885e50b0e13c48ab82250b1616242f085ab14e6094438f828f146e1d4437b899d0ecd28de2e885e50e3e0e4c51b4b3b921629ca10bc2b9007a085c543833e883f036c2c4841f16752d3e4e28a40969730bc0074b3ba71e28724e2c91f15ca4e4220fc57922ae179420f8a8727c1107e2f085e5083e27142bb8da90bce2a3401e4b398626) (ReplayFast.packedGroup 6 0x286a222c6270dba4cfc535432780b614840ef844503ea280405989a9143213e42908251006e00ec3b381c713224f541cb82ab1ff60c9a0e3c91d14b62494630891f05f20db414f8ad705be230c04280870c42188c3ee884d149e06f426981c6881b0aac193c27927e20bc20bfca1b04a2016c29081df088a02cc03081f502fe1c8c9ea8a01045f13e43b3891d16ae24a43f98a5b124a318448f8ac7135228344c88d8305f20db414f8bcf15ae0b7c4ae81b3010e02141178523064e134c20684b11b8a1cdc4df897904f6006c18981fa864f0c9c527417f9436016c29081df088a07d4059856d02fd09e615582e927fa0bc20bfc4f90ece247c47988e704a2286450089a9141a2f0c3598ec7053e0a9c4c893d504f21c040bf442d855a0d7c216449b89ae504a222c393088a09c47ff4445872602cc3dd441f8f7e107c1348b8f0e9d10be85f91d6885b3474535441f8e3e1efc3dc43279e6e0a4a117c5b50b7213e417c876b123e24744948ac714b61fcc79b8a4f045e2f3c20f422786960ecc1138326883f200c40d829980ca2eb2149cfc50fbe0d2c1d9422f8ed624a43f9892518c2247c56389ad134e360c70e87df045e1b245f8420d86961f7a0b7c3d3219902ce2f385e5016600f207dc4f905f230545208bad123e24744938b0f158e2b945ab88dd198a300c3c585050bf6019424283551b2902ce02d805900b617840b780b315d207d4106805b0b5617840598ae903ea05bc2f285e7138a079c58f81df072e28047498935182a22d44608b0f12ba2fcc6fb876b01f60c248d1805d00f6465a121cae71321085e36e8dec82df02cc65a9112823328643b3891f15ca313450f40b380b601642f0805b016607d408c903881f72f8c17c830112ba264407d897882332cbc12140b3943a090c059811903ce41dc0b785e70bca3f5c53292dd042e3fa2106cb7d23e1046602d85e104862cbc08c903903e907a6723891e823328741218b2f0bc209442d5811913c226dc4f68767123e249c57288dd0f1617f41aa8161099d04660ef82ad0726016c1218b2f0bc2079c39785e70b5641dc0f4876b05e6409c1c9826d04ca42549248ac3023107a648f891d124e2b1c5728b5711ba28645008e77143e300c3c385fb16ea2b24361913281670e4c059416f8e3e0e4c07f81e9187e09947f984eb0e31048e5648e76823300842b1900d02de04640908123232e08341a0424380b6016450e85e104862792148c1ad13220be43b5891d16ae2be4189801b1cd9090e50c8a1b0b56077c121827989f21d9c48e8b570a4a01ec155839705d60c245008c1512b9090e2f081df0b561d9c48e8b57124e23744928c6104f20944121899108461d9c49388dd123a2d5c4928c6109f2280457c8e850522134c3828dc50e6e25e413d81ad0cd20c4c804429189f21d9c48e8b570a4a02140438c091cee293c4068817112e01942078e791701090e27c8e770a4a28044c880871d0a26fc6e9840d04861ae43ff42798bc2279450c8a1b141a016c2f08767123a2d5c2d589d31bee01ec73b840b123e13e449088e7242e2f0c1ed827917d20aac1cb82eb083e0c2433a8567003a114a13cc3931d2a02cc50f424389b610345e8899d0c01083602b8d3683bf016c4e9418584f606120e3c7051b8904064e18ac90c8d03c66a289d6816729ac2bc8a88811f10b44e7406d939e2fcc4f0405b8afe455c047806d0e2e162c6888df91e9e04042c380b3001e03c4158807100b6036e0a987ba816701b406d820d011e079c059871722ae162c688803d09ce11cc65240b38202036c106808f03ce01b42c387170b1200dc57493d50b16455c68880b31e9e2fdc14790630c321d84313857b0ea2003c0e3807100b602a4526915307b6287c1798a1d0ed2247c4738ae5244a18fc0c98c11185d071e29e852f0a6610bc86f410194e601b404791570aee2fda059cd1126a101b603680db041a023c0f391570b0e02cc1fe83ef0a3a4bbc08082ab18fe172c8ba81c7266a1c743188a9f21fe4e620e3c08f041a4f543dd8751254a139c01e410180da455c2c3820d01660fbc28e92ef01b616241fe81c700da455c2c3820d01660fbc28e92ef01b6023c2c4851903ce040499a871f0e3a15f454f91fd12560bcc50f8e2f169d040603691570b0e083405983ef0a3a4bbc0808c830f75040603691570b0e083405983ef0a3a4bbc06d808f03ce040495287ba82030fbc23c8e1f0a3a455c2c5816f190200f47dd85cb051e11143a840b3a2ae162c06d808f03ce02cc37b82908167090c1068a4d22ae01b406d808f03ce077c63f80b30e3e1c7401e83990f6e1d04080849b2055040622684510a3600740d492a88167023c10693d50f760e6401e93ed0b16329c2738a4d22ae4334080800f053202cc0d184510a364aa400e41df81b61624121820d149a01b40e3c1df038e09e2121c20d149a161c8ab806d01b6023c0f38589055a3fcc54b8cfb1a3a077c149803d0e3a090a149d3870521090e1568ff31a3a00f42738293253a172c12187508527017428d8457003a4ce414982f30ea21ac43379249144a281c5098a3113d6258c4cb8bb1233a3332337c91f124e2b9441787872459126e29e8eea89270a642be441384423b8a0f6c3950f7502ce27380b283bf083429e849a838f492448f891d15ca296c93593110825)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c01e81f501422ad429981ed00b603b40ef8253082a244417582f304bd094e296856a83eb02cc00380e3007a07b407681df163d07b60a9814f09262ad20efc0e30166094a076c00701c602cc2b18cda800f016c0f681f503da001c05980ed03be1c8409a87b30fae08be239872100b61bd42be8bc101ea344488b41df8166038c00381df01da471c113c7bb1ec21eda0efc0ed03da2c7a076c0b301c6001c0f680ed03771c8423987bb19061ecc91b891100721e4c2be86ab0f2e49047d882d681db279407680e3238e001c07681bb01661edc071803d03be31fc34f8793267a29aa0efc62d18fd06ee05980e3052103b60038e3b000e02cc99581ed03be01842b689910ece247c50089a9053e13e448e8b57088a24a43f98a5b05f22b5c11381bb01d9089e1178a1a81db26a44c892c9141a0be45638f3710e213e46c180ed07c6300a076c29f05be02143f18279107203b41134113872204d408941ed83da001c059850d0e4211cc64b88730afa1d8407f92b68a1b2a1c0f6941b000d10ee390843b0f6507b60f68006887711cc5358793042a1aaa0f6c0e3016607b43908091950e00f405f80fd19ca3df40078797087602420f6c0b301c607b43dd87b3007a11cc2be879326050b8680c891e84f320043fe87e10a1a02141704007943a001c3b341e980d6319a019c03d17c60e64296895c800f00cc00381e8806700cc00380e301662c9c1c887b70fae1c74129c03d0e8a03f40068e1e8067001c0198b1e823306b432e403380662792045c08b05c503ee26587508067001c0198a1b03ce02cc0ef824301f626641568119200e247c3b59249167228ea08cc05b277103ee00380331436079c0ef82430ada287c5008a1905f21dac27c8bad123a2d5c222891f158e300c49487f315ca1e2c827878706aa1b0407d8801004a1f7c2da8819114e293c64c83750232094c30c900684a724a43f9891f11e63dc434a806504a63a5a08cc2f90af20964151920b077100ce08c8007943a00cc00382788ac73e0439444619502471a13cc0b3080e286a003c9e504f2001c019435980ba49b2003c0b30e5e038c5008359093e016c4e989a900c215b43b3891f123a2d5c0038cf714d61e4c5cd9048800f23cc4738a1909f228347638bc31d620a9c15283e30fba001c3f08895114e103c2308e770e0e16e440643598e520a46812803c84f3016c071803307221cbc0598b2723d609e2140c76318e615f213cc35f1ffe2bec07b80ff04f24ab40c381c7847a0882019c033143906f60d6831305a100ce0198b2f143500ce50c805b016606f403089e513a628043b3891f158e24a43f9891d16ae296c4928c6109f226a44c881c725920a7c17c84451aea00cc3838281282e06e479b8ec70e6e17e44bc849b052226fa0dec1bd13c90a6614386b90e6906f62f2835f055a28f402d876f123e249448e8b5713a6280427c89290fe63184563831d0e5e1e1407180b31322158c222849f037a0a6479b857b0d6e1ae443c8fc507650a661af82ad06d6178457d810902ca3cd407f9353035a481a0dec4f90ede24745ab844512521fcc52d892510b2247c563835f055a0c743c280b30e021c1c527880d102e21dc3fd884f0f760dac79b8299037a47645868359047246e48ef8016837b25e40de81ad05420b4453a831312b90a663b7891f158e24a43f98f3709f2247452d82dd05c60a8c04182988bcb016c39789d3242e0d7c15685e505f228e498e9069131d179627c8a0d20d6064c8268f688bc313e42228375149e15ec35b8da68af71cd43998f391f8915e633f8bec8ac71ca40f6803c8a5b0aac04a852c850b1ae414287348a1b20243ec8085095d13ae4d5836d1325139e9e8898e88f3059c4a8443d832610b602e8f68864f273c52989fe81c7016c02c80e282ff002c27340e3943a02cc216817f01c61c8c27540e3885a05fc059856301c507de01d84790382003a0bfc0b3064e286c0fb80b3007610b419380e30e464f540bf8cdb06d609cc1349237016601843b3891d14b605de500899105f20a7c16f807b156a14cc20d81770a9625e4586895c83ef10b44d44177887a28fc0fb40e394361d9c50c803b006e02cc216817f01c60e5c9ea8ffb220e433422c8701123e23cc6c28a0d022f3f5c63f40e3943628643b3842d02fe02cc071939b1352247452d891f10e200dc01d8a0113220a7c17c82df00f62ad429981171c3e106c07092410a960cac4ae91e306922c343b091ab05ad045e005816e81c7077c128856d242e26a42bd8cdb06d624a43f9891d14b6247c4738a01132228342bc829f05f23dc48358fcf17921c1446182dd1ec605dc1f1850d1bd61f843fe80e302ca0d3408b457b83be26a490b856d0e024b242bcc91d14b6247c47988e714022644506829f05f23dc48358ad51f9e2f246c282dd02ee134c1f18d808acf26941b6898c82ff05fc4f2442d872610b4574817f13ca336c38f857889cf1054896417f943a05fc05984e70ac6016c059817f09ce274c2b38061143e15e43139007123e48222bccd57099d159e05984e702fe158c2b34577853e3c822b3c17f2599158e38f84eba7aa2c7a273c0b30726139c38f87ba8487090c9a544e782fe2ba47c444cf94362cdc50f44458b723d020bfc0b3064e05fa20fc29f1d8d0c9e38f81e7083d05fe0bf8445064e) (ReplayFast.packedGroup 6 0x307a2aec87d157a22044358d511bce2332249c53f09262b12295c2b90ab9124e66086710a561e5c0d4935f089616243e587bd092628846e592fb1aa1158e99c802c8a1b14fc286452b8a7e0c543be450d9dae2a7225dc03902aa2cf48c644938cda1f246ee446f8d8e4162233c1af005910fe21f802086c31e6c1b08cbe88a3188c461443b846e460206fc2ab062201d42ac908d0efe07740f582e90876037a222c7971e0110ee06e873a84fb301c49e8c5682c70ecc1da827d02c510360aa83528803127435543b7965627921a9c5ef000e17d21a8c49d0b4100be003802e85c3125422742cf89f613e44ef429b84fa0dbc74c42918976131c30b42819622008412fc077062e156471f4253852a0994134833e84871f2c117c79b03ef165c77c41f58c4e1b740fa84c50e56394421941f58c4e394435341e78bae39220ecc5011ea505de3d587ad02b104d600386af031a358488a803b006e45da097c52f0a6a17a42f58057001e00f43918d2a8227189c781865b035e069c663911a81db006c3348e7c80b7277491c8a16800f016c02c800680670bdc4b14007943a044c00385d1006642dc089803301da001c2e889171435045e36d892d0e9d03b6089803301d903fe0d7865681db15b407f8117025e42d407640ff822e4e8a019c113000e1f1c3e0803302ee03fc4d691e7145903fe089803302ee03fc01d8039026a0e6c9ec8c6c82ef11cc39080070ba22a546b4857d1e9e490a019c0070f8e286c003811302ee1f043cc89a901fe001c2e8817b0066247c572903b0d8a4f64506417b8e464f520bbc0070f8e044c50d80070f824e8c2b6812f8cfa287c4c8812f02df0a7c4d4412f85f21da449487f3123a296c48f887113520d3c1b68c4b15ae2f349518329065605ec023812e822728740bb81d9022605bc609938c822705bc0bb81d90226079c076c0ed0079079e4c89037148105de50c811302de07640bb940f007a286c00381e709d21c742004177800e17440bb81e587221eda0efc2f91321076650c80070f8e286c5d3816e8227001c2e8811303be076450e41df872e1eda0ecc16f0f0a2c7c08980070ba20e4c3db416f943e045e2c180068227287408980070f821f1c01b85d103b20e5c9ea870104ea441c08b81f7219a05bc22c80070ba21d9c48f83531429045e00387c70f82044c0ec85d1072e4f541388ee3069209d484a82f3143e441c3b4891f15ca045c92f41d99432001c3e38a1b000e1f0450f817782ee2642089c113000e17449ea8275072e00dc01d840c8227287400387c1163e001c3e087c7022627a44f389ed131205de1708a408227016c00387c70f82274c2e88fa30ece247c48e8ae5242e13e450f8113146e4472089c29d0fe903fe00387c1143d03d6102832881db179c65440e38e3e4462064c66109e1001e02d8059000d030e9558f2a816731bc8bf40939b5a0192003c0071439024607e8e1e800f001c05980910126030c8938cdb0192325c07680e3156a342463240e38166449c030803901c6016c20b84bd083212dc866857d153e24445e08b9501ea1bdc3a8865d052a078c0ec82ec81db030c05980070122449c66d80c90126325c117806100b642f40768ab51fc602641728467096a077c228801d178244ec2d486fd02521d440f282d881db449c66d8c97045e00e425e8176819302cc00380910192030e049809101c602cc061811301fe2c9a061c093012202cc07680c30e420edc64b40ff8e3a3e22061c007016603b404980910186336c3db871d0fad030e05982cf16da11bc06140ed81260244003805b01da1c842398af1026a4c1c54a80f701fe0cec0078d1114c103b60498242818702cc02d93a6812702cc00380910186024c0768e610072038c0fa8b8d160a32520fac0b3000e0244061809301da0184730927b00b6105c20c852b03be244498d83091f3903b659382b309820a02049c091000e02cc04980c9a24e320c66d40938186024400380b300722db40768ab50a5e024c0bf854b25023b74535858d1015024e00380b30122030c0768ab50192024c39e41bb937e39cc4bc40ed898a12f41678cda8187024405980e3018610ec0dd40c380b6024400380b3150200e406180ed224605dc25e84b5173a2ad429780990ad6500413f4177a7da4332076c0b301860244003805b01c60e4459384c5156a2c14535858f01321e0a061c091000e02cc01c80e30186449c1cd8cda8187024401c80070166030c97880c980b615ac14d40c38122001c061854b27b5030e0598091000e016c3b3891f124a239c44f89d301da2ad429780c901860d7c15682d281db016c0598a81011e102c129409181c602cc01e80ed012205dc1cc822683bf016c2b5913682ef03b4071803d01224f4c58f40918166038c01e80ed0122077c91b81f50166038c003803d03be0e640768a6b0dca37e40e68091246e054c55a841b03da49244d489290fe6247452d80b301c6001c01e81df073203b4048923702a62ad420d81ed230e0dac030932b1402286c4ae817702ce09ec1dc41df81da38ec0ef42539436430c50641df81da02cc0038cdb01c6024401e81df1fc611d40fa41df81da02cc0038cdb01c600f40ef841503eb4b046a0835083db025c79941df81da1d9c02d80b32656102c49289d3113e286c4df8a0118be2832076c0070166)) (q (ReplayFast.packedGroup 6 0x98c3d2420990b61f7407482089167136c7524891807a176c85b46138cca237c1fe885d1fd6184c22b48378a8a1e02248c6ab09221d4c1eb84e908ed1ea64f192fd134d1b6e64187b5098e1eda1cfc03b074501e62998549205901b61f3895080d7266403687c90f7a1f2c03582ad06be01e44b98b5112ba28844e98a0113ea4c3c0b385b10bfa235c46a8889157a3b343d480e10db501e641b899900da1ef43e5806b073e01e402e895d1442274c50089f502ce13ec2d888b280f3266403c800900da1f2c156835f1f4e00ac01385a0873f224403c899900da1ef43e582ad06be01c4617853f09260e7c9cf928307460d1401d8055204120de41b89e4917b0c2c1694837906e22f44b9c07906be30bc0d78cc0917b0d7c156806b00f220dc00488bd05a20b4c0d78fb516a2449245ec06b00da1f2c3de830b020120de03687cb0f7a26646bb80790f9201ac156835f11220dac41b8a0b13fa259c280816712e6277445e85fd1336236418588b51e3525ce03882d3061622f44cd489180f20024156835f15f601446748fa6906f35dc01f8837001600241568071185e0b4c7d38315061600ac125823d101617ac07080f9074600ec23b86ab1ab626c44b989f912c222444ca497397be25044a488890fe627144b989c78a0215c24e2c21f22fe256a4d8c95f13ee264c448c501117920de50085e1063a27d47c189431282251c460888911ba148c7428bff162a15c42b785fd094603ac1e38167106e258444b8c01081d0406510895d13ca274c4c888911401030e4ae8a1b14022d244df407980da1f243de87cb00d60ab41af87931332457403c8cc10b3a112c10a823d04220b44007830b02021d8c68b83d5231a4eaa03cc0c3030608f40078079087e262e314876280f3003c03c802d05a63e9c24c877324b101b64c5806d1333162402c498b86be1e6c24e892b055a002421f8d0f005a342c02890e4887f009c0948fa680db0d7c3cd849d12560ab48ae8241198200b4061812903063e9a035c2ad06be0c5c7f082d105a60164039806b012a08f4016806d093a1e6a036c2ad06be0c5c16980731fc20164035809505a2060c11e87bd00da040401b82210dc6003c316802d00721f242358c2282030ab4081890b074630fa04ac2ad06be262a036c7bd14420ab41af831705a601cc1688fe100b201ac080823d005a060c00787cb0f7a10fc6bb806d012a4a0c06282210c5a1b8c23586a70e02266461f836b0f5126667d4852d02050406156835f1ffe0d141c78102812b0ab41af831705a601ac0398fe100b20b44a0e8a6d034e06bc378800f0c52123c7ce8095020630fc7ab836b1e5e1a9a036c31706be3f8402c87cb055a0b44169843f0bc21ef46bb87c900ba250c4a388b51182237403690a114da069c50089d31f3a145c03d81010a4a45ea036c7cb062e0d7c7f082ad05a20b4c21f805d1332250c45a806c9333250c45a831706be3f8402c87cb055a0b44169843f0bc21ef46bb805d133227345f989de887f15345af873b013207ac21f85349333251c46e89411112250c45a82ad06be0c5c169807300ba0b443e487cb0ae203841a29283047a00b424c84950bf626c42b089989363144407849a381ba0e8a4ccc01b20e5262e8b78ffe92ff2af443a8f44925b307c5a08c0492570ab41af879b15661bc4379811f2556069c8924921a12e380c6f841e196be153439d90930132078421f853092330d943cd4917937a1acc4e048fd99da274247bc6c10f0d0a5e5ba850e845f1f041174247848e0a5a462c57509061e1a45dc82f107e02ec292815b0b5614da44acf8b0b7e36d2448c0831eca386a34ac5b70d2921e62d688bc8c43009c10a912e8a07140c31088c290ef1df43bf866d0fa521ce24c851e909f0aac8a3484d8d723a7a418c0630a2120a67ef87a08e770c5c1558c311b9e052439d4817a26a35b23ccc49905ae4aac28e85a08f07185c3aac12502d91d2e1878d248e8b08dc095862d09320f3c533802c8da70fdc11b865a80072b9456384fb0f161e1c2878239022a12243f380251036224447b86d300ca000c02290468da72b1c27d850f091222241f386d300ca011402188c30d0a458a3a1c0030086458c76684ab8956118a3a0cc5b0be2101400783f702251cf66dd89468e33097c47c8eef0932169237fc0270b49191e4ad89f30c8e263a37ec203065108361a6820c8deb256c71c92248db70dac61f46c78e8602f234fc98d12b22f3c4d2404f922a013c3aa46958d2a2d6a34dc96512fe28244cc89fb138e27b40b381d90026020c4624695928621ac460867f99e61c9a26ad36709aa27f44c589f3134625cc4dc829f1c820f9c45a886b113a143c6ba91651e9237c427e81b91c65135627d816726ce13542d885fd11b2235445a8abd0a1e414c9e183e7130913564c089b31392016c009850f116e22ec5638859113e20c43f988d71be2388c14d91b902be1352337c941128e252457288dd0fe6413c3c385fd0c060ee424382330b6216ec2de87fd20ae25ca323c1670b62313c8294327939e0c9c287463f855a1f241af879b16264aac08f869a8bf3278427c89ce8beb384c00385e08bdf40144cc45eb868a0cfc0a78f5a8bc3178416789ca8bcf13b467045e586f2262a2f0c2cf19a117464aa8c0f13c116e601d82948b6b19b456245798b62) (q (ReplayFast.packedGroup 6 0x1f2600a8a1a8eab251c379c8dd01850d8e66086f31fb50156159839103ca1ed426391eb0e5245241388ee3068e0d8c02a81028e5b16c4510463f8cbe32422ffc5d70f65068633381a08a6f04943aa829089ab04940a4853682db388c537882a824b14dc092816c892f17a487b42bf93fe280c3598a0483eb0afc313801502261ef43b881f516a231fc297853508c30ac47ea42bf9642118429f877f057e2d42230c06b227107ee333907103f61184006800b19ae152420a830f0a5e14d40aa849688c307ec314866720e2007c33384c3062a213a0fdc1fb08f5068631581a0856f017463341fb83f6070c00782b716a20c3c66b88b90f7a1184249801500b2199c83889bf12ba27d450d8a191442136c0b385b10e0617fa0fdc66708f641c400a830f19ae007c0fd91a504d23964883800e88f7199c83884c3062a2a52230c667106e280215ec45d1d9d072e2d58b5c802b00543e488d313a505be45a80b1980a283200ac50b09aa072c23d82bd113605bc31f80150f9a1cb450683e70a1e22c40588a5b13ee277a00ac47b002a1f2407189b908c23dea4dcc47b0f92038c0b782bd0a1600543358b2f12af159458e463f802a19b40e5863e82df005433681cb0c7e05ba396c99903961f2430c92170dae1c5c6dc416f913611ec15e850b09aa072c3e484650e5a1b6c19383d90e2e485c50683e7016205bc4c8489b802a19ac4df472d8f9247cc18b8465057a266400a866d0556038c1d78295169212543a9871d064e4f24296447b802a19ac4df899913ea11ec03587cd1442280460288b1157a1bbe5f389a889ab266426a86468ddb28dc4e646479bd227d2293c9b909f626d226ac7c911a51246214850e837306e44bc447b8396283221fc23f048a1242205c039006e1cb21ecc7b502ae1eca193c03d06a61c7c545423782ae1ed204dc09b001d00563e487790ef60bcc00a86ef198229ac0e586d7172e08dc58986ed061601ac53c8b67064e1e7415e86db0bea10fc23d82af0562003c90b829d107a2b3441f8a0113ca274c8f6852707b6102c1ec4327a42e2a7c2a484d5064e0a7495581930c8e26cc14f899a8c8f485c4e9889b0c8e27fa26ac9d309f627c426a8956864f485c41e8acd064e28846eb921713e52a7e6bb85e1087e0a744f9c83b1286311a21fd2ab17fa10fa3abd05313e9183e18a82d288832a7c4f242499da227ca00ac7c90f3604ac3bc8249005a09143ab860f18aa155400a8b4884931f24015849514f233820e5c7c90cbe1b9c0e5877b0f3604ac122802d0932125465581e319c1072e373865f0f921d5c3bc879b0c1e072c0958c55005a11041248caa824b049429b4a658cc229925c9c26d039101b6036895286e30dbc1b8834b235d085e3138e4f042e1e625c7c6570cba18a45ca4b8d86e62f9c6d98e988fe31fc463b4ae9855e2ba25c3c0070faa33da5c2cc6318010d461a8879a870b0d9c1c24aa1954219da5c0cebd046e090a39ec73d1ab12df685c90b519412dd63de8dfe912b020c44a460d8a9a309c61880990e7618342994b5b80e638fa54cc00d0c562a625a7c3f50cb52bb63e5824315da2d2e1b386f0969336dc3cd4b41852a1d4259dc1f716752cf60d78cbe96771f045764b3980e62ace18482d28b43001c3e085a0822724ac36e8ab3154a04ac0894aed95da1e6a037c06f001d2cd637980fe965f176c8b94b2b8f7a2c7e3db87b523d62c1626383528ca34d0418591b704862c9484886510ced2bde32f91b695e3119c1684ae9855a0ac4943911a8893199c73e8d250cb2112400f4a718aaa29c2573c77f0efa19ac3e94067817602f4020806683c30aac1888dcf21262cd40f04a538ab61f4a1cfc039073d1dd62a4853287c31f741f087de8c230ab41a2407980f20ab401d821b12160cfc1c682771dba184416b82d30c821d8c3ba81b114a618b429f802b1ae6016423b477580760ab432087630a6a06c4529862d1c4a00ac23b8d728c230ab448580511a7a184203cc2ad00f20b441699283067e0d140a78ae7007901e6156830b15d24a0c10e82d70ec618b4007928100a20d043ba803d02ae01e450a477580721dd41d14ae9867e0d14544814f1dba00f43bac5e921721dd42994ae780a2046c7da81030a7e177c54791208a4f148c29385ad1a592b5e7f982cb10e52b0e1c68e8e957300e4958492185123234358892095430c545504ab583ee3af2550c5510abe1dc465f859906ca24666678918953f16fc4fa46f98486157c79d87b727921c8411b85970df12a5e02c806b0b3d2a5666b801e925b286c4df892d14192a364e18c051421290e521894695130d1419f814f0745229625088a4870b33243cd42298b6230ea104c58b00b104ee1c28b071d5a0cac194813b045208245274a8585560c2c7ce803702a6072476f4a73843a443a536cecb0f0d11361f7844c94cf195c32a81af15ed181e5c98607089d294e12581b0949b259c4ab889512a928fe3c38a34946f16c44e74a27937616c44e440dd81ba2c8a50ac15719391be66648ccf0df127f63818a2a93ef26a44c88bcf12b927ae88b87ba93bf268414f89888e670c246e74255853e1ccc39a84d104aa0dfc7a38a4e938b1b9c5a949b19f062abc7c54171893204ac2d240ed862603b20a5c01b1bb2026460b814b02e11a16342856e92e7306c993485b8f42) (ReplayFast.packedGroup 6 0x170450d86058d8a40ea2e0c34f126a24ec43587f314360ecc144896917b2252a281c7b919061352257c7b50f660e4c597437fa3860f6488c803c85f701ac3e280b9163a1b6c1218015165e1ecc65f86e50e5102e62a289e50c0a15443e280b9072e2cbc17d801506fe22e418786f886ff15443e280b905f6005432842fb8c0a02e41cb8399007a2cbc3e28ca90b820dac2a8855b0abe0bec87b89a9143e0dfc57284ce86ff21fc1a78a1b12ba25e417f8dd085f726a445c92171942492c50f8a0d13a640ec49a88e9220502e62e0855f1a4226444388d1b0a8a17044d4860506d61e742a885f50ab6157c3e2829f137e274c4ae88c3110228642818623017233644bc40b98106001c4fa829f00260bec53a886d105e20fc05c8f91095e017c1bf8b3b069e287a440c5510a8a17044d4829f0f3a17d446186191a3618142af87c5018e49144fb8b2f10d62d744408a1b1a5625e4089908f143d34ae3e28cd89a3728342a285c10aa2156c2af8007137e274c1f38d1b1a4321a44fb4d1b93a62b1c8f645c18b82345e0358a1e8b8318141ca8393007a1f1459787b30e3a286c2a2855113a627942a28605072a0e4c01e87c5165e1ecc38e8c13000e15442af879d0bea0dac1c887011a2e127c50c86b5189a27d44ae8991126a24dc49d85c105ee22d463087f31e6e15ea68bca1b13ca2be468d88be8c0b1f1430287b691d70f9c35d91ed11d6353a623c7c5277a311a687c55b0ce2483249ecc07127a3efa663c9910cdb1564188877f19ce19b40108cc683db32cc8e581ed0079341618989f2889b10542264cff8baa472a67dc5d91dd533de24c901499e70df46d74ced86123bfa642c5ad123e24744938ae516ae23743c58239111214042928c850bfa230c2b8813100921ff418f91cc99cb490c9594cdb8f8e32dc59787b299a313ec7d7445185421142667c5c920a1331e03a85591b3a097c3e78f0c99874ed450f4cbb965e1ee217ec29f05fa29220a6ccbb029a308a65dd369029a040a65ac5fb0bfa121c5de4a458a8e2912658c5c520bd0ba618582ab05d22aa40a99104995f054c0524cab8abe2da215bc2b70a212cce3328b329953034c6044aa78cbe2a9a653c84f18ce3934652c62924f132863e19002993b143428f443b8876378264bc5590efd325647c8058887f001c36b87170b3232fc2cb843f1d7922368498c33038a3ada1f6c3ed111a137a018c4fb0ae215bc3a180eb0062118a648c06317592b4e3b5891f15ca4a345694c87a09e23dc3fe83051903302c3d14c7386fa330a636c70b18cb0dec3d14c5f8b7a04cc2fe4c5b822a145a001cac700063cfa0a5c30d0a96052a625c7c101a642d4623cb2f0f6d30ee7818a668dfb1a4434987070e0a3afa1bfc29f0fc21f74406837f0df913ce27984b70baa14ba619c5471bb11096212850e986328344df8a1f20da274a617c7bd0f692e0e6df8a0082c70bfc0b1455d85b6157202ac00700a905b6031816c825f001c0974af98a422be2595c0151655297e4888a5e849f05441274b399fa64d9251bca37005d068600681a0856b0ad45c14ac385562ce2399c2b31585041e155873281e7001c4fa400f81e6003a07cc0f9001d01a6034800e80af015c007405180a2003a01fc03f001d002e00581068207002c08140a78016029a004c009020d308e00481028147002405140a5801202922f8c97912ba26fc5aa8a1a83d30aac399809921260e641cb8f510be207240f4800e9837105c2a58530982313ec2428b6e94e327ec50485ad13d923460b388d090f3140443c489180ba3cfa34dc93911ba192e2fe8a0088f724ec3f98449932225e478789a8856332cc29742098cca29c209ad00f014d034e85a83991121031e36e86b10c962d4415582ad018e11940f38c112211031e5a882ad0556192c3708f030c4e082418a84c3035a1124692925319b2199c23d80d3018e033416c8b110cb20474246813502ef1c8c3908177007908265a882af0562003c15682ab04123c0c36e86b1183601dc1fb851f0ab2155429f8d310d35306e10486dd0b3d305e1b691a8945b28b450289ad12c24cc48d44c138f8a30241ca839311211a6e34d878718232e9c49a4c098f8a1edc3da8723165d2ff64ed899f12a646a44e74be998b6474a5f1c5bf06f22622325c627080a192a5c6ca1b135227d44bc895d14020a245c6464b8dba1b5435886270c960aac5f4866717c52fa65fe87d319b22fa43bd4bfd97c60c540d684490abe3492325c6dd0daa1ac43138a1f283e31fc3254be986162f8e50f864b8f0e24ec3f98a1b0c9626a25e6d367245e2f064a18ba790d62e764fb89e484133c0c10486dd143e1ac45d28a1c973714cc29c854308352e5e27c8afe96ef150c5bb40958b624eca038c12919821624038823d012927e629085f70b5a27e490d4b498ec20bb40c58f9c93f3001c4fc4a9f80ea1d2254ace9112463f043534a8ba2d63782537c3671a6529ae2ac877c946f246433b49f380ea3c324f8c55515cd273634a895c937314fc2da491980b226e43388007133215fc500924b12321e1c49b8c611442492c98789bf17a6286a4dcc059139a266400389b9000e26644f28a012496287c51085b71cc527362bf805893731f4c6ee49199332287a469ce370c851dde1b287770ee2246244dc5331e0a035a415c5ab20c9)))) (q (q (ReplayFast.packedGroup 6 0x1c0464985ab017226644df8a0109b628644fa89e502862ffc50688d711b6199c4448c610ade1a04598414389b627d44f28dbd13a5020638081970f7a0f6488c803d093e30bc1c889a9192632cc2d580b91332104445c9001077e4604358842b03ba462423e8a1b137e28044fa89e512ba14040b380c311ae236c470888918c2397c5e88fc50102050a215c2ab17f20ba4052863118fd1046208842b0bb9181e8df88848bbb0c2c91a8676885719945064411832e1c0464987bd223232cc1ec86331e220c2c58e83850aaa1ddc84881b120ba029455443bf8f7a02e44ab42818026136c62689351272227446e842b1be2300460f83bf082216cc556425f862e156412f89f2832f065c9878a1f143626fc2ee86670042288400380b91402136c50c89790d6a1c1438382890fe2181c4ae8559062e0a044f9460793ea1ad432389d30f0e24d449b8939191222d463088dd07ca3cfc4268c1f0c0616cc08887fe8bbb065c50d8a37261e287c4df924b0bba485c5108a0d13ea257405c8a0118621e1c49c8bab11ba0f6c6008eef13c9177651080b9140223443c3419794362864332924b143e485c98786710e0a1c1c5108a0d12f202e45008c7d175624d449b893b11d231843f990230326065c2ee899112f20bd41448c8d177235ac0b2835726a517763328a0d18fa24ec3f9893911ba02e4338897905560c2c5ea82d5069217744f28289119232e44ae45dd85560c2c16a805d17aa0d2400389f5084616b42808bdb14da0fac4458b151011176e15980991b9e3e745a4821d2616306c8dd84bf0d5d17062a290e10a6a176494545a38f0a167a29bc05d08cb0d24232450380de4aca272c7031b091356658880918163b4a266c439035e3b6c28f82d307ee3f4a21cc2d508720b62257c7090b862c5a232c2ab1179113e1a48aea88731d843698fd2834b33041b281a4884318ac65241a58b3a330437881af034a0b5c3b08fd307ee196a0d2ccc1035e1674378851d03490bee1b182ad198216243c981af0f320b5c0d2c65b034a3292148c5ad1b3e3dfa123c5af099a17ea121c7b30f6a0e4c659416b965e480a092c545024a377495c877c8277447c94584030a3d0496092860921c104963e5854501ba02e40928b3f0efe2b141798591027605ac0e6cff300f105ae05c8545167e1f2c4c88ac5249636242d1413b932226a49b38a21143e0a7c87c8ad8824b151406e801f0ee63b0c304851f1db2049467d867705564ce496c81c5038649f2092c57f0b2244342a28a9d00f63b643e580b90ee6007c8908039006e19dc4ae841b089606a400689a9039a07cc13d81250e56091c43d86aa824b26449258125146a0bdc40b4125a61e0bdc4b98daa81bb15145b4831716be037477780750c2a18242c890f11d82463206ec54516d21f2c18b8a1b017204ec525816b00420a444d480dd1442287c12180c7024a0bec0d381af20fe00b423584210e021aac4bc8991069e07fc9ad4421943e4c9c1e8d0f912810bee50d854516d21f2c09d8a4b02d6008414880b901ba4d9c5108a1f0486031c17d83170c4e0b4432d8fd3091a291c1e6843321c2175439542fb86920da40d78df3047e1234355870120cd037618b809915ea424c55c80dc852315145b487cb143602e43068c69143e090e51081e7a70a4c3c9509158827704ec2a28b6913a626fc1e88a0d14360f9c5d58619080904ee05c8a21135215145b48b5f0cee22344c8829f13a6016450d89bf06e60f441a781e7141a27d457983e70d8a187c30e892f21aa234c55e886f0275079e8368a0c83973dd484741498d8a2832092cb730a6503469e5894310d64e1416f40b98f8a32ac06880b9241a19943e28aa7024a304c6048ca9018e189c6419245165e1352092c0d10172483433287c5154e05242eb81cb024a140c8f58536824b175c06880b9241a19943e28aa719f6438409284b70f05072e05c87c5228105263e280b901a21df4179920d0cce1994553800713ca27d44df8a19143625744bc85010512004c0e589911676020c50f81e7095e1c040a4937883cf26444d489f710ce35b20e5c0b90f8a2c720a4c907121a20b445d80bb02b60a42068c7c501721df418a920d163a119406881e7087219dc38f871d0e7e2cbc01e86170292311c0e5899081a30bec3e280b90efa0bcc687843901a22cbc39192170e3e176c0f38a0d08ca2c747f585c10ca2287c2c98243070a32fc2108e570b960a74461886917390bee3e280b90efa10e40688b2f04e21ec42ed85dd03ce001c17d8feb055a0cfc1a3835d02061086210860685f710e40688b2f04e21ec4156833f06b63b62068c439110209dc17d80b90f8a3e7c3be8881087228344878c13150e0e5490b84e5052213143c180d11436113c1ed8bab143d243e3e280b90efa0bcc6878f9f087222040f38a0d121e32a450f8cab0b81243e8598b1d190522063e287b690db09dc97144398f8a17fc21c483fa516106a21cc4390f8a02e437ccb1d132110e621c87c501721df418a920d08ca12bc0e54651800e17842c989ed0a0227ea0e5c9a9053e001c33b89f513ca25742808bcf10d2243c0e58ec688731f1405c8b1d13221f1425780b9163a48343be83151f3e119421c8a0d05e617044d48007053e27d44f289f7143e14044348b811d8d10e63e284af087117064d492c913ca) (q (ReplayFast.packedGroup 6 0xf20abc1ad060e231c7fa40bf8dd21972048c03701fa024400680bf055a174c0ab857d07ae1d8a53bd3cb144102fe04880bf08ea18b48ab821525fe093478e4a75871e174a4e6ca1f276a30dc50e409181fa29d42bf8a6922ae3bc40038091071e054c32092b30a3607542998a21139a264253aca6914e902465348039012229d60ab8d0693fb27f45124191843a0642536c6c30d821ff2529d07f0a6527164e28b868d3f1a7c4f0467f8cfe257244ac9e513ea22544ae49cd940227344f24a4b957a48749e54a358cbe1bdc53349fb94762eca069c717216a034c65d49f795523b7c9a08cae87332aa476f8399014927ce1af8ef306a1217e9da8c3689673f4c4f9441f883e247a115c14d0a6900060008e04809721c414f8a551a960e0c6d58389071612cc70280350096011c42f88c319960cbc1158e2693e74d1416949ed91561ec24b9c00316f51f167e9855700ea1f124abc6b108b21aaa487c7b50f664914659490d81c632ca469c5d518650ad618682b491a3196432e87610c5618a437b806f05ad231e3748d18917b18a463f48bb835a2a9432e488b8c5618a454d48878542366a442c3950682338c69e80f89103222476640ef843a085407c80ef08d600b243dc03700721774544441180b21042437c6c513fd05ae3e38cdb196e1c740b548678cd206b4168876118d5214e2108658909b003c0164817a11a06a476c48078042097a1f8c7bd07e11fc65908443166a1b7432a93130c2a330424647c587de147a07fc62701fd1ec67b785fc8f3308541a2431991ca24bc31e878903260d249104171863201d477f88f902e2147a3c6c667194d1d169b485388b4f275c36289d08953189c38b86a889033ae420143c38786381a1e5c02b004e169a1e2c3c50ade39dc24083cb09511cae15590931ef2373a38fcd3d24f1133628e85190999134e26985af0bf50b8629e8eef0a3e24fc00e9279005a105417046f38ece2aec39c469b8b662ada337c61f0c0f0a943fa45e589a61c1456a45c38a3e1d1420144658fce200441c87e107823d321dbcc5710a62d5209ec00d0c5e181a09cca2102721f4c02c813d0a92309c58e8a1f1402372c4c8895d1a624f2c1bc81670cdd04f609c80590fa60fc46bb85c3027a257450083b702ce017434d8465143d170e02c81391aee0fc45108a0113ca287c4c883b70d2a11fc86a805d12ba0ab41a4831705a511fe9cb8b611aa110463d085e50f450fee124895b131e3dac4f1413987e2288402c83fb143604e43d0894115ca3c9c50f413993a61c0c50f864713ea2834362813887f7286c1f889d3144201642fb8423143e25e44fa8a0d0b8a170c3628c7d126a24dc49788b518c221d46038c8d0e16202452788a909ba0fa423f91630c8e0fea09cc78714da24bc43a85710d8a1e1c4978abd126a22d43d087a510b61c2409c8a4f11420fec24083e308c50fee5d58515008638721f8ca2107e2199434083fb0822287a2f2cbe30bc90fc6332868107e20fee8db8a53167d0fc631380c70cca195c32a81af034e1c7c1fd802d07e20e7c3798ff3001e30fa379c6810c4e031c3328657035e069c51089a90de6287c354870127291c7e02c8bbb1f8d1bce4d481ff1c2a445476f8a1f14360d3c4bc82891226264221acfb100762eea06bc43501ad1b4e3328adc8d03266403590a115da19465c68a208c2b189c59086dd262619545dd83fb07e200ec7d886068a6f01d426641558f1614dc79f40bb82ce0bfc05d413b8a7e463429a815502751196232878a8c1b08fc35546078d521ab426084768bbb4c2c19f44d980561274670442b8f9e3e7a208c1e714350efe18a8d2486231f4c42e42818622325a128d27905a5081663b895a83e714fc67b851e832f1ef43bc4081a61e28840cb8a1f01021ef45b3930f143628840cb8081143e1ef43bc8701185e0dac64985ab0ef60f6405c8a0112ba01ac18583150db625e41a9917f0a921bcc442419794364c3c51080b91402001c50c89f50d6a07cc4ae819702ce27942d6850110f217f44c888d715ca222481d878d0ae226a41a480e1165907ce50d8a190d6a4c3c510800713ea02e45008081062e2d7c3bf89e50f0e15842d68a76832f286c35a930f144202e45008081032e41c44ae831519ae1e1c46889be832f02045af897912ba065c50d8979261e288400389f50e0a1c1c05c8a0101021dfc2a48281137d065e9878a1b14421c044ae82ff05121ad405c8a01061626440cb87bb06d645fc3f5887e832f286c9878a21017228040b387070b564b4c49c893b11ba1fcc6ae83bb17723b9c5774143a01617f2040d30f032e1c0451080b90f7a324c61783d90102050c1a9806b1905050e0a1819703f628843808c2f19261ef41b585ab0172286c5008b8312f2309c4ae81670c0e45fa0a1ca21032e1ef46138a21032e1c046178c93196609443de8243135202041b585ab017226640a18671070a07cc8c086b1143628644fa8a0112ba26444bc870502ce0a248bf88c710fe21f426c8871111208141068a4f01ce01fc4034205853e244c19582051b8e2e820f9c3510692286c500895d0892059c4434143832e1c045108c2f192632cc13482730b5602e400f867709260c540f9819313a626fc506921715461bcc47640818e0228840cb87bd192644646598081027a286c6ce85f5032e) (ReplayFast.packedGroup 6 0x32ac53c850b0f020aac1858efb014a013a3c0c13908121f3c655850b00b202e44fa84b194421e042144427881202e409c87cf0a1601644fa8cab144201b449a89430f16104411c86350d9e26fc1f391ed116e227c213904f196212c43ff4781881202e43e7850b00b227d46558a2100da250c1fd463584924f0a1fdc9e5270a3e0a036c9f509f604e428584090172288445a88c10a22143c1fd806d0c6a0f9c368805f00c620ec4c282a11e1110a627d8787126a22d4460850f08520fea3a9c9bf141a23ac50c47278d52439c3a9455b88824f2a215cea30ffd04e63c2850b081202e42ad842b161604e2193c99105ea25e2002c00508c63d3211bc7c30db608dc1934687982e252a338c7c30b4732dc24b8c9e8553039415445838d0619da075c043021a03aa26bc08118723032268cc05137d102628580590b450ede2fe816700050cb65bd89a8850b3d7476f427d80b227d20d0c5b1189e352a0b7c36d0a16007c17b91a9143e005413e816f034207e213ec2f706da46a43e4416f82de26fa0dac07d06960d3470b416f98ee05bc46c410180d6159450d81b5062a1df43de8100836b26a41b681b512aa26dc4b88c7704ab3a2c8bf41b590f22572090c12102e505b650f84091a2e1f242c9816d137d066e2c189f482db02e451089a906e619c43e58015170202044cc89f502da2c7418582ab0a8a066c66c93fb1f3a424403d8193136229341db897083371f2c8db8781163905b605c87cb170200540408a210ce205b43be8545178210420b6c0b90f962e044cc89f5002a020451089a906e619c4179831504aa264c4c3894d12d213ec144821f002605b462b827d128a252435c86b718c21fcc40287df0e6e0ee442583b710b213440ae819b036a293a12ac31501721f2c5c08015010228844d483730ce20a7c52a894311d2095414287270d0e2ae2142c95f12a63ac44ad42558172288417989a9002a1f2c5c0808114aa250c4a28c61128222244388373053e307418a899913ea19c441b883b02fa09544af894b1baa09f4142832c84ab1f2c5c08a190172288417989a9002a1f2c5c0808114aa250c435907500fa26644fa8941053e375441b883b0c461f744a28c61111221c412a8299065b135c19648379332191a3e4c7c9143d1e0600a8aa08d0f19dc41b432d9352039419686870ae90cb605c89a9065a0cbc1a49367167a2f52100c8f10fea1a3434782a508be116c1008a5c8ce31f2c6554409943e2c9405c87cb0ab61e043388665144200540358b8126ce102245fc945143231849e68a0c905322fc4608ac71286300c28883e3105132264a08889128622d4288810d0ae1070e658885b149d06460e1819096730aac9548bd5024e0ea458cce5717c10ba61748b3882d32c644048168856f22d415b4c7d98ce3e7254ac4770d5512ee0c081c883fb02e400386b1249607f4390872319664634728902d0dfe3504202911a83fb492c35880b9000e07f429f8499091e147c3538d410c5a49e20fec1fd202a2a520eac4bb03e618b431781d4897731f454a84bb14c531f605c800703fa00ac247940d0d4e10cc3908cb3007a025c54e4c6b94761da262ac629079e1952157c2af20811cc6398860293f327e45024c4d823a0532623c627018e195a08dc2ad224a0b4c19f811b00a20e540814c318fb22112609c5b70b5a208e0798a208537304c90f408d80260a6c411808c9827280400389f50b5a2792604c2f913292fe6886841b098a1a9a20cc41919a52f8e50b8a291f9e28ba5edc59b198216248b690a50a55222e1fe888b18b1084e2cd8cc10b12084c09e4bd99f9e28125e8c30d24c20bb253fc76914fe190a5adc01b06262d6c6824bcf86aa08cc6244bb9958e29f25d5c79b19920d423c4ce5d0f112e8618587cf16e632ac84846fb8d8a0a247bb4659855a0b4c16892830c2221ec7da811b1846040c9a242678e12293a0fec53f1a45033633381a1062a06b41df81f9003e033484591e105b23f4c8718659049a0fd406386fa83f306b4333831503f207f41338fb717aa35f25c6c16718691a060fd80150d010d4e1348ca2817b00ec01b8352817704a41b382d2811b059c17f80bb011a02f215ec20304020af257bc7c315ed26ee50d8a0113ea28642d686b50fdd193e4c28951136e193c4dd4b7b943e28044ae924f12f11c9e435872681a301ec06885ab1fd92dce2a887cf16391bae3758af496c314fc185874b117b22f45aac91124ea3e72542d279150a441259ac3fd08a6115c25b902b1a5112ee25d850c92270d3c4894b2b8ab20c5c29b460d8c1a445a484c55513c238c44db8add17a51ede061849b92122f4a222c91b002a42143e2844487b302e459587bd002a1edc85983d882c305940b0849a966314f41ea844d03e234e2590c07519821e5c5624aef8bd2472a576c03b0e3a2d0237fc02b0dfd2b764848c7695ab0aac6764ac58626476a55dd0ed25652ae64f18971043e279a4fcc9f913d11fbe26d87ef17a52ade9828f168f6f0d4c01e925d0f6d16e603a8313035a10e2278cce118aa16e427840bf87fe02fa556c551154d2a964ae89f510f22642261c4c31547198c1838ca68ce701dc210867300592a6e31393130cb525ae4c08be712d529d64ff8c0f12b527f663f8da105e20c1c0e448c7810227f2374c6290c564d121ebc2b314ea))) (q (ReplayFast.packedGroup 6 0x39c45b8425d839a274c50f804f143a0be4180899112f206b45db935e84930dac57d931683f728040e689d303ba27d432385b103f6287400a90a11436405c4df41fb85f20c0456d899112f20adc4a141dd839a016450e82f9060226444bc89c50dd2319a0e6c5b9165625e41808a1c836f005450f41ab828e02e4500800713ea274c0d5804f0536287c49687bd19e242120d5c9d3009e287c3de8c2682ab1c8c6594147943602e4500800713ea051c4e9804f143e1ef4089808102aa25748e88b7512f226fc5c28c2713c9055602780b9143e1ef408980811402286c0aa86d303f626fc4bc8c6318ed055605c8a0102ce013c50f87bd0226286c14d8b1f0bfa0dac47087f319b245fc4bc4147943602e45008b2b12ba051c3de83631b82217404089bf18ee236446d886b18c239cc4bc81fb11722e720a3ca1f017228040b38a1b009e274c0a385fd0c0631dc2d5829b09962e0c4df853f153a113473d8d290c564a020a3ca1b009e274c46c88d711b6215c44e8ae518c22cdc05c8a010c4e031c59990e3137e25e426d89208273013c42089d2825f19841fe854f09de3b6422b81ab0039033649388dd123a2af462f40a5923a296c55e891f214e06dc02540a382ca30d203cc3ff07ee0ff400380c70c4e1d8c5fc812e80db274c027c1390812142c02781550ec201b42af8317143603743bf80a300f218bc316934500b219dc8f081cd03ba2f42051c40900da157c18b877f02aa013c09c850b0f0a033432280a280f3102405c8a21009e4c3c285807900b210240368139009e037405c8a2104ba27d203cc40901722884027813900da037428580590492135a036c0a50272142c02c89f500da13ec13e850b00b227d418584fb027226fc0aa87610c321e2c1a48acb141901b6285805913ea0294027840901722884142878b181a051c1a48315272e01e40364285814a142c02c828513e909f649a88b5092228320a3c4090172288405281390a1601644fa84fb02aa18647ca894113221d843c58c0d069218bc31682d300ba3ed49408f3f11621fd414f89a9187e0dac7c189e50a8a051a052c7850a1604e402780cd014a0554314862b01460c2c5aa89e4814b142c0aa805913ea13ec20480b91442013c313930f0b7e3efc4a189411182029457c425d8a16178412e87870d8a270c4f483e718323efa12ec935125e22d455e91ed1f7e0e020aac50b04fa055412e8285926a22d4506813909a109760278155080a4e5a0e6c1cd13c9079e02082de839b27d4204855f062e1dfc05c804f027228842df847f039a250431a8f8319160de44c241cd855a142c57288890f163b341a480e10cb20b444858c3f03d6268a0aac0a302721e14285804f019a102405c8a2100b227d40aa85bf21b226a405289411f064ecc948836b018e0a120aac4090272055402780dd13c90556285805913ea0294285830b0f0a04e402780cd2122064c42a85f0814b2b1c57281548147013c50d84090172142c3c28139009e033451081e718d226a4579834f08f501b627d89e50b7e2be455793ca809f142c20480b914421f3c02c89f509f6013c553865f0a8a46dc036903f0ab501b620487cf009e197c8db877b0a1604e454c8aa7195629e405c86190ec2189c314806d0146029412e81cd19d64aca0e6cfb5001e1bdc0e683cb88ce4a7212ec03d07461b7c3a3800f0dee347a052c037081646d427692011fe62a2407c88d1047a4492051c4090172013c55385450f9e197c8db850b00b227d427d8a2113522bcc86c89350b7e277c41d406d809e189c3b0840901722a9c2a287cf0cbe46dc2858139153201644fa8cab144201ec8fb80a9006e054c2e9936713622792027c4090f9e32ac09c806d009e151458e8147014a028c01c85d9205a43820a3c5350a66175481640a5881202e43e7804f0a8a2c7403687610a1632ac09c878514423b7412e80a5007600dc816911f251614bc16b86310b560d243c5892f157a49dc3d2821b1c1102962a287cf028e13a4052425d8f9e29e402c83cb03610296816803d0b8243ca027c06d0ec210243e78cab14f2142c05287810616013c5a440a58272142c02c862f0ea501b605284090f9e32ac53c850b00da151412e8ba105560c2c25d8aa913ee013a12ec40901721514285805913ea1f3c65581390961073601585e680db029409c84090f9e29e46558b1d0822132c27684e9007a04b4036842711d2097421481cd242e440c5064429881202e451087cf163a104427680a509d200f409684cb00da09743c38ae50efa0bcc4d4936713220a7c56c425d8812142c02c89f509f61f3c6558a790f0a4ed40e689a904ba2504572878b244a15dc2f7425d881202e49b38a21160e4c9c4d484090f9e29e4214825904ba25e4489899088534ed433e872f11fd109e20487cf195629e43c289350f1630341a480791d2501b620480b90a1601644fa87cf195604e4510842900da109c4a1844110b510460528411081202e43e78b1d0a1601644fa8cab14f204e451081470ea610a435887268823102405c87cf163a1de4285805913ea32ac09c8a210e021cfc0a38411085201b44a141478f06176430b81470a651e0e01e85d50f05029601b803b08121f3c6558139014a151458e87c90b56438441f85328f93102405c8a21279610141e889a8814b00dc01d84090f9e) (q (ReplayFast.packedGroup 6 0xccc1a083490fee34f4126917913ea086c10a812b19823b640168a1f066200f419c92b3061e01ec876840d05361eec51086450f150ce669e939c866303143fb824d042a0ccc1a0812b005a34f402a8039273a0cc49594333849a03143fb8b511a7a085402883351f4d09360628fc3066600b419c824d1ff90ce67f98b448667127424786aa818b015406283390676053c69e86412486003c140833308261b8c2cd839f15290cce062833b0c820ce469e8055029e0a04007924306660e7c05c85a508d21002199c055018a0cec19c8d3d0c82490c028800f029e0a041998b990d5612748a7802c845308a450044138f7a2a2a198c30f01521564439430f8a7e21ca062c2ad1a7a0154320840518d24e749598153018a0a04187821506623e9a187c6110d5612747f9428194c63d6a062c6a50c22026e2478ff280ab0acc2f78055013634f4732858722ae490c10a8ff30689026e1858055133217bc003809b0afe27c204dc09b056601542f78763018a2b8456f915705020c3c1ea8b55232628da187c5ef00aa024493f918d071a1c92140c62b16c103162f7805505661d8c2bf809b018a18ac3148b492502015415985ef0ec618ac31492430b0e202c8ab40c58136015415985ef0ec602445a480c506d650540c58631220a0a043368a36818b01544cc8a1f000e2884918892f1819026e02a8ab10bdd0156159809b0722107418780c50e220bac02a85d3029a009c08e841280ab015450f809b07220acc20e830f05d601ec38880b91a7a050c9b4926105362cb41a489f50f1624d449c88c111ba35ec2e84055813617bc3de8a8b00a9107620e809b07220acc271812b1dbe2bd40a68b93068d138e1c882b31dc62cb408f814d17260bc220ec09b07220acc76f8af5030e10440c4409b8136345a188cebb14190b2650f80151442020445f93b283e7123c6914143856634f43209274813718dc3c289f5144217bc04d8dcb14021f4c6ce895d02ce050c4f285fd11b223544608abd1f16351c91741438bde18dc3c2809b0fa614fc58e409b862218dc51089f50bde0b6c04d8cc7140216c49da87eb11ae28340a18bb1127223745c4409b862218dc3c285ef061627c463d85ef056634f431b862f273a2a3c0f9860f0bda10747f9865901360b24689846909c6132232cc2b315ea0d7619992b28623421c3c28637144217bc1ae831119f10d7631b8a010bde2a8c2f7865f06ba14fc59f435d944227d42d885ef0cbe0a0431b82b3061639347ce807b150a3e5c169835d1fe61bdc24a864d0f421e94380836b0ea21bac13285d28c9b250c4a388c111ba3dfc2e84645926a24e446088dd1f16174231bc6370bde15443a5830b167e191463d4637941a18dc2f78b73143518de2f7863708963b6231bc6c514421cbc31b863313ea1d944f28979127a2a3c46346378c6617bc5b985ef0aa233ec0928cff007a0e3476f8efb04da109a31aca0124e6274a30bc62d16a917be2f3878502da2a5a2f3c06d143d015600a87bd00a9091e30d892711ba247c47988fb1002091c35e845b0e261a322ecc6ef144113066b886ad0d522a2426085dc8bab1c1c9f245238bf6148c2518cb48b831b5431386a918b21a9c87791ee8aef18bc83d428b851617f22b1c03927ed0a2e962828b0f0d157e2af881503ce019408a88e283cf01140f3455f903e2024741826105c513fe5d692db09fe38122adc2ab1df22b0c2b1455386120aac77c8ac315e10006583829f0002012a2a7c4210c9a4d8a29bc53d1cf5135e31586e924c20c2463e42c38ec23f4c1618b4e89a33fc49b444bf855a0c241c88ac3165a053417541d79e122dba00bce0b0f62005c1d881d6896301d493642858e2e1efc14287b4892318bc31686a5097e12f43a2861088ff1b0461b447b853e3ef2233c59d17b5057608e8c22816f085465f407f82ba01fc05b4443990e0d5474d44298aa60c2429b41858ed224a43f9891d14b6247c438836d030906ce1848afb1f6a3da20c2c29f069e2e8c6b6832903660612213c2b30bba1046626834688170dac75640ef84360854077803d08d2384442644098d9e1f7a1fec55716b503b633481ad039a213c076437786ee293a16ec90105420b721d7cc4d067d0e061f18637110e1fd21b1c76b123a2bfc56987fe8403230c1538200866f1c1c527418d923e222457287870d0a321202bc7630f761aa419b86a90d4e4dd40c68e5107ee015c29c43518db60f62166cae10a7e147c166885285bf0074332855507fa2cd4229841523c6108473d42cf8aae222a15bc75f107a20ec4328863126a0ca42b7878f03fe255a142c395072600f438e86d7150212fc35583310f3509f641a80ea84bb001c495835f055a2f941a883af13e64aac18992828493232c49a88c483bb041c4e541cd8dd24782017c1fb143a28040ee81cd0ed6247455e8adb13ea247c572850b1ab216ac90e802f15e6287a017c02f170e1b9c1248fa50a9618ac3148a528493110c5c741fb940242845958059137e274c4fa804f0b62287c03580151352286c26d873c83bb07341b59385262e041c0ee8a1f03f62874595806c83f728040e69385262e0dac08381dd242a287a0eec309055601ac1af8a1d19da0b4c16889d300ba110c1678bac839b28040e6825d03ba07ec4fa864706d64e141d682490b62041c07089e50ae2) (ReplayFast.packedGroup 6 0x3444df897900c2280405c80210e760c2c4ae85f105fe059c00986c681a326fc03080b9143625e4500805513524b240688a21028e19dc506812510fe220c5728c610c0a06ec5af8a1f0e0225744158c92824b0a2474c8b5f12b903464bc899105ea01544d492c90172286c14480611402034474c895d03f63882068c05513520a7c43e855d157a01643ab40b9802a287c02789d3002a287c010806100aa26a429f8719140225e44ae82ff017228843e18c170df102e617f80551c9626a2030c30f00aa26a405c8a210aa203443e787790efa0bcc5b9831713224d9c09480dd10d6250c6ac85ab00c2110206ec0551352264414f8fc881a3034406e855112360efc09289e481bb15fc02a89a902da02e4510855101a20efc4fa83731f0625045728a1b0c0a2832068c0d1027225e450d8b2b0172288402a89a902da0d3c1b982890afe27d47c189490fe60ecc17f895c81a304e40c18a1b0272154402a89a9017228844c8829f165634c40b6834f06e603740c7897101a22b6471e897a831f01544d480b91442264414f8139165634c40b6834f1e1e15744f241838aa20aac59f830b0d0504e650d818300aa26a40b680b9027228820c1c0dd0aa20bcc66a40dd82da1e1402a80dd12f20bd417f899122aa257206ec16d0172288406e80551352286c09cc34f06e625e437d8a0c81bb154430940d1827202e4510854500aa26a409280dd0c4e165476c802b09e64f6461d84f71322143414f80d10ee6133209cc5450f9e1be4094c055135205b405c8a210a8a0a7c1c180a99f0a2b6203cc0b9000e015404880a9092604e437f80790276503409485a5091e35049ce862d223501e629f866700f20b3209cc49316220752062c0550f7a0d42054c53f0152189c03c893f0e8102a629f80910cee065c57081d5027608649ce4091817201545ae87c30e2e08dc85c85c10f6a14fc659826f04d209ac722893f1a21020e0c181c680ab08a402a89d280d737d410340558122031450c80830102286c3598055279a24143f58d1680ab01ac4f281391046140451080a90122031450c808314361acc0c781391442001c0548a0100d6279402a8555208a2a920c7c007140201ac14d8a1b018a02044f28055137e26ec5e98a1f120e1ef446087ed15f104e60548a0100d60a6c04880c51432020c50d86b30102279402a899106f24ecc34a821f128a25744bc8c61268e2f4c4df40a98122031450c808314361acc64d8055132202e40b68a2116d60de455e82ad043e0c644bc408380d6279402a8991015202e42a887cf14420de45b4895d010626c4099c57f13e902a60628a190122005450f86bb00d6279402a8991140202a451090550d2a27d447c895c8153005450f806b13ca015400387c302722a92048c06b00aa02445108007017202a450689e51402051c31f85591549046e2aa8665166902a60488a2113a6283402781b7028d024668b805513220de40c7894303a201b406293b5165601ac04880810152279414d811a8123015406281d1276a01b459582ad00d604cc048805503a201b406293b5155a2804595806b04572a944f241d180aa26441bc8b63031d02a62bf8055132201ac5958894812302443b18b6d015218a4672418f809e015403580c5241e274c9e58a0d155a0a6a099c077084228d208dc8c110d619fa035c06b141a046c062818f0ce228841a0897900aa264417a8a190e1a1c3c9c2801500d6287c19e853f276a485c3f5886910fe250456c916505064f2c15185ab153a01ec1718ba90c7a18ec0e883b91e7a04cc1154341831e005450f80c500d64ed402a867114424e148ac433d831e0b8600a85e6831f345c0358a0d018a01ac90b85ef02364ed43f589050682001c3c2833d0a7e02043c3893511d218ec1ed851f0dfe0f2c5778a87000e0ab43b182e1031e0d0a1e5d3b5279a370a1a0c0c500d64ed402a8d8913210cf6062806b00aa264405c8d2f02d908a60278d16823701ac2f7833d140201ac2f78493067a14fc08d82ad02e1046e2f78493143e01ac06293b50f0e24ec3f9893711ea318403585ef09260cf41a080c5123227d450f822901024ed429f921700aa26441568b0b089604ec6e1868f12ba07fc17b816702360d241da836b06870d1c1278fcc82370c540628e19023508a60628081143e4ed41144341937217ba114c22914410cf629f8f9912360492187c06d02d901ae03585e71fe22db419e8a69018a0c3c013812b11dd0c3e1a09281061e0f2a1a0c33d14d249e4959433d8a7e2db402893690a6e327209dc53f061e147c20183cd02750ce62fd85fd09b611e2126c6b3093503160358a1f009e03144e9422b87c2293a062c22b049a1c04062864106720cf453492f3001e014492180f90d42298c19f834119d23b621a0c349144235dc1a0859b187a287a1a0d16d0b490cee28f83f30b490ce60628343049908ae12680c500aa190419c822b0676003c1a0433b8a7e24fc01380290c5a0fbc1fb83cf079a04ec21985350a5e162c76c82b1012e131c2f9422b8672190412680c5045600b4187833b06870cf41a0ca6918524bca19ec2ad1a790cee0288d3d0c5a11ac19e422b818a14fc19c835b042a0cfc1a1876114d24bfc53083d304550ce6126869708090936156824c86671a9c523846b127e00b2198cd23093a123c353424d818a))))) (q (q (q (ReplayFast.packedGroup 6 0x541f840b38156199418a891b19de219c0d68795015102be69889910156199409c8055135225744bc80af14360b040a389e50d02071a057c015143e013c16f89d2815701e409c80551352485c506895d0156264496482f7015e25e40598015182e287a059ca190102286c05993be815f01544d4829f062a246c66b80590c8e40444f240ab80f228644ae8a0d242e04e4030805513520c2c055891b19ae0164323829b13ea02a4607801511aa020450d86b31b1902ae1858a0d00f204e40308055135225e40558a1f009e4ed41a7878913a60a244f89183143502ae4bc8079143204e400a808114364f34637812480f301e44e9807900b227d4063810101b202ac09a80af19de016409a89f5015e005402a813d0db605bc2d5914b0f6621b42d580610eea0a6a0b7c13900aa26a44bc8a1b12ba4b2412a8c0e827b015409dc0610ca102be27d813900aa26a44c887bd14424d9c2d881a10f4a250c45a886b0a2202bc6d540c780f2016408080d9015604d4063899113ea018402a82f30a5234c427d8cd719de1ef45108d770f52279441493588203018406c807900b227d4055899112ba04ec09a8015027204044c88055135204e40b780d0827701e44e94135943e07440278528815701e417080ab0616015403c80d9027201849ec811b026a1ef450f804f272e254c4eb8d451272237463a41358efa2df42b2411b827201644fa8a210b62018402a89a902364dec4a18947116a237419c8a8c8237275c6a2873c81570aac185805500f201644fa80d90272018405480ab0bc2031c54790010f7a28846bb937b128622d4326807b159e2bd40e283a1029e1d8c8cd805d0a22274a063c0550cca1852055c30b19ae349c54740a980c201544d48a1f009e0d3c579893b0fe6024466b8c210cd61c6a048c061009e01544d48af31272237409c895302ce0a6c2fe4079826a01e406c891b003a02a408d809101b201e448d8d310152018402a843b0f7a031c510409180aa287c0489183015624d49cb40ab80aa2e9a048c061012102a603c85551236036402a89a9041204d44c88d3101560a7c00a81bb143e28849b380a8826b01e4104891b151d02ae06c80790aaa02ac090cfd319ba10542308aaa815701e42aa8d4101b2246c69880611a7a4e7428f8121026a1bfc2e580070156071a09ac05522763e9a090c05501b201e448d80610876162406ec7bd0ca101e606c8079002a037424981f51a8219dc547813b15c2086493c40dd80aa01e421d87bd1442005406c813900c204f42c48d78813f015451080611799024614d809e80f3037403c80d9024204d40db809115ee2a3a0dbc13500c204a614d813912f226fc50d812912b904d650f813900c20a6c02a8cd917ba04d2090c06101ba0a6c03c805501b228840908a79027b1d549bd40dd80f2036429f8adf163a0c5405c81ca80f3036403080790fa6037409e8183017104f602a89a9143e01e4510806105360f4402a937a8243018414d8a2100aa26a406c8b7a813f288402a93671a62027a06eca2100aa01841798315061602e4063d3670536027e04f80dc80f3287c06c813900c201544d4800713ea1f0c063830b00f2193c15d89e518022e9c46c40c78f86018409080c70a7e04f2063c0550efe031c33b81a9033e06dc28f8e910932503494d41b7858e1c7a063c00700aa031c313865303e64c4a09ec7c301b21dc409e80c70c4e069c0d7865515d22fa209eca1f00c20a6c09c80550269048650f81390f86015406c8061024214fc3b8829b188e04d69cb893911ba0ce450d41218f86001c06c806100aa06dc0908077027a2f5416880790ec23f4c09a800b02ee248c198413d80ee001c02a9257058a0da469e8fef047e04f493c41b7887208a206cc06100aa0c5c06c81b704be325c2ac8075165629ac3de821f004207ac114c2d924ae170a10fc075062e01543e2913e836f03642f380150355056e0b2899c81b304e402a89a914420364595805913ea16c491d80550272288406c90a11656016400a8a1b13ea16c4521937a81b3288409c80d9192a4d1c4fa85b1036e00540ad81e196421fb20b6c16d13e906de18b8061143e21dc027855913a5037e09c8a21192a27d42d8934700c201544d480df02da005491d416d827228842d8815b925a274a06cca8f036e01544d48a2100c2036450f829b07a2354206cc05526ce06dc5108061062e04e400a816d143648bc02c8943128e27d46bb88b511ba274c4f28c1f13622fcc2fe89bf00f601740ad856101b106de02a89a91442018418b813916be309c2a681e1036e1f4c4c893670cee05b414f805913ea16c46a8894110e2222410f86e313a613ec2b78d8708b218647e386a70d5a131c66e81ff25062f14194421f804e01cc53742079332245c2bc89f483ab1a3c15e868c8397287c09c8d311322018402a89a9145a1a1c0e58af283a3287c027806100aa26a49618bfc838f287c027813900c201544d48a210fa6377472589528377460c05c41b780c2005405c854915cd065e1558915150a3e720c7caa907320ba20c1c061092614fc43b416d900e2cac222413980c22802094c72f20ca051c5064125851201544d4917f11920dac1b98349069e3b7c5108bd5143e12ec13a8c2e81a302e401080611402286c4df84db01a21cec092895d11b231d2092c857105a) (q (ReplayFast.packedGroup 6 0x27d451d876d20de247a00dc01b0102086c38b86d50c4e1a9c04f8395007a11c4979409f8036020438b86d50aee189c35380ef013630fa04ec56f16f2232a02bc6d50c4e015a00dc6270e2e1b543538081000e006c33080578cae10d4408401b8e2e189c36a86a7003643bc03c8459010247bc3df8057000e27d43b3891f15ca22242b7850123e1015e00389f514e21d9c48f8ae526ba2bcc6bf401b80f2189c38b86d50d4e11640408007121e1efc02b809d003600ec1378bbb0f7616ac04f85410661027e00389f50ece247c5728889135215bc27d8af313b5006e38b86d50102189c353809d000e32cc3dd801b17764dda00dc7170f761b5404086270d4e027400d84bd19062e2c2469376813b29ec2bb821b007a32cc04e40578e2e189c040809f0f764a7c38b809f0f76469c36a86270d4e02047d886570cb6198402b848c813f1b5438b8627121e1efc03c80810b5632cc10d8767123e2b949358a1f182a4d7200dc661000e006c24584b518aa11da00dc54b0ea2099411d82950036115422b84171775027623884bd20fe14e2040c6d5095101b63e380d2807300e41c882b3000e01b401b808105e20704136833f068e2f8408e8102810301b401d80390722001c213826d04e2425459382f30b56020404c85d700f2217c9f3408180da001c01d8391084e09c459380bd0c1200dc01d83910566001c7c3914904e2109a036c2b3000e0e440368081175e0272040c5d3013e0eba036c01505660e4417582f3139a00e61c882b301020bc401c81891dc609b40e48081015100e6159839101020bc401c818704da0cd42e9403980720acc1c8834901020bac1798a1f002a2c0c50e403985660e441a3811d01020bc400386f7015202ac05781c9196600340c0806d1ef6197401c85390a6610c420d40af802a287c040816b06920acc1c882eb05e209d459385ab06122ed45038b8d12c502ae0b582b307220bc405581c904ea02f459340ab85660e441a382f1000e18ac0c0806d02a23dec32b40a985660e4418382ea81030e4415980070102104419f408181020e441598007013e09c459380a919b602f493a862918f502a600a82b3000e0e44040809f04e23e1c59386090fad027e2e98221004e053204ed1f900d902465968fb5055d02061598a8280f3005450e406d867e05741a3406980d24aca030c21b071a027202cc50f0a22018c784404d809a117c22d82a880ab3bbc24c84b1211a45f47f9913c809f31ec159804f2566490c07c803d071a0bac178826d0bba0154680853280ab17cc29d8ad6809f0acc0c5930b05e100be56380b0803f1ecc88c8cb2802b007c18b802f002a339c50f809100d900be00f8317005e3a040278445043d013e00f802f268e0c5c740908500f204e402c89f513a6013c50f87bd144216c4164402f8122016400f806100aa26a40408b6713a6013c50f87bd144200bc0b64081810219dc048801f00c206ac0fd8a208103199c00f8a1b027202a426d8079012201644fa809f010201544d480ab1442037c2d887a71322251c62088dd040d02ae04881ab003d02a609c8079003e286c048805913ea027c90b808100aa26a44da89c10a4e245c05487bd184e0f644db849f1826363446a890311622c54742857a8153024402c852700f2485c4fa801f00c201544d48a2101be289c6c38990813f020450f924b009e22cc4da4091803e0c5c030825f192e156403a88f9004207ac0f0817105b23f4c095833a803f01e409c80a901560c5400f8091010202bc04f80b30926287c0fe89bf1166286a059c06100f202a404880af0272020405989b501e227544a989d113ae093463a40b3827202ac03c8091015e24644fa8061015202cc2d985af0b560c5400f809f242e020402a89a9009e13ec50f87bd1926452c1c28bf50efa2eac8f582770eee00b4638847d1672064c06189c3195a2842061c4fb018602e4656895b18ee236446d88b518c214440319412818713ec0618951138226f431e88e511da23c4566883103a9030e7748bd315ba256a059c13900f202a40488081015e02ac48c80b3125a27d205cc917138502ce4da89d513a2275c35987ee813f060c08d4091803e02ac0308055135200545ee89b9143e288402c804f0dda436200fc0ab0152007c03c806100aa26a40488a21013e02cc00a85b5143e159426193b521b502ce04880551442027c9bd894711ba02a403080c2815f02ac18a80a9003e199c72681f8813f018414d4091813e02ac18a8079027201845ee80af143e0a6c048878d24961fac46b8b88815f01e40558bdd01020184054831502721ef43be856523021ac40578c13137e1edc50d40af8102018448489e8813f01e40578a1f018a027a057c991027201544d4893112b902ae0548139015e02e40598007045601e40558a1f015e02cc57b93b5015204e400389f500c202e4048830b032e063c0c08bd506921e3c497887515c6235c02a928500ee0da41128175053626a42e885fd0dea17ec280900b178e12142b7857107820392059c0a9015602bc05c8a2100c2015414d832c815f02bc51080a900f2018402a80d114364c5c90c40af815201840688128815702a403c80ab015e034406240af80aa266400a813a8157266400a806100aa0374155830b015200542c191b6815302ac33280b3015e0c2c8db88df0152) (ReplayFast.packedGroup 6 0x2c9c0b7836b003e09fc90b852105560b6c079806d003a057c5c891cb082e09dc3b3842f09f6249c49484c91b4a23743f984cb09c240a42d080c716de2eb40848027255601140d881751e11057e05c815f005228320afcc5312521fcc49388dd105e2e444d6897d12c22814009815f011900a63598a0312be2c344bd400999660aac0798b7d001234f4732939d24ea4acc4fe8539029e43fc1c887ad097a041401389ea8013312c5be82ab01e60a6c3908a630f5a3e3c29680a105d60c1c25d81c90366003431781870d5a08840148173001205da14dcc4b19661eec87f8b27055639943b1862d24ea14e42998417097a034430689eb03764d145624285803609bc661427f81e2037c359809c84f3279c35989e284ef23f44eb4089894614042078899104e0224714857082c31ae435b816502c21f7c19b415b89b6056c6cc427391e622243ae875b0d260c942ba426f8f7e2434203412f825e165437b82ce825f04bc76a426b923e080448e415b82b6180a0c6c501123e063436087ea84d31d9c48f8ac7094a3ce4608881284bf1cd4243873684ab150c75b9101007909368498273020d02063ac8080847f00cc5eb423782ba378a090c53d024106463148190845715b42d242298ada17ca005c56d001500262b68008844f15b461141038ada040a110c56d08ed04162b68104843f15b42f64219a48627d2107c58713e908262c589f4840f163c4fa40f781ee27d207ec0fd13e907f62c689f483f7178c4fa41f98b9a27d20fac58513e907ce2c089f483d711cc4fa41e38bbe27d20f0c47513e9075623689f481031d6c04041d18f0a3c2a0e5c54b0d3104863e28120838f13ec6444007800e12fa0e0c48507d901fe17b807e82af19840ab41bb86121caa0dbc49509b106ae1af82fa834300ac40540af8bd202ba0cbc3090ab506467e984d6831f0ae40c8418b8c5a10620c4c6270fe1061615985dc830714f422640ed862603b20c0cc0901bd05c615c846681ff1b8407f416f8f820dfa0b6d2c701e105768c280f0829b15f44fa413d813230cc5228eb7038a471409e826f04ee1d8448883d30d5d051e29c84b7086e106a09ec099061a0bb209dc6290c5649d2034d07f00d1005600a8e66827300541134135802a09fa095c015146504a600a926e824b00548b4411d802a30b208dc0150635040600a8a0681f700543ea40f1802a2892077c015132d037e00a8a2a81bb00543e840d9802a1f5a069c0150ad1034600a856a818b00544ec40ab802a258a054c0150cf5027600a8a1280db005433a4061802a19e202bd06110b6202200dc72f00ae01b4030801b002a287400389f5143e1d9c48f892711ba28044f289d30b5a0eda00dc0610152015c38b801b0c5a1a9c22c8079000e27d450089e50b5a140404e401b80c201b402b801b000e02ac4fa40a386ae028a05ecd7b0a020124714883d10c615c2059d279018902ae00a8a01143a287c50689e50a0216b460a895d1fa602ac4bc830120b630dc5da891f123a1b44367835711122d5c3fe8c850ae238a478a40ab802a28745db84b080c302a403680570e2e02ac03c80bd00c20ab406880b31a7a4e74019895d1402287c3b5816715d6249c1a488dd266e0b4c16b860303c603ea068c057000e01b42cf40c793fe0bbc30140c5a63e147a05ec06d207201e2059c0ab0152015c00d83fd1dde1264240406181561c5c5938061196502be20b854b0a5d02ae00a80a900da006c38b800713ea02ac01d8037254e02bc3dd85ab0166086c5a286a90d560d243b0862d08b211dc7ac802b01c201440d891e105e615cc4658863161e24e43b4878b146102ce00a80af00da015c0598107017a25645038a09134a030e1818bb2817b0054057871700da1eec2d580b3020e02f451889af25a2258a05ecc15172225945d9894e8167287c03c89fb135102be055803b0152001c1c99245253218b45cc40ab802a006c38b8cb30f7602ac057803d02a602cc622867881671c5c65987bb015602bc01e81530152001c059910d0056122c5a040b38e2e1eec54380a90d4e1aac88b902d047610dc3a840af802a02a400d8717082e12f425b86790d561d4411d8aec8157005438b8cb30f7602a400d80ab015e15dc5938a870a7202cc3b0862d250241fc73340b381521c5c35385cf016502be38b8cb30f7602bc38b87bb0a720b9417387630c5e185a059c4b515d902ae0368057003602aa058ccb30f7602be50a839a8157005433c8cb3000e14bc29e859e815301e4358806d21e9027e65987af19e901b636b87bf050a1c5c8f9879b1df21ed4247911680af1c5c036809f00ae05ac00a87c71976287450f899113520be40c2409f8f8e10fa02bc16b002a001c4fa87170f8e17fc0368c8313ca14044d48991053e287400d8a0d143e0d3c17c8057007a04b45208c49123e247495186d10d9e296c5ab88c30103187430f827880af1c5c3e380570b561eca02bc0150e2e1f1c0368a1d13220be44d48a1f069e001c4fa85ff13ca140414f836b00ae186415b4057802a287450f8f6d248900ce00a91870066265a00dc01b0f8e189c38b86d50d4e020400391ef09d22eec02b91a7007a0e549bb4057802a006c3e387170daa02048f784e90c4e1a9c00384ed08ee17fc036845902d61ee465d85ab0c16083c02b83330cc628743ce85f5000e))) (q (ReplayFast.packedGroup 6 0x4c4777854107b6100c1e680530a5e16ac3b4892711ba4b82098c1a500e2475408585931caa01e40c1876f123e249c47388dd0262286c4f28c01137d04c650189e113fe0afc30d85010c7a29240c9829d20f1042e03880a580f2060c8ea85930ede249c46e8a01143626fc26d8c7512b901c60d2859b0b3a330472a859300f2060c03880ad00ea2b5408e810b0a423bbc2018131014a1da49b3891d157a2b6c51040a5941626344ba89a5014a416a098c2ad253a06740d0410b8ede247c48e8889157a02349b382d91452285c4cd89ef1366260428082fc811b068467480e106d60b6450589ef05fe271a038ccc1044a06942cd8e550b2601e40c1830d05b60aac9ff876f124e237404683db0a3a405416b819305ee042c5b88c7b00e1042e17b900b240a0bba046c1830b2601e40d28cc1061a4ffc3b782ab05b608942ce8e55009a147c16b80d30326068c290807118f606840ae82fa80e324a43f98927105e247455e891f11ce01c44b5810b1392259c4d98c150b6616bc046410b924e237448e8abd15b616c4700938110b6374c5de85fc80e3280c505895913fe25d44d282f70c3632c45f8837318ae12245838163069a368a026c0790306164c0d28cc1061a1dbc48e8abd044a395402680bd00e2176450040718a360aac2ce8e5502e201c493c82d107aa14bc29a910b05ca040c61f40bd861a060c2c980790ede395463d82f5144101360c180790ede249c46e891d16ae247c44482db242e280450682ff0ba217f42808f7f201604c452480bd0ade15c422d804d02161f9c3378fd8802b0b5c0d18014861f06942cd8cc102e20c2a186c18300f2164c72a876b123a2af4500872d279630544b34015802a0b5a185c2ad253a00560d4801485ff16b42d889ee85f7040c31842f7940648144ff42f5923a2af4174cdc926f50b9e7df89e485c71dac48e82e194b62e7216fc3791d590b6656d8f8313c100be90b8c8e801300bc004404f855614f469e939d14be49d420b804f2566028429942b19dde15047488403079a4d2415842cf9a7a4e7416b42cd8dae084c21d879719820ab4457812500e20052164c533202614ba146c30312a1082e689915a8307166c0c141f1860226020c1c07903060aac1798ef915aa0b4c1688077005a06a45c8419d82ba040a0c1c1df00f104761b28ac481b70dd41bb405394062f644ff400d801a175c577859b09ea014c036811d030649e477c8d3480a7166c29e80531df206a40908183082a34e40f882d0801b166c3e087bf0a7a14cc2978415250200340ce83fd1df24d7c89091eb01b5003603c87bf00da14f4299852f082a4a0490b859b0f822bbc27a8cdd00ea3be40d18d35003a04941798457001a0f6c548876880a732cc14682c90416014a164ccb30f5e1eac9db805380a62f82163c75d064615c208cc663023109463b0862f0c5a0942162c1d50d590b0607b82c11ace0862160c1e10c5a1a9a15ec7610c5a08641a2421b84361c8c35442678e16099a15dc6a70b9e075401642358c76190c30f823510910ae627d8b7e856f1dac48e8abd243a4eca154cf3f03350a8e184941c8537181c8f2428f83e607d401640518206014211dc23b051e2a22142c56f1ce217f2034ceef07ee3f4c777849904564aac08f81a700d109fe16982d7035a046a13bc3091c9a06ea0edc2b318f62db40ed890b07ae030c684814d082e394212dc79b03fa45b2035c25b00d509d631483f70ca909c633181ad16a6153c32e417b840e05ea119c219256506ae0d5835f05a60b447da8176840b0ffc94e8653035e13c20fdc0750ec6153c7af41e38d721adc3fe4057957a2bfc02b41db931608620afc7a30e1e057a0bdc1fd005905de308890b0105057e8308b07149d057601b808310f503561af8fff15f63ed416982d7060e4a0a063d0611901030e0fd81e3007902860a88104811f303c08040639112018c22f856e80c722244618ecd054a039201dc3090556247c48e8ac716ae2fcc292805d00f61d2417680d503b612ea014c3111435007e4b089f9057e305413f400d850a1ac4155800d072e09348d1801f045e00bc01d870104ea09c48cc8fff05e6286c15f827f0052256c4d389770ede2c34492892918c21fcc6e283711b9900a60af86b300521da44bd89ab124a24a41448c610fe60eec1b8873680771ac400f802f045e0e5c8d187bb0b56093413f8b910ede249c46e8a7502be192a017c397006e00ec15580f30e464a9c3b1862d24ea0bc413686ab091e088200fd24b16fa05ec2eb80d8801b0a14659801f2496287c0178c331966003459390c900c61b1406f80c312c1018e04e80c312b50036659801f249600bc5be82ab0e42298c3d68f8f01420bac18381c9001a2e6a017c0d916f9007e65986b101e6002400f8729093e1314017822f00c6472c2978cc104fe0aac1b281770a36314c16b8925032621642f8406384ee09fc3b3891f124e24a44738ac711ba1fcc0478423141a057c0ae82331d76288c4b08a050d7a180c8c880631d55023e13b80b9011e30141028a8c805f131404c8538803f1ac4004827f196603cc3dd90ff003e02646ed8c1b04ee02e43b3802f123d007e659801f0d620024063879702ef0c1c155935f05a602ec0cf81a919822c620aec15d06061acc4b0415fa0161acc4b081671409031e3dd90ff093e) (q (ReplayFast.packedGroup 6 0x4e141598d0d197d02e600589d280b70054005805b1652189c36e87010d4e1aa42468e4f047a32fa02dcb291436002c4e980df141a1d9c48e8abd0172247455e805a822313ec3b489290fe6247c563810b041a0a4c1da81111759047623780f0821713ec6c140f189ba3f1439c40b98e1614842fb80b9137d037e5068a1b0016274c0788767123a2af406f40f18e161d9c48e8abd0bee03c405c89b681e33e0c0cd40df98e62792043c5c9010e2c6a05cc3e71f1a3d5202dccb10335005602d801501e228a498c822c802b288403c805b002a1d9c48e8abd27423ab200ac015145e08b406f405b80f2002c02d89d50ece247c56380b90216283a05cc00b00b627544e08cd10335025e65f8599012d011e02381370df9016e50d811d00b602e451040bd8ed20a242578b17124a24742e28c61157a097c6e28c6d14ad02e605c8767123e2b1c08540b98e060d7c0058ac1130e3b244b783010ed2247455e8ead06d6041c61f8cbf1f6a33a202dc19b06be002c05c8a1713ba272402d861b09f60bcc83e40b9943604740058703026202f44de80b9158226140908301051a22344b640bd855a002c3b3891f123a239c55e8eb11d5a02f41b58135820e0352098c703001623f44e88ac1130e0484180830312de22344a941218c360ab41af876917de24740c98abd05a2102c0d9411d80f228849878767123a2af4173819a821732fc15480fd835e10b2010cbfb1d5a1c0c81a81410041016e02d8be281af0ea47da8d0a817b283c50b8a1105be263a05ac01b1435029e1b78ec4810305945b8407b901a01ec44b840e80f70f1c2b74071844a1ffa036cb59131901ae16080fd1a25014e5ac8988809b03a45df402f9d224054356402180d62a4a005cfb30015007e4ff89a5131a11ec5014015945e0dcc4d6400d945e3e0c4f4400b80f2060c010800d0876002c03a85570f8a0b5c00a80f30b2633042cd87930346147c1f7801f015e07b41109348803f03cc3b7891f123a22245ab8a01003b27947bf807b256603845a34015801600843e284b1001a01d40d282d72506155c56a843b00f2060c05385931caa33042ce859b01f6068c28f80bd07de005483f92b301420414298814501ad00563b7891d157a0b64510400b801a10ec01085931982166c0d2879300160aac9ff801d002a4754004876300da0b3c11e802f003e04d428c8454803f40ac25e801e805f13d485f801f8e421aaa00ac18300f2164c006800b055633049ff8769124e237448e8abd123e222421d87930426167472a8021009e01c404085010b7e02942b7870108b21aac11e82ce8017003421d8793042606942cd8cc1004201e40c1800b06160052005c00d08761e4c1098cc1004201e493c862d0016004400f81210ec5007e170923280230ab44428a630c41002e006843b0f26084c93c851b0a3a01740d28e550b26008403c818301f6002c1668415003e004405a8452803f4d9c3b4891d124e2af44178a0115b649944b3400d8042069400680750aae1f1483c8cc10346147c1f78be0801b01340d291d5003e003415582d7032600a40178078803f00340d2802100f2060c660830f002b005409082e2801b01342c981a523aa03cc010842300f2060c2858cc10b36147428d822500a6007c90b8aef001a13d40908763059246042d586b1049604941688769039e2cc448f892724f2239c44488dd02ea29d431e863b0332212c44783eb0ade142428387e480a7164c8ea93ff003a014a00fc04d0b2601740d291d50042108c03c81832466296c4c892170ede249c417823f1402047400f8bf1173a064c156810b039e0492085ccc1044a01dc2858171021649e200fc6b3003d042e15680f30ede247c4738a5b11e22fc431d810b06d60e5416e810303320d1442581ff111e0fac349410b987e0384085411d92be33344f3410b90ea034e5a389e4809b0084026807515aa155c3e28593096241e40d292830326395428f83db014e2804510921724562b6a053c36b1ffe4d9a046cad105b10136010804d0b26069472a8cc1011a14f428f83ef1fa60b5c00a81a324ea2aac29992b3082e0544114408d99823954026859300f2060c05393ff01021dac48f891d11122af404682e8814f395403c8183061e1dac9b3891d124e2af452d88dd05b21a7c038896710f2266a052cfbf0f4216c44f04097842214ac43d82268103282c4b3898105fe24ca038c9e105fe1742029c06d1cdd008603c8183034a00848ea859300a63304372859b00e20ac43b7892711ba39544df8a1b13ca30045004071814a00866608053087608940d2859b0b3a39542c98079030603ec053807515aa047401080bd01023bbc2a0840300e2025c44d4081a6ce1dbc48f891d124e222455e8a5b16ae237416c8a0b1392285c4f7899b13660bfc2808b15053e374c72f80811e4502f61568d0d042a068443d839f0206088410540a780a610ec2c980fb19821b94109859d1caa029c05e830d05560b5c5f48d3d047a49d495980d30142158c08240d3855621ec0c28491041502f666086e5042606942cd859301a6147c05990151d22002c97f93132445029e0298cc10dca084c93c862d0179002e2c98e55043e33042ce843b01f601c40b981a5059a029c1ce800b02b101c63168d131aca44bc238932c80a706942cd859300f2060c03891d50216) (ReplayFast.packedGroup 6 0x414c4c34019943201c430c8c7f1442025c0248071017200649b385210c461d6c30c80210dce00045a983270ed6247c48e8ac710e22af452d9327160e1c3c3448a01132235244d49061009606d44664097803202e40388759012d012651080010091025e156835f147a081c0fe8097175901c60388a20812f03f4016407180e2025c01080190002002c1558c7f032204ec06380d10b56030c9bd8943161e1dac1798b91038a0bb2068cc7f0276064437385390a66034433084310cba06bc0bd40c786be076a04bc071012e000492d40978172006404b820703fa0a8c0168b91035e1dac7b4891f00ba2b1c223407194421d9c48e8abd27961d9c0008a010172012429080210e5e264449487f3123a296c48f85bd0b760de417c8f710f46031c0af870f10c201c43ae84fd1c0a45940b3817080e31c3c48f8f7105f224a43f9892711ba2b1c2de85bb08a21f7410381fd175a143c1ef802d07ba03ec0384049a43a012200cc01900f103ee0b281150f620eec1da88a904ae202200cc019144103c627d87a10f4a32c46ac870d075a070c2fe883511b2235c45a80bd911214440758ecc816f249c46e891f158e30140e940198ece2834000891d157a02dc00580210e5e485c4e9804926f6280450c892711ba247455e891f05b61e941b58135157a1e84386906110b63a145ab8ac711ce279431a84f90031012658087668033230c6c18049003220943ed816702d2180205bc07d001602f44e980210e5e02dc9d28b2906d60dcc09a89a8816f485c2de85bb0b5628343cf80f105561d8c50c92170e1e302c05b8303060225744bc8099056a04dc29c40b7816e1daa078ca190f3e16f42dd870f1816264417c8a41016f247c493892911ce2b1c46e87f3016d02f6000921c816f22a45e480950ffa02dc5de84df076a0f9c62d40958d7e3d8c31e402180f2008400080fb1442002c03e89d30ece24744938abd11ba38043b3891f111202548308be70b620ae4766827d038502de5de8602812b081c0fe91108043008403c40579d0a39ac3fe40218ece247455e80210002288498780fb18ae01f404a8057135101f60008a0080431d9c48e8abd123e23cc0008a21261e315c50d8021140201f405b89aa80fb0004510930f14360084500891d157a309403e8151241d01f648e8abd123e41846368f31149e228450688f311ce01f45e14021801600045108a1b123a2af44928c61261e008450c87a317be0adc09883ab0e69008648e8abd18ae2494630891f11e6280c4ff85f9057e0a6401040b79e621c0c75680b718ae4c9c1b58303020e253a05bd06118da293c450870317f63ab462b85b1264204a403ecc9909c901ee1af879a80af096c10386f0803316dc35f80570ff9005655e8a5b196200361c4916680031f3403c801900024f64006807b14424c5c4bc9361241d00360008019024e0052000c0150032003403d80b726ce14840058189033619a41938769123e24744948ac7157a296c3f98a2114364c9c257937b08921c2c4e985c5132226a44bc834d069645940008dab00fa385a05bc07b016e4d9c5108327157d02de00a801900f64d9c0768033245101ee00c807b0dba189c05b407b803201ec07881410032003400a854300f604f421185f714424c3c50d80bd12f1050600c809700f504f60fc8c7b027614ca03dca21261e4e92006c079002a0064006807b024e2e442cb8552824f19a463381ad1d92049c3ca86f1117503c615982f306be025c16982d1172201cc0bb81a702ba12cc081819a80f701e451080150172286c0cd842300f5025e1af8ec8801b006400a800d006603b4193400d80f228840cd80150846002c4e9800d00f7279427d876b0b7e247c48e8b6511122af45cb8c7318da01ea006d14515a2003200cc0790032051404b8301060603c409e895c81e3077c00cca210032286c5068769123a2af49b5800b0ed2247455e87091352274c98b819b196203c209ec13d12f103c60888266803328840a2819b002a002c50d84230bee006409a838f071a095200cca0d00161da448e8abd27964e244e9879f0ed2247455e8c6d095e32c440489290fe60ab41af801912f20a2479e846f028100662578769123a2af46368cb1101a1fec0e7801909f6293c4238769124e20bc4928c61123e239c0788e23175a0d644ae4171877208c41da4163894612945b24145944201e40a289e50ece247455e937b0b7e066a078c809115211bc07883e904d2190c31d861f024105160a2807882b312246014145812e066c1568cbf1a1a27941b585bf1c19050627d8769123e24945638c6101be0fa453f843d0a29025e04b8a2082431bcc64682870331025e04b936f00f1025e51080150242150c156835f261e0514358807903360d8404b860902822b0498e41458242286c03c9217028a28620a8c00b06d604d49d74145941a0d7c15681451d5a250c4748b0f0c7a1da40c98a38828b002c1b581352709050663d852f026f0f543184135855a04d2098c27913d100868358fbd02f20082090c12100f104761af82ad023904860cd8cbf1442002c987813706be0ab409889e704f2278c560898902420bcc18082d1035225c209bc9e902633eac3b3411d9ed20b4418980d681bf22a408e40b7855a0d7c05b84c0802b005403c405b85f22e8a00aca2100b60dcc00a89a906d6)))) (q (q (ReplayFast.packedGroup 6 0x1ec43d981650e0209aa00ac4fb1f5e186c4d2898314820be448f8927002a2eb2028c35f055a01ec58992ab023e05da00fc00101e6186c3df872f0f3a002c4e7898705f21dac48f891d1252239c4388a5b16ae1fcc00f899f2586016c14f804b1186025402886b10d7a1e6c400834901ea3792028c2f90ed6247c30d88c30a1224a43f9891d14b623cc473809505ba2e7c6f2868d04c2091a00fc00b139e00043df80f304ba168c4a981d913950066006800101e6002c00c89ff14222744507898f0ece13ec17c891f124a24744938929175a2b1c438888911e611446308a5b11ba1fcc287869b09a6007c27389a7009635d40f3829f1baa01343ee87d90696293c0f18b9f0e0e080c348401f81e6134c34d82f909f62eb402e8a0f06be0ab47b4817701c215d4766845b08be16ac88e80831ffe0dac0f38d9109b6056c0b086028033002c006800101e600643b3892711ba247452d892518c2247c05c84fb00a20c74337801f09a6023c4c9816d09d61a6c14f81111e3e3cb4527408f89f62dbc1f184d30d663ef4153807d8fc201c2028c00b000203cc00680190ece247c56380b9021613ec49388dd123a296c4928c6111120144501899302da26ac15c869b06be0ab402e8b6f09a63da41f1817701c215d423188a711461fa404b8f1f1e590146005800101e6003400c8767123e02e427d892711ba249463088e7123a41ac3598bc300a2007c4c185e5070201c62ea869b10190146006800b000203cc00c80b909f61d9c48f906b03262b1c53e8f68803328144eb8a23132a060452084fb0c36464448f89271f5e005656384511ee2230c46e810b0a1e025c1f188ad0fc61ec440d8222801b00043e08ab5000208bc35887cd0f82002c1c28015135200340b78a0d0e0203cc4e984fb0ece247c492891d11ce2b1c630866f0032008e39a80f309f6301c143802312f6011c0c98a7d2551011e90b863c804741ac7de8bc303320a9c1f18c30803303cc56384fb0cde288c30d82011186008c153851100b22fc402e896103261d22006c0010f9a1f041c28015135208bc35880f3001a13ec00c8a11141e263c27382f9053e1dac48f891d12522b1c438888911e611446ea8a5b0fe6016c83a804d069a0d2c15481e7173e15d41908046809b0a7c0538f0f009a0caa00cc00101e6003427d87cd0f820e1400a89a9045e1ac42fb8051003206040b68327006641ac7de876703260a7448f8bb92115006627d8faf0ed62eb448f8925123a2b1c444801918c219bc287810b1d9a0f8c08680e901ce03943ec828701be1bcc253873480a30004079800d09f61f343e08385002a26a411786b10bee01440c0816d20d63ef40c9829d03ee28e2028c4fb1f5e1dac5d6891f124a24745638c6114b619bc287810b07c6006481a8021132613ac14f907503ce3cb409f8a50804319bc30d906b0536211445484dd0241006651189950c364a3a00ac22f01e60d7c1568cbf0482172c7ff8611072a089c028400d80021f343e08385045e1ac4079879d001627544eb898713a241ac3b382f90326247c492891d11ce318452d85d5001a26a41b6829f00b60b747de8dd50bea14242ff8bbf0e024efa006c00106be0ab40068b2f1a3a32fa006c00b00021f344eb822f0d620d7c156811d1ed20b444b780d7019e032c64684cb18b9000600c807d0226189c006800b00e2031427d8a21000204042d88021002a26a40c48be71a7e250422c906e80fb01c404e800d001601c406284fb1442000408085b1003219f400a89a917ce1cf44a18941128e071c45a888911ba14442878d831d9a15bc04783e3008612842318065103a229a00ac00d001601c406284fb0002040451085b1002a0aac1af897f11622354288808f00ba2acc0554071944201c400a800d003219f4010872f0002002c05e807d0b62427c2d884fb018e250c4a08947116a222446e82970a22143c2b78ecd0d3617ec1e088a501d5031e2d884fb19622b6c42d87a1075a23fc2568284817b02f43b34071802a003401080190cfa1cbc000800b0ed6247455e8cb1017a13ec038807c817b247455e891f1112273c2d88adb17ce0dac4cf8afb01c230545a381dd12a501c62d890d6802b003401080190002002c03880791442077c33e872f0ed602f42d8898d053e005205ec76b123a2af4024806d09f6033486b401586f2005448e4071801a000400580bd02022884062812b01de26a42d884fb20a60d7c15689431282251c45a888911ba15c404780e115f6242c1d1812d0a2201c402e82f305a501c64a1886b116a250427d81c70a2201c40f38092817b02f452c8a76817b288400680011b91003603c8a210042006400680bd262e01f40108019001a02f439780011352031c180830312f225740fe8196818f19f43b5891d12522af43f98d5918ae2c1c1c3921d11fe09640fe8d410772059c4ae8197037502f636b806b03fa0acc8b68345042a081c016400d801a2882025c165069a0ed2006c00100421cbc00c804b26ce280433e800c812f1d747b38886801b26444d4876705f20a7c6ef891d0b7a2af452d800c80971b5c035835f0c22081c0fe92ba803301e451087670002012c17a80188097288418e8019017201f40258a1880e313ec56380bc809729642d887a110b61c3465880f1149e1dac8c88835123e03ac4404049939e) (q (ReplayFast.packedGroup 6 0x135200fc0f71a2201aa00cc001143d00563b5891d16ae2af4667836280231dac001891e801b16ec3868b1680170f9428b4009849a12ec849400789f63452000c079001200341558b510ece0004004800d001609bc00382ab01e6247c56380b909f61444287805d07b6007c63f862902764acc127811f0209002e3b3800b000203cc00682db0f3a17d405c8019124e237448e8b57123e222456389e50d360042003c2ab00022cec005835f0722001c7718b2d012206ac0d9808304da134417840118a1e14442d68f931efe2ffc1488e79084a0222006c001001218cc079800d00361b7431380b909f6004420281890ece247c492891d1112318452d801905722dbc1ed8a9b1c9e11640d68b51143602a414e8fd308460ef41e989a90ade15d446185ab008605fc01b80b10e023a346c8817d00b62642008c00101e602e427d8009001a1b7459d80110ece247c4448a0116de0f6c54d845921122792008c00101e602e427d8009001a1b7459d8627063a0d7c156821b0022221451e821714c600f43b581a7175a1a9c2388469123e00fc02e8459005a222413f8109015a019440a88331e9900363b380210002005407980b909f6002459d891f123a24a45638a5b0fe6143c28883db00ba007c500800d0f7e3144373849702320d9c77c82c3036e1d8c33086490c52106c16a811b20fe4acc0508538801b286427d899105f2286c4d492c900b6012c00640218002005429080f3017213ec0048b3b06be0ab47f88a3d175a01747b482af04fe06b40bb803f015a1d8c50080e10c321dac49388dd123a296c27d891f0d36264450c888908a215c42ba88c30b5e117c44387dd101a208406d81b90115007e1578b4b03dd005600f8019000203cc05c84fb00122cec3198767123e24744938ac716ae237428783db002a1cbc3738119064e27942d68f9317fe2b2473c8163038100564c8892711ba247c49487f3123a2d5c52d82f90029007e00c80b900120004079835f055a28f48c8876b00ba247c7b4888902ee038406940198002002459d8a00802b13ec56385110a1e222400a836d053e2e8c02581e7118600641e1817d001a189200cc9f913d2048c0114015934226b42d684d3180239e401d400d853e3754479888910e21144461804d0696003407480e701ca0c845cf86b70df900362ba868b065d0026506800d0002005400c8b7d0f26002200cc01901720004079800d0ece247c49388dd123a0b6c27d8ac70a1e0f8c2888b5711123ebc34d89e50b5a3e4c7bf8bff05220222006c001002a19f4079800b003e00344e8898f09ce269c3b384fb05f20a7c48f891d2322230c5638a5b03ce143c6ba83c302fa1892006c01f001a005400589d31322000407984fb003600843b3891f158e143c28889290fe624744388a1b05f20f8c52d84fb1352016c83a836d009619bc026804106963c2201dc1d91f263dfc04080851b1d008e27d89ad13f227a414f8505078a2fb2010c4fb140a26344d2856705f20a7c3b38b6f175a369448f891d12520fa41f1861f10e2296c3f9805b03ce013478a834d06961ff200fca0d01720034000801501e613ec7d7835f055a2214531801f0486027c88e803d0ece249c46e8a01055a090c04f89bf082e1014057849112ba13240b383c8803f02e40008015003603cc27d82ad06be19f43ce80190ece247c492891d124e239c5638c6111ba144402e8f6905a6064c179899109f6143c1f18b5714b6007c27d8faf1436279426986c90b5a3e4c4498056803f1a6c31e875b13ca286c796808109a61c542bd4019801a280200ac00d00021e7400580150556006400f84070f7e09bc07185ab0bea00844ff89d113c63054011895a8043003400a80190016000400f87bf00421e7413785f5080e16ac07182ab0076280c4f38c150046257a01dc00d002a00640058001003e0084000800b0f3a09bc2fa84070b5603cc01d87670c36247c48e8929158e2224461866f0fe6042c28785110ae215bc16382a700c60f8c08680e7063e11743ee87e30d7e09ac527881b04b2019418183b28077002c000879d04de17d43df84070b56038c15589a5134230544a7802386121d9c05d8f050075008600580010f3a09bc2fa84070b560b6c07989d5139e267c4e58767182a186c48f891d124e22244618b570cde23742b782a71efe2c5422f8d96803f03cc014801f13fe28444e88a0f134e13ec3b3891f124a249c63088dd1d8e134c1538273054a117c03e401f805203cc4e98767123e24a447387f3003e0ae402e80210326011a010c2ab0e924aa416b8349046d007e4e9876701e613ec48f861b11862b1c49388dd124a318447988e7123a00a416d801f0cde0a9c010869b04e6117c22e87dd149e080c34787071435008607984fb0cde00a430d87db021628145e1802307c61c14010401f935a26945f585e5057201c40bc8045101d0066155800100160d7c1c8800701a9005600080f3001600643df8051002a269c4e8801f131d005600080190f7e0144079800b002a27544c989ab003f1d9c27d841e802b003400f800101e613ec7d7861b0f7e1cbc00a8767123e24744938ac7118601ec33788dd0216143c14f82a70d7e0f8c4c681d70fba05944f6407b81e613ec563861b11860a9c28783e3054a1f84456827308ba0a7c4c6810b1f5e249c05b88dd0b56) (ReplayFast.packedGroup 6 0x2a4104854f186e1ac4533402d8016015c03d802d008600ec03188ce8077002c0568a21140216c43b38e0d014602e45da80cd174a0dec1d286cd0075010e016800b0a4201ec15680f31442274c500876703a22ed4066891f123a249c4948349158e2b9455e8a5b11ba1fcc3c38e010d6201144c883092126026412680430392061c5a484c0808b02b417c83790f46157c27f4043839e002c01689d3176a0d5c0a580cf137d00b6005805700f60ab403a8055012e3d7c0218a3b09321ac401480b7018e1da47f9929d00c624749418a21157a1304829801b8c5e0af2005c019001601ec0b5804500f6002c00d8039055a00b451d80690ed603cc0458a1880d3002c079807b008a0ab40fd80e4808b0064068800a808701ec1568055006f28ec61b400b8032002c510401780b60ab4313801f1c1e00dc26080c30d460532005c00b00f60ab400b802d0e5e010c0228a3b0ed2247455e80e307f6012603a8eef1db20ffc6a940458086002c00b872f015a02ba021c00b00f60ab400b802d0e5e03a451d8769123a2af402180011495010e0568048801701ec1568017005a002c02181330ece247c48e8ae500a628ec63489d313222794043804480a701ec0f982a2809b279402284f9199d011655e89e513a6286427c8aff0885010e0058011a42a2802005c07b00220ab400b802d013a28ec3b4891f123a24a45728abd14b61fcc0058133270a2c1c3d187010086274c4bc89bf209e0a0c4c88a1922ca23dc64388010ffa0e2c6f5888707ba2dba021c6270b9e0a3a005c07b055a005c016809d14761da449487f3123a296c55e891f15ca2b1c29080110c661cbc056805b00864e1458387a30e0201144e98a0112f226fc8278c3720c20a0c6438fd11326157c00540458daa189c01b404380f60ab401680751dde01a4102402d862606b40e691e88023005c39780ad01760044078801701da01ec0228a3b002202ec319872f13a61da448e8abd123e22245728ac7161e02b403d831d09f61e1c3c582391962413c9c28b07190e3f441248489090614547a6804301250046510807b002e004401684ef0bee03b40228a3b0cc202ec05682ad0ed2247c48e892915ca2af43f98053209e01341bd837d06f226245cb80a10029014e49487f3123a2af403d8a3b002e0ab44c38379009b1e8c38081f50dee1d4413d808507660d24129402d83f2072a008c01701da01ec0228a3b01761cbc056802d009a00444ee404d802e02ec03d802d01da011451d872f00a500b602d80ed055a00b436a862701aa007c0658037268a2aec689402d80b61984076802d0c5218ac3748219034244940db8ff2805b198453292dd1fe600b407b8073055e4492022c19114ca0a8a00bc01901ba039407080eb01ba005c51d807b055a1da448f8ae51db216542c88c0d06b6085419f8a8910f60d141cf8bf702060882013c309055a424c6e780990112029a00bc72f015a005c05580e1004e01840738a3b00b601ec1568aeb069241e4941833f151217ac1cf8352802f038439780450ece247c492892711ce2b1c572885911ba005c06f872f01c201143b3891f11ce2b1c572892510b2249c46e804d002f02b450b898103e2005a026c03f0192217a022c07b00ea1d9c48f8ae50412083c606802d003e0682013c0271441005e505804513ba01c43c88aeb209e01343fe87f91156005c31c81952135009e070872f01b603a40138a3b00a702b43b4891d157a01264b98048804f03a451d807b0ed2247c48e892715ca2af45ab88dd004e023405282630f3e01b40298787278614043c88522804f01d477783f9181a3fcc03e929d004e047c53981b081b7038406d80df9476037c42f40e181c20062078c97313b9038607080e501df0c4c03d82ad176e3bfa075c0e101d31cbc05680ab01cf2edc56a40e58e5e038e05680aa81c3006406ec0dd1442233c06fc07b01ae035600f80d481af1d9c48e8abd00f6007c1568bb70c22242c61f836b16120e8c3d1814d02a61c0406b40dd9046036e01f88ce81b3067c0c7403f80f6007c3998bb7007d035e35281e10d3a140c15d40d5843a29cc3178ff30db20b1201fc07b003e30fc1b5838f1c1a00f42d5803e81a7052450d40d18036233a067c767123e2b944738a1b141a3a8c1f386c5046a3ca2064c30112f100de35386a9006e07540f580c923dd01ee03d87668197198466f401589f20052063c9951886263a062c88d015209da05ec00313ad02ee03a85571cf502e64b989d6816f21bc50240b1a7061da2057c429015725cc4e940a796ee2c8a050c80310862f3a04fc05d1e7e274a035c91f15ca01aa04ec19118fd025e0048a9e806312ac01840959e6210aa01dc4af007502460fc8c32811f421c01c403b80761ffa045ca010116279203dc91f15ca01ea045c5ad031902261c78f9a810b091411d4083856631ec5b68629027649e411940818412083c016406984121bda031d0b904862a1c0aa806280030004034407d800208aa03dc0011d2500e6000803880e3000451f406b8002133a031c0010271016e00080dc80af000406c4051800216a2026c6d10811012e7bf8b711b162d1a023c215041200b2022c6cf186d0106061803f83d6053201dc6cb186d00de35481170e9e099414a402396ae2af428085bf1f7e2bfc667885b11fd00866588c0b18ca))) (q (ReplayFast.packedGroup 6 0x46c00e8a210ed2247455e93cb1db24872006ca2105b601ec00180150022003c3b4891d157a0004006812f12ba25e450c89e5137e0024639801300361c342e38b1680371da4493882f124a216401a88031012214440d81bf2546019c53683b1189100363b489290fe6247455e8b0f00162864500921d001a002423f906102ce33145e787fe8023003c001800100f600444e980150236007476c801b1441007601581af1fe9006e03d8003002a00043b4892712521fcc46e891d157a247c5728a0112ba4e144bc8a1902ce0a0c004828a802b06b43318271017e1bdc03b929c8023274c001800100f6020c00a812f00210056510800112ba32f450040118b2a1bdc76c8591035e4a745e58672801f01ec6348002801700044ae400986f637ba003c28f06b60ab400f8799051d000e0018018800b00843fe4003800600045c88c37141a4cec06888cf18f219f400280071442000c01f80de800f001c4e940058e5e01ec33e800100062e443b4891d000a002c156820f003e3fcc3089283059d001603d8005001214ec2ca800f00f60ab4732804f1a7a02ca004c0030012003e001800102362e4403d82ad186e2bac358834904a235c454492830249002602d807b000a0ab473281431a7a49e4959800f01f234440278d1300c21d340a384b904510016107801f1fe6011c3084003800201ec0018005276a0022002c00301e619f4002800789f601ec18e8767176a2dbc48f835706aa2b1c57288891e7e1e1c24480250fce229c41c8f4d078200c2002c00713a5000e46780070002000c00289e51856274c3b3891f15ca2b1c5a184f9123a2af43c38bb51d0e056411c8aff060a00547598a1a800b000c33e807b0e5e004406a80050045004600d8766800b00fc51040038cfa001c000807b063a000c4ae8c2b13a61da448f891d158e2b944448abd003a004427d8f3f0f161e1c7448c9100be0d547438489004a1f9c9c28465114e20e4583800480230074000800318561da448f892711ba247455e8ae50f0e2644000895d00f63a1c008837914021e8c0b3873114350076000800318561da448f891d157a2b94563895d000e274c03d82ad060e022457e803d093e007427d878b0f0e3a2464882391d0e122465887fd143631b4404401d860e2bf41568089007a036400e80f70432062c3c3849900220142001c67d000e000439780270052492448f8ac715ca274c27d878b0f0e08e40018f3f1d12413c02f84891fa2016479082a1132100a6013800700f60ab41838767123e2b1c57289d31e7e1e2c02e834905a5009e03d801f01aa0074011c0d714410076156830701121ccc020803c8037002c48e4007800e2e92004c039006630da003c149276a02d450d80011856001c9da867d0ed22474004800b93ca008c51040098ed2247455e93b500f622bc0038009132228848298ed914010026156830701b231ec0a1862d04a20bac9ce835c800f4ed450d807b115e0202000c019174a002400e800b000228ec635891f1112006c00380e30d6a1b2c3668aeb0086002c4e9401b801600740008c6b1476009c36688230012247c563891d157a2b949e589d313ca2d0c2e484f918da0d8a000c00b003a006c03d82a308fa000407186b50d9a03244e98009000e00b43b440018036014c000400b803a006c000800b017602a401386b5143203fc76c40278016286a00ec01b0d620024005807b055a0c4c2dc81ad01da50740e6908b0cb601741ed83f5091a1d9c9a2891f1fee2b1c4e98ff90a25006e00580d2801301ec00580010012006c00e8027006d0076056807b0016000400486b10036007402480b90d961ad40138a3b0ed2247c4448aeb0472274c27d8042804f01ec01d8008803b151c15680f303f207cc1478ff3283a06bc55b929d1512030437482110a62196c1e693448037009c0624009974a002400d801d0016169c27d80290cfa02b405c86c50d961b344c78a4105f200b65da891f1112010a00ec00100f60ab418490931b9e02244698b22803701ec0058001002202444c882f9186d004607982ad0d6200a4147821506b6006c26040098002002c03d82ad00ea205c0998f5f1db216441ad85cb253a2b54941803700520684674802f029e0a041f786a90d5612441104001801602b40008009003a0044003802d147631ac61b891f15ca222405e878b0d961ad436689d3008702b45d68115004a200445388190e860192016c043002200040058767174a247c48e8927016e2b944448b5711ba00b2008c0f300210076000800b00f6015c008839103ca3e1c2968b048023288400080108013000407380ef14761dac48e8009008a280400580bb01521dac48e8b57123e2224572807500f60ab43c3878b0d620d2413a82af0039011600580e701de28ec058402d80f60c744f28787168e012c3c585ad0a02043c41c82390ade120c3f3400981e6292c51040018016015c03d8055001228ec0008a2100c601ac3b5400180aa002451d800080130154016800b00f60ab418481e91b9e09dc0048a2106d602a416885db06924c3c8334001800214843b4891f123a24a45638abd14b61fcc9e5806913a6280468185bb008901a648e8abd123e2b94005898d132a03348218c6d209e025202ac02d008701ec01dc2ad176e06f2000c02d001601ec2dc80750176000404b8f5f1476) (q (ReplayFast.packedGroup 3 0x286450d8cfd074e4de2002c00f001a00145108769123e142c48e8b57157a2b940264005801a1da4001800714421484285872f0ed224a43f9892711ba20bc48e8abd123e2b94001800100f60ab400280110016286400493851322004c0048c3702ce1b0c14540139eaa33cc03f834900ba09fa002c769123a2af448f8ae5158e000c319878b0f0e08e48278e89091200147e84011855a31ec5b6862902760864959806f0dee004445e82cb03b500460ab8b950231001e48f8ae5158e000403d82ad27b2001c3c58349112209fa003c6d50c4e383c5a6801f000e005c061809b029900364e980110006000403d8015001a) (ReplayFast.packedGroup 2 0x790032001c03d800501e6000c00082ad0012492448f8ac7176e027c13f4009800a000c047807a800f01ec002800f00720004019807b00060ab43b18421089e09fa002c019000a000461540058ed2247455e8005000e003c9d8400794421da4002800327b2247455e920f261e2494630891f15ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h90 h96 h105 h110 h115 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u32 := (R (R (R Z4096 u51 51) u96 96) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1013,(R (R Z4141 u51 51) u115 115),Z1013,Z1013⟩,(R Z1741 u66 66),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z481,Z3616,Z481,Z481⟩,(R u32 Z1172 32),(R u6 Z1912 6),Z2703⟩,⟨⟨(R Z627 u69 69),Z3825,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1393 32),(R u57 Z2076 57),Z2806⟩,⟨⟨(R u65 Z821 65),Z4047,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1546,(R u110 Z2357 110),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3424,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1053 u69 69),(R (R Z4157 u51 51) u115 115),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1798 u67 67) u115 115),(R u57 Z2505 57)⟩,⟨⟨Z519,Z3663,Z519,Z519⟩,(R u57 Z1231 57),(R u7 Z1962 7),Z2739⟩,⟨⟨(R u70 Z670 70),Z3860,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1436,Z2170,Z2846⟩,⟨⟨Z875,Z4080,Z875,Z875⟩,(R Z1584 u96 96),(R u110 Z2377 110),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3470,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),Z1836,(R Z2566 u58 58)⟩,⟨⟨Z556,Z3719,Z556,Z556⟩,(R u90 Z1298 90),(R u71 Z2000 71),Z2761⟩,⟨⟨(R u7 Z706 7),Z3882,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),Z2253,Z2893⟩,⟨⟨Z925,Z4108,Z925,Z925⟩,(R u1 Z1647 1),Z2395,Z3293⟩⟩,⟨⟨⟨Z428,Z3545,Z428,Z428⟩,(R u7 Z1129 7),(R Z1874 u5 5),Z2685⟩,⟨⟨Z580,Z3764,Z580,Z580⟩,(R Z1346 u59 59),Z2038,Z2786⟩,⟨⟨(R u32 Z749 32),Z4028,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1516,Z2269,(R u121 Z2943 121)⟩,⟨⟨Z987,Z4124,Z987,Z987⟩,Z1699,Z2420,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),Z4145,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1745 u66 66),(R u110 Z2464 110)⟩,⟨⟨(R Z495 u3 3),Z3620,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u32 Z1181 32),(R u6 Z1924 6),Z2713⟩,⟨⟨Z633,Z3829,Z633,Z633⟩,(R u90 Z1404 90),(R u57 Z2083 57),Z2814⟩,⟨⟨(R u65 Z832 65),Z4067,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1552,(R u110 Z2361 110),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3432,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4161,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1823 u44 44) u52 52),(R u121 Z2522 121)⟩,⟨⟨(R Z525 u67 67),Z3689,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1237 u26 26),(R u7 Z1971 7),(R Z2748 u125 125)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3864,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R Z1450 u61 61),Z2203,(R Z2855 u115 115)⟩,⟨⟨(R u90 Z882 90),(R (R Z4084 u51 51) u115 115),(R u90 Z882 90),(R u90 Z882 90)⟩,(R u32 Z1590 32),(R u110 Z2381 110),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3491,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1100 70),Z1840,Z2571⟩,⟨⟨Z563,Z3735,Z563,Z563⟩,(R u90 Z1306 90),Z2005,Z2766⟩,⟨⟨(R u71 Z720 71),Z3886,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2257,Z2903⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4112,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,(R u1 Z1656 1),Z2401,Z3301⟩⟩,⟨⟨⟨Z448,Z3574,Z448,Z448⟩,(R u71 Z1144 71),Z1881,Z2689⟩,⟨⟨Z599,Z3778,Z599,Z599⟩,(R Z1370 u123 123),Z2045,Z2791⟩,⟨⟨(R Z761 u8 8),Z4033,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1531 u96 96),Z2274,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z992,Z4128,Z992,Z992⟩,Z1710,Z2425,Z3328⟩⟩⟩,⟨⟨⟨⟨Z141,Z3388,Z141,Z141⟩,⟨Z1035,Z4149,Z1035,Z1035⟩,(R (R Z1772 u3 3) u51 51),(R u110 Z2473 110)⟩,⟨⟨Z503,Z3641,Z503,Z503⟩,Z1196,(R u70 Z1941 70),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3835,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1411,(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2829 u51 51)⟩,⟨⟨Z840,(R (R Z4071 u51 51) u115 115),Z840,Z840⟩,Z1573,(R u110 Z2366 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3439,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z4165,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1827,(R Z2537 u115 115)⟩,⟨⟨Z529,Z3707,Z529,Z529⟩,(R u121 (R u90 Z1252 90) 121),(R u7 Z1977 7),Z2753⟩,⟨⟨(R u7 Z691 7),Z3874,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1456,(R Z2218 u105 105),Z2862⟩,⟨⟨(R Z894 u66 66),Z4088,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u32 Z1601 32),Z2385,Z3257⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3505,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1848,Z2580⟩,⟨⟨Z570,Z3756,Z570,Z570⟩,(R (R u90 Z1317 90) u122 122),Z2017,Z2771⟩,⟨⟨(R u71 Z727 71),Z4020,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,Z2261,Z2908⟩,⟨⟨Z952,Z4116,Z952,Z952⟩,(R u65 Z1676 65),Z2411,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u90 Z457 90),Z3591,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u71 Z1152 71),Z1890,Z2693⟩,⟨⟨Z610,Z3801,Z610,Z610⟩,(R Z1374 u123 123),(R Z2059 u72 72),Z2796⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4038,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u32 Z1537 32),(R (R Z2299 u46 46) u61 61),Z3095⟩,⟨⟨Z997,Z4132,Z997,Z997⟩,Z1722,Z2431,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3415,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1043,(R (R Z4153 u51 51) u115 115),Z1043,Z1043⟩,Z1783,Z2488⟩,⟨⟨Z510,Z3651,Z510,Z510⟩,(R (R Z1214 u72 72) u96 96),(R u110 (R u70 Z1949 70) 110),Z2732⟩,⟨⟨(R u70 Z661 70),Z3841,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R u110 Z2154 110),Z2835⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z4075,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1579,(R u110 Z2371 110),(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),Z1831,Z2560⟩,⟨⟨(R Z551 u44 44),Z3713,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1260 121),(R u71 Z1993 71),Z2757⟩,⟨⟨(R u7 Z700 7),Z3878,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,(R (R Z2222 u105 105) u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z903,Z4104,Z903,Z903⟩,(R (R u32 Z1612 32) u64 64),Z2389,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3512,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1120 7),Z1852,(R Z2591 u122 122)⟩,⟨⟨Z576,Z3760,Z576,Z576⟩,(R (R u90 Z1321 90) u122 122),Z2025,Z2782⟩,⟨⟨Z735,Z4024,Z735,Z735⟩,(R Z1506 u26 26),Z2265,(R u57 Z2926 57)⟩,⟨⟨Z978,Z4120,Z978,Z978⟩,(R Z1687 u105 105),Z2415,Z3317⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3602,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1158,(R Z1901 u69 69),(R Z2697 u115 115)⟩,⟨⟨Z618,Z3820,Z618,Z618⟩,(R u32 Z1382 32),(R u57 Z2067 57),Z2802⟩,⟨⟨(R u1 Z800 1),(R (R Z4042 u51 51) u115 115),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1541 32),(R u110 Z2306 110),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z1001,Z4136,Z1001,Z1001⟩,Z1730,Z2444,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1019,Z4142,Z1019,Z1019⟩,(R Z1742 u66 66),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z484,Z3617,Z484,Z484⟩,(R u32 Z1174 32),(R u6 Z1915 6),Z2704⟩,⟨⟨(R Z628 u69 69),Z3826,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1394 32),(R u57 Z2078 57),Z2808⟩,⟨⟨(R u65 Z824 65),Z4063,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1547,(R u110 Z2358 110),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1056 u69 69),Z4158,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1799,(R u57 Z2506 57)⟩,⟨⟨(R Z521 u67 67),Z3665,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1232 57),(R u7 Z1965 7),Z2742⟩,⟨⟨(R u70 Z673 70),Z3861,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,(R (R Z2191 u44 44) u59 59),Z2847⟩,⟨⟨(R u90 Z876 90),Z4081,(R u90 Z876 90),(R u90 Z876 90)⟩,(R Z1585 u96 96),(R u110 Z2378 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),Z1837,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z557,Z3722,Z557,Z557⟩,(R u90 Z1300 90),(R u71 Z2002 71),Z2762⟩,⟨⟨Z709,Z3883,Z709,Z709⟩,(R Z1478 u125 125),Z2254,Z2896⟩,⟨⟨Z926,Z4109,Z926,Z926⟩,(R u1 Z1649 1),Z2396,Z3295⟩⟩,⟨⟨⟨Z434,Z3557,Z434,Z434⟩,(R u7 Z1130 7),(R Z1875 u5 5),Z2686⟩,⟨⟨Z583,Z3774,Z583,Z583⟩,(R Z1347 u59 59),Z2040,Z2787⟩,⟨⟨(R u32 Z751 32),Z4029,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1517,Z2270,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z988,Z4125,Z988,Z988⟩,Z1701,Z2421,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,Z4146,Z1031,Z1031⟩,Z1746,Z2466⟩,⟨⟨(R Z496 u3 3),Z3632,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1186 u8 8),(R u70 Z1935 70),Z2719⟩,⟨⟨(R u6 Z635 6),Z3830,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u90 Z1405 90),Z2117,Z2815⟩,⟨⟨(R u65 Z834 65),Z4068,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1553,(R u110 Z2362 110),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),Z4162,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1824 u44 44) u52 52),(R u121 Z2523 121)⟩,⟨⟨(R Z526 u67 67),Z3690,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u121 (R u90 Z1246 90) 121),(R u7 Z1973 7),(R Z2750 u125 125)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3866,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1451 u61 61),Z2205,(R Z2857 u115 115)⟩,⟨⟨Z884,Z4085,Z884,Z884⟩,(R u32 Z1592 32),Z2382,Z3245⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3495,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1102 70),Z1841,Z2573⟩,⟨⟨Z565,Z3737,Z565,Z565⟩,(R u90 Z1307 90),Z2011,Z2767⟩,⟨⟨(R u71 Z721 71),Z4015,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1483 32),Z2258,Z2904⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4113,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,(R u1 Z1659 1),Z2404,Z3302⟩⟩,⟨⟨⟨(R u90 Z450 90),Z3575,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u71 Z1146 71),Z1884,Z2690⟩,⟨⟨(R Z601 u5 5),Z3780,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1371 u123 123),Z2049,Z2792⟩,⟨⟨Z778,Z4034,Z778,Z778⟩,Z1534,Z2275,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z993,Z4129,Z993,Z993⟩,(R Z1715 u2 2),Z2427,Z3331⟩⟩⟩,⟨⟨⟨⟨Z161,Z3390,Z161,Z161⟩,⟨Z1037,Z4150,Z1037,Z1037⟩,Z1773,(R u110 Z2475 110)⟩,⟨⟨Z504,Z3642,Z504,Z504⟩,Z1202,(R u70 Z1944 70),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3837,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1415 90),(R (R Z2141 u44 44) u58 58),(R Z2831 u51 51)⟩,⟨⟨Z845,Z4072,Z845,Z845⟩,Z1575,(R u110 Z2367 110),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1073 6),Z4166,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1828,Z2541⟩,⟨⟨Z532,Z3708,Z532,Z532⟩,(R u121 Z1255 121),(R u7 Z1978 7),Z2754⟩,⟨⟨(R u7 Z694 7),Z3875,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1457,(R (R Z2219 u105 105) u123 123),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z898,Z4089,Z898,Z898⟩,(R (R u32 Z1609 32) u64 64),Z2386,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3508,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1113 7),Z1849,Z2583⟩,⟨⟨Z571,Z3757,Z571,Z571⟩,(R (R u90 Z1318 90) u122 122),Z2019,Z2776⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,Z2262,Z2909⟩,⟨⟨(R Z973 u52 52),(R (R Z4117 u51 51) u115 115),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1679 65),Z2412,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u90 Z459 90),Z3593,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u71 Z1153 71),Z1892,(R Z2694 u115 115)⟩,⟨⟨Z612,Z3803,Z612,Z612⟩,Z1375,(R Z2060 u72 72),Z2797⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4039,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R u32 Z1538 32),(R (R Z2300 u46 46) u61 61),Z3096⟩,⟨⟨Z998,Z4133,Z998,Z998⟩,Z1724,Z2432,Z3339⟩⟩⟩,⟨⟨⟨⟨Z187,Z3417,Z187,Z187⟩,⟨Z1045,(R (R Z4154 u51 51) u115 115),Z1045,Z1045⟩,(R (R Z1795 u67 67) u115 115),(R u57 Z2493 57)⟩,⟨⟨Z512,Z3653,Z512,Z512⟩,(R (R Z1215 u72 72) u96 96),(R u70 Z1950 70),Z2733⟩,⟨⟨(R u70 Z664 70),Z3854,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1426 u96 96),(R u110 Z2156 110),Z2836⟩,⟨⟨(R (R Z870 u2 2) u26 26),Z4076,(R (R Z870 u2 2) u26 26),(R (R Z870 u2 2) u26 26)⟩,(R Z1581 u96 96),(R u110 Z2372 110),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3452,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),Z1833,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3715,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1261 121),(R u71 Z1994 71),Z2758⟩,⟨⟨(R u7 Z701 7),Z3879,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,Z2250,Z2886⟩,⟨⟨Z909,Z4105,Z909,Z909⟩,(R (R u32 Z1613 32) u64 64),Z2390,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3519,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1124 7),Z1860,(R Z2592 u122 122)⟩,⟨⟨Z577,Z3761,Z577,Z577⟩,Z1322,Z2028,Z2783⟩,⟨⟨Z739,Z4025,Z739,Z739⟩,(R u90 Z1512 90),Z2266,(R u57 Z2927 57)⟩,⟨⟨Z980,Z4121,Z980,Z980⟩,Z1693,Z2416,Z3318⟩⟩,⟨⟨⟨Z474,Z3613,Z474,Z474⟩,Z1163,(R Z1902 u69 69),(R Z2698 u115 115)⟩,⟨⟨Z619,Z3821,Z619,Z619⟩,Z1383,(R u57 Z2070 57),Z2803⟩,⟨⟨(R u1 Z804 1),Z4043,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1543 32),(R u110 Z2311 110),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z1002,Z4138,Z1002,Z1002⟩,Z1731,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1022,Z4143,Z1022,Z1022⟩,(R Z1743 u66 66),(R u110 Z2462 110)⟩,⟨⟨Z490,Z3618,Z490,Z490⟩,Z1176,(R u6 Z1918 6),Z2706⟩,⟨⟨(R Z630 u69 69),Z3827,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1395,(R u57 Z2080 57),Z2809⟩,⟨⟨(R u65 Z828 65),Z4065,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1549,(R u110 Z2359 110),Z3158⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3427,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1057,Z4159,Z1057,Z1057⟩,Z1800,(R Z2511 u51 51)⟩,⟨⟨(R Z522 u67 67),Z3666,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1234 57),(R u7 Z1967 7),Z2745⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3862,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1445,(R (R Z2193 u44 44) u59 59),(R Z2853 u115 115)⟩,⟨⟨Z878,Z4082,Z878,Z878⟩,(R u32 Z1588 32),(R u110 Z2379 110),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3488,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),Z1838,Z2568⟩,⟨⟨Z559,Z3724,Z559,Z559⟩,(R u90 Z1301 90),(R u71 Z2003 71),Z2764⟩,⟨⟨(R u71 Z714 71),Z3884,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),Z2255,Z2897⟩,⟨⟨Z929,Z4110,Z929,Z929⟩,(R u1 Z1650 1),Z2398,Z3296⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3559,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u71 Z1139 71),Z1879,Z2687⟩,⟨⟨Z590,Z3775,Z590,Z590⟩,Z1354,Z2042,Z2788⟩,⟨⟨(R u32 Z755 32),Z4030,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u90 Z1525 90),Z2271,Z3052⟩,⟨⟨Z989,(R (R Z4126 u51 51) u115 115),Z989,Z989⟩,Z1704,Z2422,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z4147 u51 51) u115 115),Z1032,Z1032⟩,Z1751,Z2471⟩,⟨⟨(R Z500 u3 3),Z3633,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1190,(R u70 Z1938 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3831,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1409,Z2126,Z2820⟩,⟨⟨(R u65 Z835 65),Z4069,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1571,(R u110 Z2363 110),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3434,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1067 6),Z4163,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1825 u44 44) u52 52),(R u121 Z2531 121)⟩,⟨⟨Z527,Z3691,Z527,Z527⟩,(R u121 (R u90 Z1249 90) 121),(R u7 Z1974 7),(R Z2751 u125 125)⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,(R Z1453 u61 61),Z2214,(R Z2858 u115 115)⟩,⟨⟨(R u90 Z886 90),Z4086,(R u90 Z886 90),(R u90 Z886 90)⟩,(R u32 Z1593 32),Z2383,Z3246⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3500,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1103 70),Z1846,Z2577⟩,⟨⟨Z568,Z3739,Z568,Z568⟩,(R u90 Z1309 90),Z2013,Z2768⟩,⟨⟨(R u71 Z723 71),Z4017,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1484 32),Z2259,Z2906⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4114,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R u65 Z1670 65),Z2409,Z3304⟩⟩,⟨⟨⟨Z451,Z3578,Z451,Z451⟩,(R u71 Z1148 71),Z1886,Z2691⟩,⟨⟨(R Z602 u5 5),Z3782,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1372 u123 123),Z2051,Z2793⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4036,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u32 Z1535 32),Z2276,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z994,Z4130,Z994,Z994⟩,(R Z1716 u2 2),Z2429,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3412,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1039,Z4151,Z1039,Z1039⟩,Z1774,(R u110 Z2477 110)⟩,⟨⟨Z506,Z3644,Z506,Z506⟩,(R (R Z1210 u72 72) u96 96),(R u110 (R u70 Z1946 70) 110),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3839,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1416 90),(R (R Z2142 u46 46) u58 58),(R Z2832 u51 51)⟩,⟨⟨Z849,Z4073,Z849,Z849⟩,Z1576,(R u110 Z2368 110),Z3199⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3443,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1074 6),Z4167,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1829,Z2547⟩,⟨⟨Z538,Z3710,Z538,Z538⟩,(R u121 Z1257 121),(R u71 Z1988 71),Z2755⟩,⟨⟨(R u7 Z695 7),Z3876,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1462,(R (R Z2220 u105 105) u123 123),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z899,Z4102,Z899,Z899⟩,(R (R u32 Z1610 32) u64 64),Z2387,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3509,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),Z1850,(R Z2588 u122 122)⟩,⟨⟨Z574,Z3758,Z574,Z574⟩,(R (R u90 Z1319 90) u122 122),Z2022,Z2780⟩,⟨⟨(R u71 Z730 71),Z4022,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1496 32),Z2263,Z2910⟩,⟨⟨(R Z976 u52 52),Z4118,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1682 65),Z2413,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u90 Z463 90),Z3596,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u71 Z1155 71),Z1895,(R Z2695 u115 115)⟩,⟨⟨Z613,Z3806,Z613,Z613⟩,(R u32 Z1380 32),(R Z2061 u72 72),Z2800⟩,⟨⟨Z792,Z4040,Z792,Z792⟩,(R u32 Z1539 32),(R (R Z2301 u46 46) u61 61),Z3097⟩,⟨⟨Z999,(R (R Z4134 u51 51) u115 115),Z999,Z999⟩,Z1725,Z2433,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3420,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1048,(R (R Z4155 u51 51) u115 115),Z1048,Z1048⟩,(R (R Z1796 u67 67) u115 115),(R u57 Z2496 57)⟩,⟨⟨Z513,Z3654,Z513,Z513⟩,Z1216,(R u110 (R u70 Z1951 70) 110),Z2736⟩,⟨⟨(R u70 Z667 70),Z3858,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R u110 Z2161 110),Z2840⟩,⟨⟨Z872,Z4078,Z872,Z872⟩,(R Z1582 u96 96),(R u110 Z2374 110),Z3211⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3460,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1089 70),Z1834,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z553 u44 44),Z3716,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u90 Z1296 90),(R u71 Z1997 71),Z2759⟩,⟨⟨(R u7 Z703 7),Z3880,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1471,Z2251,Z2890⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4106,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1640,Z2392,Z3291⟩⟩,⟨⟨⟨Z421,Z3522,Z421,Z421⟩,(R u7 Z1126 7),Z1866,(R Z2593 u122 122)⟩,⟨⟨Z578,Z3762,Z578,Z578⟩,(R Z1344 u59 59),(R Z2033 u8 8),Z2784⟩,⟨⟨(R u32 Z745 32),(R (R Z4026 u51 51) u115 115),(R u32 Z745 32),(R u32 Z745 32)⟩,(R u90 Z1513 90),Z2267,(R u57 Z2928 57)⟩,⟨⟨Z981,Z4122,Z981,Z981⟩,Z1695,Z2418,Z3319⟩⟩,⟨⟨⟨Z477,Z3614,Z477,Z477⟩,(R u32 Z1168 32),Z1905,Z2700⟩,⟨⟨Z622,Z3823,Z622,Z622⟩,Z1384,(R u57 Z2072 57),Z2804⟩,⟨⟨(R u1 Z808 1),Z4044,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1544 32),(R (R Z2328 u105 105) u125 125),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z1003,Z4139,Z1003,Z1003⟩,Z1733,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3380,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z1025 u5 5),Z4144,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1744 u66 66),(R u110 Z2463 110)⟩,⟨⟨Z493,Z3619,Z493,Z493⟩,(R u32 Z1178 32),(R u6 Z1921 6),Z2710⟩,⟨⟨(R Z631 u69 69),Z3828,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1403 90),(R u57 Z2081 57),Z2810⟩,⟨⟨(R u65 Z830 65),Z4066,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,(R u110 Z2360 110),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3430,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z4160,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2519 121)⟩,⟨⟨(R Z524 u67 67),Z3670,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1235 57),(R u7 Z1968 7),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3863,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1449,(R (R Z2194 u44 44) u59 59),(R Z2854 u115 115)⟩,⟨⟨(R u90 Z880 90),Z4083,(R u90 Z880 90),(R u90 Z880 90)⟩,(R u32 Z1589 32),(R u110 Z2380 110),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3489,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),Z1839,Z2570⟩,⟨⟨Z562,Z3733,Z562,Z562⟩,(R u90 Z1303 90),(R u71 Z2004 71),Z2765⟩,⟨⟨(R u71 Z717 71),Z3885,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),Z2256,Z2902⟩,⟨⟨Z935,Z4111,Z935,Z935⟩,(R u1 Z1653 1),Z2399,Z3298⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3572,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R u71 Z1142 71),Z1880,Z2688⟩,⟨⟨Z596,Z3776,Z596,Z596⟩,Z1360,Z2043,Z2790⟩,⟨⟨(R u32 Z758 32),Z4031,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u90 Z1526 90),Z2272,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z990,Z4127,Z990,Z990⟩,Z1707,Z2424,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3386,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1034,Z4148,Z1034,Z1034⟩,(R (R Z1769 u3 3) u51 51),(R u110 Z2472 110)⟩,⟨⟨Z501,Z3639,Z501,Z501⟩,Z1193,(R u110 (R u70 Z1940 70) 110),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3833,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2821⟩,⟨⟨(R u65 Z837 65),Z4070,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1572,(R u110 Z2365 110),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3437,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z4164,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1826,(R u121 Z2532 121)⟩,⟨⟨Z528,Z3696,Z528,Z528⟩,(R u121 (R u90 Z1251 90) 121),(R u7 Z1976 7),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3873,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1454 u61 61),(R (R Z2217 u105 105) u123 123),Z2859⟩,⟨⟨(R u90 Z889 90),Z4087,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u32 Z1599 32),Z2384,Z3247⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3501,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,Z1847,Z2579⟩,⟨⟨Z569,Z3752,Z569,Z569⟩,(R u90 Z1312 90),Z2016,Z2770⟩,⟨⟨(R u71 Z726 71),Z4018,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1485 32),Z2260,Z2907⟩,⟨⟨Z951,Z4115,Z951,Z951⟩,(R u65 Z1673 65),Z2410,Z3307⟩⟩,⟨⟨⟨(R u90 Z453 90),Z3589,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u71 Z1150 71),Z1889,Z2692⟩,⟨⟨Z609,Z3783,Z609,Z609⟩,(R Z1373 u123 123),Z2054,Z2794⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4037,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u32 Z1536 32),(R (R Z2297 u46 46) u61 61),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z995,Z4131,Z995,Z995⟩,Z1721,Z2430,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3413,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1041,Z4152,Z1041,Z1041⟩,Z1777,Z2486⟩,⟨⟨Z507,Z3645,Z507,Z507⟩,(R (R Z1213 u72 72) u96 96),(R u70 Z1947 70),Z2727⟩,⟨⟨(R Z656 u46 46),Z3840,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u90 Z1417 90),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2834⟩,⟨⟨Z858,Z4074,Z858,Z858⟩,Z1578,(R u110 Z2369 110),(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),Z1830,Z2551⟩,⟨⟨(R Z550 u44 44),Z3712,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1258 121),(R u71 Z1991 71),Z2756⟩,⟨⟨(R u7 Z697 7),Z3877,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1465,(R Z2221 u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z900,Z4103,Z900,Z900⟩,(R (R u32 Z1611 32) u64 64),Z2388,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3510,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1118 7),Z1851,(R Z2589 u122 122)⟩,⟨⟨Z575,Z3759,Z575,Z575⟩,(R (R u90 Z1320 90) u122 122),Z2023,Z2781⟩,⟨⟨(R u71 Z732 71),Z4023,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1497 32),Z2264,Z2911⟩,⟨⟨(R Z977 u52 52),Z4119,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1685 65),Z2414,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u90 Z466 90),Z3599,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u71 Z1156 71),(R Z1900 u69 69),(R Z2696 u115 115)⟩,⟨⟨Z616,Z3817,Z616,Z616⟩,(R u32 Z1381 32),(R Z2063 u72 72),Z2801⟩,⟨⟨(R u1 Z795 1),Z4041,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1540 32),(R u110 Z2304 110),Z3098⟩,⟨⟨Z1000,Z4135,Z1000,Z1000⟩,Z1727,Z2435,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3422,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z1051 u69 69),(R (R Z4156 u51 51) u115 115),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1797 u67 67) u115 115),(R u57 Z2497 57)⟩,⟨⟨Z516,Z3656,Z516,Z516⟩,(R u57 Z1229 57),Z1958,Z2738⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3859,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1434,(R (R Z2167 u105 105) u122 122),Z2841⟩,⟨⟨(R u90 Z873 90),Z4079,(R u90 Z873 90),(R u90 Z873 90)⟩,(R Z1583 u96 96),(R u110 Z2376 110),Z3231⟩⟩,⟨⟨⟨Z368,Z3467,Z368,Z368⟩,(R u70 Z1091 70),Z1835,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z554,Z3718,Z554,Z554⟩,(R u90 Z1297 90),(R u71 Z1999 71),Z2760⟩,⟨⟨(R u7 Z704 7),Z3881,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),Z2252,Z2891⟩,⟨⟨(R (R Z924 u3 3) u51 51),(R (R Z4107 u51 51) u115 115),(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,(R u1 Z1644 1),Z2394,Z3292⟩⟩,⟨⟨⟨Z425,Z3524,Z425,Z425⟩,(R u7 Z1127 7),Z1869,Z2684⟩,⟨⟨Z579,Z3763,Z579,Z579⟩,(R Z1345 u59 59),(R Z2034 u8 8),Z2785⟩,⟨⟨Z746,Z4027,Z746,Z746⟩,(R u90 Z1514 90),Z2268,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z986,Z4123,Z986,Z986⟩,Z1698,Z2419,Z3320⟩⟩,⟨⟨⟨Z480,Z3615,Z480,Z480⟩,Z1170,(R u6 Z1909 6),Z2701⟩,⟨⟨Z625,Z3824,Z625,Z625⟩,(R u32 Z1392 32),(R u57 Z2074 57),Z2805⟩,⟨⟨(R u1 Z811 1),Z4046,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1545,(R u110 Z2356 110),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z1004,Z4140,Z1004,Z1004⟩,Z1736,(R (R Z2459 u46 46) u64 64),Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
