import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (lf 15906349229) (lf 119310502125705) (lf 13134568226422339960868)) (node (node (lf 47832447000599) (lf 126454038577176) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835947558) (lf 16040845519) (lf 15906726061)) (node (node (lf 14832345237) (lf 128657088397396) (lf 14832345237) (lf 14832345237)) (lf 35738221977629) (lf 136904298930391) (lf 208915598770236)) (node (lf 15369412773) (lf 97322144410151951708749891) (lf 139103322218653) (lf 3195173))) (node (node (node (lf 1679517) (lf 3359079) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 120410416455883) (lf 130857454854310)) (node (node (lf 963857191877664914) (lf 138550545711156) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737953558553) (lf 15101206729) (lf 16040943823)) (node (node (lf 12819095703) (lf 138553095848026) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 8265118743802991411352) (lf 17249018049)) (node (lf 127005875364007) (lf 112713432342723) (lf 123710025195727) (lf 3506485))) (node (node (node (lf 5570256915) (lf 3424627) (lf 5570256915) (lf 5570256915)) (lf 3959873587) (lf 6241755205) (lf 136904835915977)) (node (node (lf 7969822186296669536392) (lf 117660227125306) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622839) (lf 1531274456545771588) (lf 1153052362330144976)) (node (node (lf 123708011454617) (lf 136355146301546) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405495) (lf 1810525) (lf 3383707)) (node (lf 1044936280432230536) (lf 56630151028807) (lf 141302345490641) (lf 3408193))) (node (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782372) (lf 7449747535) (lf 13355938164705535475754)) (node (node (lf 981886983952629915) (lf 138551351017536) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576115755) (lf 1540282755446358038) (lf 141303956054201)) (node (lf 11476967587) (lf 106115691421857) (lf 68725718556701) (lf 3178773)) (node (lf 1053944579064422562) (lf 1035941177416278210) (lf 6778806307) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 8560262142083443769540) (lf 127558718357668)) (node (node (lf 10256777031044749778962) (lf 1245208) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 105015777091751) (lf 53331750412361) (lf 15906676909)) (node (node (lf 2214846491) (lf 119861129461846) (lf 2214846491) (lf 2214846491)) (lf 68723570810925) (lf 136903762043033) (lf 1711436585126035516)) (node (lf 56628540137507) (lf 111063963566275) (lf 9298154428528259072156) (lf 3227943))) (node (node (node (lf 647215) (lf 3506535) (lf 647215) (lf 647215)) (lf 11879702701) (lf 129207314800843) (lf 1908841)) (node (node (lf 10330428900450345598996) (lf 109963377180726) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524816023605) (lf 5704933443) (lf 131407411994799)) (node (node (lf 1318945) (lf 128657893703776) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 1794139) (lf 3162371)) (node (lf 11208532105) (lf 125908377182403) (lf 122610245099727) (lf 3424567))) (node (node (node (lf 84672462880915) (lf 3252619) (lf 84672462880915) (lf 84672462880915)) (lf 3959840787) (lf 14027432139) (lf 15638241481)) (node (node (lf 50031738724379) (lf 128655343566906) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 121510599237829) (lf 1153052362061512880)) (node (node (lf 1008911880453079192) (lf 2031736) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115691372703) (lf 53332555816989) (lf 3178765)) (node (lf 58827831894059) (lf 56630687948871) (lf 141302345474265) (lf 3359043))) (node (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 7449731143) (lf 1941613)) (node (node (lf 4093911069) (lf 119860189937736) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 119311441649815) (lf 136904768684216)) (node (lf 29140078338083) (lf 141300197728417) (lf 123709890977997) (lf 3211543)) (node (lf 3288703013) (lf 40136939708425) (lf 7181459523) (lf 3375445)))) (node (node (node (node (lf 17716936713) (lf 3440993) (lf 17716936713) (lf 17716936713)) (lf 7449600047) (lf 8560262142083443753096) (lf 57731273482311)) (node (node (lf 100615985504407) (lf 109963242962996) (lf 100615985504407) (lf 100615985504407)) (lf 104465954168982) (lf 114912858317001) (lf 139104127590573)) (node (node (lf 4228112407) (lf 128657222615126) (lf 4228112407) (lf 4228112407)) (lf 106115557187765) (lf 136903762026697) (lf 1153060608667254972)) (node (lf 12282290339) (lf 55530505150531) (lf 53332690034767) (lf 3178801))) (node (node (node (lf 1695919) (lf 3211631) (lf 1695919) (lf 1695919)) (lf 12953460909) (lf 1053962173398212802) (lf 66527500738633)) (node (node (lf 88520954929301) (lf 126456051843126) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719541) (lf 5839151123) (lf 16040960177)) (node (node (lf 53330676293657) (lf 126459138850916) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244535) (lf 50033349713947) (lf 3227907)) (node (lf 12416508041) (lf 125908377247941) (lf 1004422578034032798) (lf 3359035))) (node (node (node (lf 46732801122323) (lf 3449251) (lf 46732801122323) (lf 46732801122323)) (lf 31339638579221) (lf 14832771277) (lf 16712016073)) (node (node (lf 10404368998033204142098) (lf 109964048269376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526425) (lf 120960776315076) (lf 679987)) (node (lf 2885984291) (lf 864796144299327646) (lf 68725718605901) (lf 3293453)) (node (lf 96218878664867) (lf 118211393167559) (lf 8302034753247350751392) (lf 3408201))) (node (node (node (lf 810733705035423890) (lf 102264782405656) (lf 810733705035423890) (lf 810733705035423890)) (lf 103366442524836) (lf 14027448519) (lf 68726792478797)) (node (node (lf 6241624093) (lf 128656283091016) (lf 6241624093) (lf 6241624093)) (lf 35738222026781) (lf 118761685827734) (lf 2072795)) (node (lf 1315106069726666786) (lf 9445602264933595545760) (lf 139103053766869) (lf 3490073)) (node (lf 7315365933) (lf 12101532530700077023240) (lf 59930162520133) (lf 3490133)))) (node (node (node (node (lf 630813) (lf 3391845) (lf 630813) (lf 630813)) (lf 16040468655) (lf 58829979607107) (lf 13208364209366475784230)) (node (node (lf 118208171532435) (lf 125356405981236) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 15101206735) (lf 61030076833839)) (node (node (lf 12819112095) (lf 123159932829786) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 123709622395033) (lf 17249050849)) (node (lf 15503646887) (lf 55531042054213) (lf 52232909938767) (lf 3375413))) (node (node (node (lf 1812111379) (lf 3342703) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 6241755211) (lf 15638257893)) (node (node (lf 101715631349897) (lf 1490998) (lf 101715631349897) (lf 101715631349897)) (lf 12953526455) (lf 51132995625029) (lf 15906709713)) (node (node (lf 123708011454623) (lf 1867876) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211743) (lf 12765561280206010400794) (lf 3449251)) (node (lf 828759099600830600) (lf 1630279) (lf 1585320401457250336) (lf 3277117))) (node (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (lf 33538930286629) (lf 15906611405) (lf 1925227)) (node (node (lf 120407060603027) (lf 125357211287616) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405433594008) (lf 990910679573102740) (lf 206716307046456)) (node (lf 3422871587) (lf 11806208975238779568176) (lf 53332555767837) (lf 3244303)) (node (lf 129204361715875) (lf 127007486173379) (lf 9445746396616225063072) (lf 3162443))) (node (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 14966972619) (lf 13429720636300764741676)) (node (node (lf 10805813397) (lf 119860995244116) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 119311441764553) (lf 1794235)) (node (lf 99517413499043) (lf 1597507) (lf 123709890928845) (lf 3277083)) (node (lf 11879686309) (lf 128106595147973) (lf 13134568226422340206660) (lf 3424599))))) (node (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (lf 8707709976289488486564) (lf 119311039013061) (lf 130307497435301)) (node (node (lf 47832446984211) (lf 128653061865496) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947542) (lf 8781650092566125297862) (lf 139104127639781)) (node (node (lf 14832607389) (lf 136353669906516) (lf 14832607389) (lf 14832607389)) (lf 68723839311925) (lf 123709622509721) (lf 208915598639164)) (node (lf 125906229502117) (lf 13356277955) (lf 139103053717709) (lf 3227941))) (node (node (node (lf 1679533) (lf 3408231) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 963870386419851410) (lf 1474612) (lf 963870386419851410) (lf 963870386419851410)) (lf 66524816023607) (lf 1008921229322191048) (lf 16040943791)) (node (node (lf 14966579351) (lf 1785946) (lf 14966579351) (lf 14966579351)) (lf 139101174472885) (lf 9150562459341049888920) (lf 141303956119745)) (node (lf 1035927981531652258) (lf 117111478853827) (lf 123710025195679) (lf 3522869))) (node (node (node (lf 10134659219) (lf 3473779) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 7315497029) (lf 16712016103)) (node (node (lf 7969822190145161576584) (lf 123157785346106) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297241) (lf 1531274456545771540) (lf 1153052362330144944)) (node (node (lf 864779649745649816) (lf 138554169589866) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115691405487) (lf 53332555817045) (lf 3178761)) (node (lf 1044936280432214152) (lf 56630687899719) (lf 123710025113761) (lf 3440961))) (node (node (node (lf 117108257235091) (lf 3441021) (lf 117108257235091) (lf 117108257235091)) (lf 11363464596172608782356) (lf 5302214727) (lf 13355929156955920744490)) (node (node (lf 1286173) (lf 1572928) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 1540278906820018198) (lf 140754200363224)) (node (lf 11476983971) (lf 106115691389089) (lf 105180088500219139439820828) (lf 3227925)) (node (lf 1417261) (lf 1035945575865442498) (lf 7181492323) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 8560226109437932765320) (lf 129757741613220)) (node (node (lf 87421443301523) (lf 100067638165556) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091735) (lf 53331750395977) (lf 16980484301)) (node (node (lf 2214846487) (lf 123159664394326) (lf 2214846487) (lf 2214846487)) (lf 68723570810909) (lf 123709622493385) (lf 17249050845)) (node (lf 56628540203047) (lf 1613893) (lf 9298167940976408625308) (lf 3162411))) (node (node (node (lf 148439304618014) (lf 3391851) (lf 148439304618014) (lf 148439304618014)) (lf 12953460911) (lf 981897982156300482) (lf 66527500755045)) (node (node (lf 10330428896601853558792) (lf 116560447045686) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279119897) (lf 5704933395) (lf 1076488969238724782)) (node (node (lf 35736342749209) (lf 136354475212896) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 51133398278219) (lf 3187075)) (node (lf 15637733541) (lf 117111747322053) (lf 122610245099679) (lf 3506487))) (node (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 13758980293) (lf 1908965)) (node (node (lf 50031738740763) (lf 136351925076026) (lf 50031738740763) (lf 50031738740763)) (lf 12416622745) (lf 121510599237781) (lf 1153051262549885104)) (node (node (lf 1008911880453062808) (lf 2064508) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 105015911309487) (lf 51133398294605) (lf 3195149)) (node (lf 58827831861283) (lf 113812943986883) (lf 123709890896033) (lf 3457347))) (node (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447589) (lf 7449862223) (lf 68726792478821)) (node (node (lf 6241394717) (lf 123158724870216) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 122609976533143) (lf 1153058409375531192)) (node (lf 55528894275619) (lf 106115288670369) (lf 139103322218715) (lf 3277079)) (node (lf 7315267629) (lf 57729259986953) (lf 7181459491) (lf 3391829)))) (node (node (node (node (lf 17717329929) (lf 3490145) (lf 17717329929) (lf 17717329929)) (lf 11879702699) (lf 58829979623499) (lf 13208364209916567371846)) (node (node (lf 118208171548823) (lf 116560312827956) (lf 118208171548823) (lf 118208171548823)) (lf 101167352037526) (lf 123709085573325) (lf 9298226494919463764140)) (node (node (lf 6375596055) (lf 136353804124246) (lf 6375596055) (lf 6375596055)) (lf 106115557187757) (lf 119311307448473) (lf 17249050873)) (node (lf 15503515811) (lf 55531042021443) (lf 53332690034719) (lf 3211569))) (node (node (node (lf 13825851550) (lf 3244399) (lf 13825851550) (lf 13825851550)) (lf 1450157) (lf 1679437) (lf 15638257893)) (node (node (lf 119307280507029) (lf 128655075131446) (lf 119307280507029) (lf 119307280507029)) (lf 12416639157) (lf 6107586627) (lf 17248936145)) (node (node (lf 123705863954589) (lf 128658162139236) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244527) (lf 12765570287955625001034) (lf 3260675)) (node (lf 12416589989) (lf 954875284611965122) (lf 1843297) (lf 3391803))) (node (node (node (lf 29139004497941) (lf 3473785) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834789) (lf 15906513101) (lf 2040041)) (node (node (lf 102815008792731) (lf 116561118134336) (lf 102815008792731) (lf 102815008792731)) (lf 16711688377) (lf 120960776315028) (lf 203416228479026)) (node (lf 3422855203) (lf 864796144299262110) (lf 68725718605853) (lf 3326221)) (node (lf 102815948431523) (lf 127007486189767) (lf 9445746397716005191840) (lf 3424585))) (node (node (node (lf 954848893111279762) (lf 105563317338136) (lf 954848893111279762) (lf 954848893111279762)) (lf 103366442524820) (lf 14966989007) (lf 68726792478765)) (node (node (lf 10805813403) (lf 138551887888456) (lf 10805813403) (lf 10805813403)) (lf 68723839311931) (lf 999917878962077846) (lf 2072763)) (node (lf 11611185315) (lf 9445602264933595480224) (lf 121510733455517) (lf 3522841)) (node (lf 11879686315) (lf 12101532530700077006856) (lf 59930162520101) (lf 3539285)))) (node (node (node (node (lf 630829) (lf 3424613) (lf 630829) (lf 630829)) (lf 11745452199) (lf 12175256455500821782594) (lf 131407277777063)) (node (node (lf 118209782145171) (lf 126455917625396) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558581) (lf 123709085556937) (lf 1648378493627121710)) (node (node (lf 14966595743) (lf 125358956118106) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 136904298930329) (lf 17249050817)) (node (lf 100617059360931) (lf 55531042086981) (lf 52232909938719) (lf 3391797))) (node (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 5436448837) (lf 16712016103)) (node (node (lf 6789122479188201341064) (lf 105565599039546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719513) (lf 51132995624981) (lf 17248919761)) (node (node (lf 106113677893785) (lf 128658296356966) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148527) (lf 12765570287405265141786) (lf 3482023)) (node (lf 1044936280432230564) (lf 47833655337027) (lf 1585320401323032608) (lf 3162431))) (node (node (node (lf 10182836931263069331474) (lf 3219847) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 33538930286613) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 102815008776339) (lf 126456722931776) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 1761367) (lf 25233924152)) (node (lf 6644129827) (lf 11806208975238779568160) (lf 68725987057741) (lf 3260687)) (node (lf 837765199746654370) (lf 127008023044291) (lf 6913040483) (lf 3342667))) (node (node (node (lf 47830433718291) (lf 119856968712216) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 16040714443) (lf 15906726117)) (node (node (lf 12684894365) (lf 123159530176596) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 136903762043093) (lf 138554170359994)) (node (lf 125906229436579) (lf 4765294659) (lf 139103322218709) (lf 3391779)) (node (lf 12685025453) (lf 110514274869385) (lf 13134568226422340206628) (lf 3473751))))) (node (node (node (node (node (lf 548899) (lf 3277149) (lf 548899) (lf 548899)) (lf 3288719403) (lf 114912455598217) (lf 129757943210180)) (node (node (lf 47832447049751) (lf 136349643374616) (lf 47832447049751) (lf 47832447049751)) (lf 11437233557518980268054) (lf 1712209) (lf 16980484325)) (node (node (lf 8117414157133615939732) (lf 138552693194836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311917) (lf 136903762043081) (lf 1711436585126035516)) (node (lf 1026919682631049378) (lf 13624713411) (lf 139103053717661) (lf 3309861))) (node (node (node (lf 13691617436) (lf 3424615) (lf 13691617436) (lf 13691617436)) (lf 1450033) (lf 129207314784459) (lf 127558852591782)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 5839167571) (lf 16040911055)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 9150593986187843141784) (lf 17248821441)) (node (lf 11879637157) (lf 125907571876035) (lf 123710025162959) (lf 3359031))) (node (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 7315628109) (lf 15638257865)) (node (node (lf 7969822190145161560200) (lf 125356808634426) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526453) (lf 1531270608053633044) (lf 1071986469257216176)) (node (node (lf 1008894837821505688) (lf 1917034) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115691405471) (lf 53332555817037) (lf 3211529)) (node (lf 1400875) (lf 56630151012419) (lf 141302345490593) (lf 3522881))) (node (node (node (lf 117108525670547) (lf 3473789) (lf 117108525670547) (lf 117108525670547)) (lf 11363446580124630417428) (lf 7449731147) (lf 13355938164155175485482)) (node (node (lf 1946378261) (lf 116561655005256) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051482) (lf 1540282755446259734) (lf 140754200363192)) (node (lf 93469629776035) (lf 106115557171361) (lf 105181121531399715726917660) (lf 3277077)) (node (lf 3020251173) (lf 1646665) (lf 6913024067) (lf 3244369)))) (node (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 100615582834835) (lf 102266661453876) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 1513254010252525640) (lf 16980484269)) (node (node (lf 4228128799) (lf 125358687682646) (lf 4228128799) (lf 4228128799)) (lf 95507501207548606221221916) (lf 136904298930389) (lf 16980484285)) (node (lf 1324087980348203042) (lf 46734143692867) (lf 1826911) (lf 3260715))) (node (node (node (lf 1433759) (lf 3457387) (lf 1433759) (lf 1433759)) (lf 1450159) (lf 1053955576194228418) (lf 57731273498697)) (node (node (lf 10330428900450345598984) (lf 123157516910646) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524816023577) (lf 6107619411) (lf 17248936173)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 51133398278171) (lf 3195139)) (node (lf 12416589991) (lf 125907840344261) (lf 1008928926708908190) (lf 3522871))) (node (node (node (lf 29138736029715) (lf 3408249) (lf 29138736029715) (lf 29138736029715)) (lf 33538930286643) (lf 15906480331) (lf 16712016101)) (node (node (lf 50031738707987) (lf 138550948364346) (lf 50031738707987) (lf 50031738707987)) (lf 16711622837) (lf 119311307415701) (lf 811091)) (node (lf 1335331) (lf 105015911309471) (lf 68725718605909) (lf 3244301)) (node (lf 10994520702001000833058) (lf 118210990497987) (lf 123709622460577) (lf 3227973))) (node (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447573) (lf 100949364644900102929465414) (lf 59930565189709)) (node (node (lf 4093878293) (lf 125357748158536) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 122060287959238) (lf 1153058409375531192)) (node (lf 55528894341157) (lf 7121298999747529801888) (lf 123709890977949) (lf 3375385)) (node (lf 4094009381) (lf 12101532530700077023300) (lf 1876069) (lf 3424597)))) (node (node (node (node (lf 13490135177) (lf 3514795) (lf 13490135177) (lf 13490135177)) (lf 11879702695) (lf 50033081278531) (lf 13208364209916567371814)) (node (node (lf 118209782161559) (lf 117659824472116) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552431766) (lf 14027448525) (lf 1957999)) (node (node (lf 10805829787) (lf 138552827412566) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 136903762026649) (lf 141304224751841)) (node (lf 12282355879) (lf 46734412161093) (lf 53332690001999) (lf 3244337))) (node (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 5436448843) (lf 136904835916005)) (node (node (lf 119307817394327) (lf 136351656640566) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974297) (lf 6107586579) (lf 17248936113)) (node (node (lf 106113677910169) (lf 136354743648356) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244511) (lf 12765570287955625000986) (lf 3350935)) (node (lf 15637815461) (lf 1026932878649893058) (lf 1585320401457348688) (lf 3440955))) (node (node (node (lf 46731190542357) (lf 3506553) (lf 46731190542357) (lf 46731190542357)) (lf 33538661834773) (lf 14832738501) (lf 1908937)) (node (node (lf 120407194837147) (lf 117660629778496) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184537) (lf 118761551593620) (lf 2039929)) (node (lf 6644080675) (lf 860289795624386718) (lf 53332555767885) (lf 3162383)) (node (lf 129205167038635) (lf 127008023060679) (lf 9445746397716005126304) (lf 3457353))) (node (node (node (lf 954862087519248530) (lf 109961363914776) (lf 954862087519248530) (lf 954862087519248530)) (lf 101167217803412) (lf 16040730831) (lf 68726792429645)) (node (node (lf 10537361557) (lf 1638472) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 122060220711062) (lf 1925339)) (node (lf 12148056227) (lf 9445602264933327044768) (lf 139103053766861) (lf 3162395)) (node (lf 11611234469) (lf 114912455614661) (lf 55531981545509) (lf 3359063)))) (node (node (node (node (lf 147339658756124) (lf 3457381) (lf 147339658756124) (lf 147339658756124)) (lf 16040452267) (lf 12175328519692063703115) (lf 131407143297191)) (node (node (lf 118209782210711) (lf 128654940913716) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813337) (lf 14027432137) (lf 1648378493358686254)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 136903761928345) (lf 141304224555201)) (node (lf 127005338427555) (lf 11953868503918762827842) (lf 12913153249393756454942) (lf 3424565))) (node (node (node (lf 5570207763) (lf 3359091) (lf 5570207763) (lf 5570207763)) (lf 3557187619) (lf 6241787981) (lf 15638257865)) (node (node (lf 7969714099905612644488) (lf 109963645616186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184567) (lf 46734814781461) (lf 17248919729)) (node (node (lf 123705863938201) (lf 138553901154406) (lf 123705863938201) (lf 123705863938201)) (lf 34638576148511) (lf 14967087323) (lf 3514795)) (node (lf 1044931881714614408) (lf 56629748359235) (lf 123710025212113) (lf 3350935))) (node (node (node (lf 10182981046451145187346) (lf 3375485) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 31339638464533) (lf 5436465223) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 128655746220096) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399019) (lf 47834326425623) (lf 206716307046456)) (node (lf 87650737709102135901454371) (lf 11806208975238511067168) (lf 68725987057693) (lf 3293455)) (node (lf 1053937981860438178) (lf 127008023109831) (lf 7181475939) (lf 3490125))) (node (node (node (lf 30238650343447) (lf 123155503644696) (lf 30238650343447) (lf 30238650343447)) (lf 31339772698647) (lf 14966972615) (lf 16980484331)) (node (node (lf 14832378013) (lf 125358553464916) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 119311441764505) (lf 2072701)) (node (lf 12148121765) (lf 5033730115) (lf 123709890928797) (lf 3522851)) (node (lf 12684992677) (lf 119311039013063) (lf 13134550210374361710628) (lf 3490135))))) (node (node (node (node (node (lf 141841429446674) (lf 3342685) (lf 141841429446674) (lf 141841429446674)) (lf 3288719399) (lf 128107668906181) (lf 129757943210148)) (node (node (lf 10256632915856673923090) (lf 138548666662936) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11437260579666835849238) (lf 53331750412365) (lf 15906676941)) (node (node (lf 1302559) (lf 1736788) (lf 1302559) (lf 1302559)) (lf 68723839311901) (lf 119311441666201) (lf 1711436585126035516)) (node (lf 1368103) (lf 13624729795) (lf 8265136760400524181660) (lf 3162407))) (node (node (node (lf 385055) (lf 3457383) (lf 385055) (lf 385055)) (lf 167129056133164) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 31337759301641) (lf 105565330604086) (lf 31337759301641) (lf 31337759301641)) (lf 35737953542169) (lf 6107603027) (lf 16040911023)) (node (node (lf 8191210140627843104918) (lf 126458870415456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472861) (lf 9150593986187708924056) (lf 1157563659344150720)) (node (lf 12416508069) (lf 117111747289283) (lf 123710025162911) (lf 3408183))) (node (node (node (lf 10403111059) (lf 3539315) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 100344827939109294114947140) (lf 16712016101)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 1531274456545656852) (lf 1153052362329948336)) (node (node (lf 1008911880453079196) (lf 138555109113976) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115691372719) (lf 68725987057755) (lf 3227913)) (node (lf 58827831877675) (lf 56630687883331) (lf 123709890961617) (lf 3547567))) (node (node (node (lf 117110136283283) (lf 3506557) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 6375989319) (lf 1071986469458493610)) (node (node (lf 6241361947) (lf 117661166649416) (lf 6241361947) (lf 6241361947)) (lf 11584825526706189451290) (lf 122610110881943) (lf 140754200232120)) (node (lf 1351717) (lf 106115557105825) (lf 123709890978005) (lf 3326229)) (node (lf 7315234859) (lf 44535120453701) (lf 6913024035) (lf 3342673)))) (node (node (node (node (lf 13020446866) (lf 3408225) (lf 13020446866) (lf 13020446866)) (lf 7449468967) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 118207768879251) (lf 105565196386356) (lf 118207768879251) (lf 118207768879251)) (lf 104465954168998) (lf 1513262256791076940) (lf 139104127590605)) (node (node (lf 4228112411) (lf 126458199326806) (lf 4228112411) (lf 4228112411)) (lf 95509714830349899919622172) (lf 123709622493337) (lf 16980353213)) (node (lf 11745419427) (lf 55530236715075) (lf 53332690034775) (lf 3309867))) (node (node (node (lf 1695903) (lf 3342701) (lf 1695903) (lf 1695903)) (lf 12953460911) (lf 1053962173398221003) (lf 66527500755017)) (node (node (lf 10330428900450345582600) (lf 125356540198966) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11511056563710617616408) (lf 5839151171) (lf 16040960209)) (node (node (lf 53330676293661) (lf 1835104) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 52232909905947) (lf 3219847)) (node (lf 15637815463) (lf 125908377215173) (lf 1008928926440472734) (lf 3211577))) (node (node (node (lf 46730922074131) (lf 3424633) (lf 46730922074131) (lf 46730922074131)) (lf 31339638579237) (lf 14027432133) (lf 15638241481)) (node (node (lf 10404224882845128286226) (lf 1523770) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 121510330671253) (lf 811059)) (node (lf 2617548835) (lf 864796144299327662) (lf 51133398294557) (lf 3260685)) (node (lf 10994736874783114616866) (lf 127007083520195) (lf 9445746397716005191888) (lf 3342661))) (node (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 14027448523) (lf 59930565189677)) (node (node (lf 6241361941) (lf 126457259802696) (lf 6241361941) (lf 6241361941)) (lf 35738222026797) (lf 122060287959190) (lf 2072811)) (node (lf 1315079681447600162) (lf 9445602264933595545776) (lf 121510733455565) (lf 3424537)) (node (lf 7315234853) (lf 12101532526851584983048) (lf 57731139264549) (lf 3473749)))) (node (node (node (node (lf 13423018121) (lf 3375461) (lf 13423018121) (lf 13423018121)) (lf 12819243183) (lf 58829979639883) (lf 13208337187768711561254)) (node (node (lf 100615985488019) (lf 123157382692916) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 14027448521) (lf 61030076833871)) (node (node (lf 10805829783) (lf 1753174) (lf 10805829783) (lf 10805829783)) (lf 139101174472891) (lf 136904298930377) (lf 141304224751809)) (node (lf 15503581351) (lf 55530505183301) (lf 53332690001951) (lf 3309873))) (node (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (lf 1581233) (lf 5167996997) (lf 128108608659657)) (node (node (lf 119307817394325) (lf 138550679928886) (lf 119307817394325) (lf 119307817394325)) (lf 136901614297269) (lf 1744981) (lf 16040730801)) (node (node (lf 123705863954585) (lf 138553766936676) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211759) (lf 12765570287955624935450) (lf 3416479)) (node (lf 12416589961) (lf 1026937276964839618) (lf 1585320401457348640) (lf 3522875))) (node (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 15906480325) (lf 16712016073)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 16711622809) (lf 120960574849172) (lf 25233924200)) (node (lf 2886000675) (lf 1581121) (lf 68725987057749) (lf 3211535)) (node (lf 102816082649251) (lf 118211393151171) (lf 9445746397715736690848) (lf 3490121))) (node (node (node (lf 954862087519273109) (lf 116558433779736) (lf 954862087519273109) (lf 954862087519273109)) (lf 103366241058964) (lf 13893198023) (lf 68726792429613)) (node (node (lf 14832345243) (lf 117661971955796) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 123709622509781) (lf 1925307)) (node (lf 15369281699) (lf 9445602263833815416992) (lf 139103053766813) (lf 3244315)) (node (lf 15906218155) (lf 119310502125765) (lf 57731139018789) (lf 3408215)))) (node (node (node (node (lf 1417373) (lf 3506533) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 113813212455107) (lf 130857454854342)) (node (node (lf 819742003801809042) (lf 136351522422836) (lf 819742003801809042) (lf 819742003801809042)) (lf 66524279136309) (lf 15101206733) (lf 16040943847)) (node (node (lf 12819095707) (lf 136354072559706) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 9150593986187843240136) (lf 17249018081)) (node (lf 127005875298467) (lf 11953940561512800755778) (lf 123710025195735) (lf 3473717))) (node (node (node (lf 3422740499) (lf 3391859) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 7315529805) (lf 1908967)) (node (node (lf 7969822190145161576596) (lf 116560715481146) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639129) (lf 51132995510293) (lf 15906513073)) (node (node (lf 123708011454621) (lf 1884262) (lf 123708011454621) (lf 123708011454621)) (lf 11732417495893935505438) (lf 999920078253801626) (lf 3547567)) (node (lf 1044936279761125512) (lf 47834058006599) (lf 123710025179297) (lf 3375425))) (node (node (node (lf 86321931657363) (lf 3391869) (lf 86321931657363) (lf 86321931657363)) (lf 33538661720085) (lf 6376005711) (lf 13355938164705535475786)) (node (node (lf 837756402579759250) (lf 136352327729216) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487963) (lf 1540282755446358086) (lf 206716307046456)) (node (lf 11208532131) (lf 11806208974138999439392) (lf 68725718556749) (lf 3326223)) (node (lf 1053944579064430763) (lf 963883583378350274) (lf 6778806339) (lf 3408207))) (node (node (node (lf 47830836387863) (lf 125354526933016) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 16040714439) (lf 15906726093)) (node (node (lf 12684861589) (lf 126458065109076) (lf 12684861589) (lf 12684861589)) (lf 35738221977645) (lf 123709622509769) (lf 208915598770268)) (node (lf 15369347237) (lf 5570601027) (lf 139103322218701) (lf 3178789)) (node (lf 15906218149) (lf 128107668906183) (lf 13134568224772871192612) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194c5594b1b907e1b4a58cc1770c0d2c5e2538976962b08ec11c88a4962713ec2694b11824213d255ec5db0bba24ea545ca8b157a2ae23aac8590ea928b61c2842c8ed7184c51685f88eb71b4c55e84de810f00ac043875b106a1daa587c23b04c11fbe26087ef0bf92c3633586fe961719a437f47ed90a21fb240dc85110351dbe428876e960708e4535829b16052c2632986e8960f1be41a947d390a21f4a582c4f912c12c0e43187a905051eb63e387ac9603002c1ed809f09e92bfe168836c95fb0f0c26f86130ff7209c3fd4afb8326188257cc9df0db12bde36b8af5946a1302579c649142926f60c086390c111fc63f889bd04c52bc655f828295df19243654aed8bba17ea3acc75900552bae1e184e2936326c436b4ae98c661812573c4ad0b1e2ae2409c81510252b960988ab915b32b642db4ae38cd2181a570c2eb0e052b7e17c870295bb0b043724adb8c5e1b5a56cca2f10192b5e43487a304c12b564ee880e95a708e41304acf80962b3a568c09514912b3e1c584d4959b0f543208505081d2b2e09885b69593015c13247a990a21ea2412c85110492b1e04a82bb01852b1602b8a6f0db92b0e04a80c295830ab436d4abf8ffa20543d54abd8fee218441f4abb945e212a55cc08109c12ad655a8262956f12942604ab5945e1e62520c63114822642559c2cd0dc92ac625284c2955f29042fd49578da6255c36e47c5833e189239fc73f0f892ab60b38274955718ac36b4aa98786185a553c6290dad2a961588376872f0e5c2fc4aa3895e1caa550c081153f0cc41414a9d8e321c4230dc61b052d2a6e1c584d6953319ac3804a97895212ac4b64a9592ce0a0a549c5dd0cda0e6c2fc4a918c762a3e38986e48f4b1e94435876c951b012c13a4a8b84821b4a544c4e307d202aa396c85b0e591d2e3a5802a950f0ee42714a858102138a541c1ed03d20d7a540c239050529fe029826293d7015c4f54a7d85da0d6a53dc2a904760bb413047498e92007253cc2ab0db529de18182a912b729b4381484f92b6213a53ac4a514e7015c261496f8c620e642fc472b8e5625ba538c3c309bd29be42a89c3098529b643187398e72213c36d4a6b86061c0a534c05704c5299e1cc85f90fde13023abc0950ead1f6642c87d89423127c5084a658572298e0cc81c0938f0c9c4e34a6188a6113c302419d8d4e06743104a5f85720a3a52ec13f0b02174a51bc3dd146d296e22c80250b021a4a52cc0d50a7d295e22a83b294ab11541db4a53922e13ec4834a51822e04841b945758aee15d2527c2d10282030a526c5190bad292e1e9861e949313f42784a478b4a173a522c3d509e1290e11b836e9483260c36b4a3f8d9608643604a3d82ea28ee0c781be947327d436b47d590761f5251bc6a50c3d28d64dd884c8e7b1fc436c873d10a928ce00a80c08feb26ec26347418e821fd426f4a318a121ba23fcc8510ff128be43587f4945b208440b4a2b8302192c3034a298786184a513c2b9141528960c0864b0cf6181a4e9c2c513a5202642c880894470c44138475f858a08dc1b6473580561cd43af4a2185f20b923f5c7eb10c2203a50fc6d1098928761c183e094370adc3744a198d0e009250bc9590e05207640e8990942b0ebc3024a138d161b2a508c6870d9527ee34589fa92b325643ce4a0f92b21fb2506c5db0c2d282e1a08290941306643104a0787aa187a502c21f0065280e3f887030e7a219a500c7c10f3721843cd49ff8c5e1b724fec59f09dd2066430881893f71a340124771902a1dc24fcc3ab09a127de3d2886b0f7d27d639c884e8eeb21643ba49f3909e21443e149f18cae26e24f7c41f071127b611b837493d7129426249e9856e0a424f3c2f30e0527961d384d08d231a4401249e385a61b924f0c70313bf21344eec86110bd1cde2a3873710be1c0a4edc199052527662d384ee93af13ec37149d585620a424e9c23706ed272e4e582608f471cfc3d149d185a6273e11b81c0939b14044ca49cb8f361cdc4e4c84d0db5271e1928024938b0acc14949c38e7a1fc240ec4c50fdf207441d87ee938309944dfc7f1137b20543d049bb90c21faa4dcc2cd0dd126de3428606936b0b1418889b3830209c24d8c613135f208442549ad8a8e1c0a4d5c3c10c251e264248788857b0af437247b18e821ec2373c2bd0dcd26a61ea899a8faf1cf43eb49a78792137c2358612934b0b244d1c7210dc926861ea8624933f178c369499d895a16641e484de933713e4278498193021e6a4ccc2b70525265e31d89958e3e1b8a3c6c779106a1e324c9c23b05f20982410c86b104126461cc85fc931f176c2fd498d89f613ba4c5c6090c0e115c34480249313182430384570765261e23f8985844600ca332c5dd0cc9260e40c898190c221324bfc87d00ae225a413c83b104d25f60c4818b12bf257c003497b8096130a39dc73b103925e6040828292ef0e64260497590fa147447549738e6e1e6c13149718c9a18124b5c00702da25aa2bac57500491d5e28384f08e971d5c397c01d0e5e1d2a4b7c729000d25b6003896b803a1ca442c874892d30a044b3c84b12cb21ac3d2496386061c024b0c3d509d9257e015872d10b61d5a4aec7570055256e37f89598e72218a4abc83d10d6212a4aac2bf0185254e04a84f092a30664312494f80da13524a6c2a30db5) (q (ReplayFast.packedGroup 6 0x1e7440d826904c2014c02686cf047a17ec2fe86750cee0e3c4b64bef8e422fba62ac3ab1821247e37a891e98a71a7c3104c5190c62b7a523c499148d313e516853e989b11fc50e4c4b87162ba2624c3b115d1311e24f85d8988b010c0384c4389021aaa620c05714f230fe4c08262987b05440f281ce987705540b84c3995761b6a61bc0e70ac52b8e0b38ae28157015c05547ff8ee61ffa373c7230dcd1f1e42e87c70a6530d63db88689867270c3e44c318282174a534c2a714d130be1fc8383076930b62d385a500651a4634786909857142c614c57b09a5258627f8960984f18ec3744c258aba308e17e8702984307bc3804c1f85f61c0260ec38508960ed23a3c7470e99306e098805c98331bc44914c17894e130260ac3bb1811304e02584d6982313e42684089806e02225f5c4fd09a5056e0ad8bea92b3256456f4c0f92b2098a604c4af09bd2c4e4c68b130086302256acadf15aa16d25e2c2a71789303625284de8f7b14743de4c0b8a0a2582604c4fb162613445fe8071070614fc01086f5180f11dc2164c058cf61812402c557100926de31989b6980715240648534980316e421e85b697ff06843134bfd81ea011403849678db2259c4954b5b84762d6a5fdc637140d2d6e17b8b5a94ff08ec17b8a7e978b08ec5e24bf985f61c040f382e297ef11242514bf585e604c41ad4bf393ba2b7a5acc55716b12fc607e80c4886b10d42da480594da2b7a088c6f5128902b6088810d0159158e2b187331009122e2ad848a97df191c15e4bed891216e25f5c65d039d2fa61d7860c97cf0ebc2684be5875213425f1c50917512f86255805109852f7e413875c8dd719443754bdd88d2137a5edc5dd11392f6631e8a0697af17842ef872c97ab12a4255872c97a70e2c3044bd182c6076a5e2c2ed17892f3e2528916979b238c19888b8948b141c5224bcb87ba00ca5e4c4ab00a229ba3c6c0d10f1a073a5e3c399098d2f1602b8b7f140328041314bc3894a13825e0c2ed025a0d6a5dfc23b05ee2ef602c82629777046c1b94bb98c66181a3abc3d50ead2ede3f0848c94df29bc36d4bb58a962e1a5d9c69f0c3d2ec61c184f4897b099436684bd0bf9270602b89c114e52ebe25484ab0e5525de253854312ed2eb625a8730959f20643cd85fd159e09925d5c4fd175302542774ba78bd22e9625987de974713f4268448b891616d25d0ca6109452e7e04a8290973b12d425980cb12bd1d063a0884a973713141328b998716059c3044b9780ae150c2614b9585aa1bb25c9c47f07bd2e4623884a2971f01e41484b8d819a25b25c5c6ef12892e2611d87de970f0e6c2604b1b925e245c2c7892292570904140486b89aa0e0c27848619256151c48f485b88e611f4207485986620bcc1ac44078806101c362485193be2a62424c06f064209ca272c08109c9211e49785471245211610e822102c9210e31e861e908311f423c8388907720ec41ec9450cd624e241dc945101624e241acabd0cd617e240ac9451272238c1798a98901717742fc4803805a16ba400c4d5020213423fec09b0521137626e82848f7b1904374401d8f7a00723b3c7bd0ecd00ae405802a8e6720d43994007906a001a398c8490e611e0e42487828ec721243b1474790921d1a3c0c85b0f011eee42c87ba8f1721643c5478790b21e1a3bec8510ef91f7e4308b1a82bb21840ae47dd90c2200a3d9c8610f651dee435877a8ea721ac3a947c790d620023a7c7c70e9d1ede3e387b68ee71f1c3b94447902a111a3e5c8150ff90e0641d83808da7211c36947c9908a1b4a3bec8410da51dee41e86d28ebb210c369446d8fbe11b2223c7dd088d0e063e583808ea71f241c0415d8ef605723a7c77d02b900ae3ae802a803b1d4c00e474d8e9a0072399c74f0039001e39980068e631cc4003476b8bb61daa533c62d14cd2b161558ac49657176c5954b858c9a278a5a8c2d716a12c9e15d8b2694bb1c7452e4a2d889628b25c1cb2512452e0632686e88e53176c2f285e7000e05c439488590efd2dfe09882a706b52df600a80c2933f17542e781410a4520fe430883f133d2dee09d837696f3120423986c896ef1b0c23a86ca947318c451c4b75802a103a5b9c29d12f12dc61698721168520b641d882c96df2d9c36d4b6d8352102a5b5c01501891e76428879c905721844154b69875a18325b3c85f10992d9625688f696c719fc34080248eab1d540154b6183ee07725afc55d06161c0a108c211041e0a025aec0530616098a5adc0ef04c51d4600e880b0ea12d662a388f88b9b173436544538d86114c3644b5782360dd25a2c2d316891cb639680068f9b21243e64b558096098a5a9c01501752d4600a851d01852d3e2a386fe90bf218442f8700969b14743744b4b8312179c30a4b498cae1ba25a3c11501e605125a2c7210ca61b925a1c64d0dc92d061758700884f109c1c44b3f895a23e259ec72509421b2259dc3ad0c0928663448a1886a30664147419f833e0a5a1a7c351005a0d3a59cc3df08e211fc3624b37869a261a59ac21d03b92cce2c28583004915fe2bf858100492cc62ca85b908ba137a597c02100460cb2596c12506a52cae31586d9135e185a594c27504e203fc0394b27869202441484b258df2233a591c8c905e62372590c4530945299e2ed8a66963f09041988280963b) (ReplayFast.packedGroup 6 0x17426e2c0f90285370e31986209b83153437f4dbf8c620e641f64dbd87a213b26c9c6551b2536ee152888a9b731c946934db7831205ba6dac1410bad36ce32a86ca98e708d41bb40998132003a5fbc669090a1b020dbc1b718e511be2378bf69b63022c0074daf84460a3a6d6c123024a0a422e1c5c3027e2d8c3634dab832a297a6d4c193037d369e0d086209b4b11f450246eb8a2e0b4c375476b878618b43b54da3911a09044454a9f85362a7a6d0cc850dfd011e02380de9b3f223c445886d111a2d66150833117e924665ac88fb0a9a24626cec09309dd1fae09887eb14e533560ca828e9467015c1538cd48293051c0a480f9146525ce4b989789b370f8c6ccc40d081e113c1db4d978242261a6cac0150385364e00a81c09b2308840194d8f813a13ba432c62d10c931061558c40956b08e455a48358cb220d2576c66f15d9318611d8c60994f0ab46534ab5853a2ad25f6c2a717d931263438c489a231a9c6884c9b8572326a5e8c4f71851056e0f3815a83b7086c5e8416182c2076a62fc04718bd363620684710821292e52580329b17155c6c4c9e10dbd361e1758d85809609ca569c30305362b4a6c1c095056a0a4a6c0c00900e135fe32389a49afb1fb443186fe9af70be46514d7980ae0a741314d7780da35d616582749ae70bac5b74d7185f21c026b7c2d70dd135b626e8ab890cb176c4324b6796ce1b5a6b5c191051d35a6165851300da2daa1e4c3c918e1359e1ad835f0412089a65fc35b06be1cbc1048cbe9acb08e41424d638472218c3d48284829f17840a785fa9ac320642fc4b7384722dca6afc00b00e1357628a8c2698e731fc639840e83d707ac0f8835e9ab7176c30a4cd1854e33426acc66b0bba2a642fd8d5785d6059c1384d558a8e2c326a9c1c30382057c0c240eb81d60d6a6a8c3030472098a5a0c6691681353e2528af69a9b0c1c6a5c5610e050e562af8395098118d631a86e4873f17c41cf4bdd85720d42235c46b17b935260bd82769a8f283c65d4d4585e61c026a1c18104ed254631c8950965309d40218b28943f015c50f4d4183d60d6269fc6d7130617f269ec12b06b534ee33585fa9a731d8c02d4af995f21bfa69bc7e3091934d6663835a90cb155c1cc85f90e76219437f4d338fbe1e9c4bc4d318cd21b12697c06d09a534b62078c73082134ae15882729a530bcc4524d27846e1b0a56ec65315b9137636884dc9a4b09c4691c31906360092690c27504e2181c30480ff08ae08040124d1f8c8626e268ec459020600925d6c4b31759346e31e83d509fe346630f84ed0d4e30b268bc4a712ad3456250850b0b9d344e27b84ec9a2318fc687c1970c410e5e33a83969a1b1c6c11b86ca9a17128439285d89a13007441786789a0f04bc2ac85b698130484050437b86f63022682c4570769340e225842a99270ab464947398e721f0a67dc5e30ef9076e0fa81da86c70c8c1b18cfa9a0303e41b94cff8de60d5267ec0fd028933ee07c827292d70e6c1c9896a88cf138c23384e099b30ae466c4cf982d608f41324cf7810202a267ac65119c933ce36e8a35946a1312678c6530dd925664ac899299df19dc182870099db1abc2ea4ceb8d3e33a631f8a0899cf1c54672c5170dc5338e1e18ce1895a163c26f4cdf8b5613ba66ec5530e0509a6185805304d1336e10a837499b30d041a84cd7830e06fa66ac1310151334e3a1801099a3155c5f686d114e5333e256858f09c133362ab8ab699971c5c3724c5b8c86316a505c2bb012a282a664c0950a0627f2663c9dd0f81331615982749987083410383589983091425587de997f1e4c113445d88ba123a22fc5bb08be1232646c399191a25ba65ec54d0e0532ee253854d098507a60f483589973089c1af4cb78aae2b7a65ac4fd09a932ce2ab8a6a99631e0c0b84caf93ba29aa5dec5410ba50c061808bbc995b1b6c4f9c9f306b529f614d833114f932ae3aa8791044d32a62538a6e994f0c0c6204ca593be25325f6c30300ae155c131879d10c629aa2cac59517d92a2602b84a518ea098c3cc87a1145e1dc454446eb8e421baa651cc0f0e012aee36d8abb09c517de3e486d30fbe270c3d1884d098a09942fb86dc94871c6c521441b853e20121bec37d08352bc60408af11571322664487aa98c3129c6304085810a1382650c96505090c3639987b90619318602b8c60993f1dec4254bc1866a2f0264ec2f916dd326e0ca834705290bfe0b682ff04c132662b884d68be327742f886fe897f12fc1324c978d3e2f622f8c9bb0fbe17c42604c95846e070a649c13106b61f0c4fa8ac099231dfc0b74c8f8bbe17843954c8d8d9a1312645c7c919131f2c5424ab5894a015c55a8ab8818b03140608117028d1fae3f585b6990f0e6c1c9896c990b1dec42e47098cee0c143844c8389ee134a576c16d15d9320603682728ff7138c3fd861698ff19442084c7d878e0f244af4c7b86520cac0124c7986620a0c63bc7ad0da52e5e2538b9698eb129402b87f18fe21312639c38307c531c62ca84e498df0204444497392e61e9a636c1810c0d31ae367826098d3046c0a1496b82d625aa633c3090cee1c02632c5e1047a1f7a631c2b7051d318617c854d04c626fc2614c5f823a027a62ec283041a0a121ddc4af0776138a62dc199058206fa62cc04d047e098a62bc303054e))) (q (ReplayFast.packedGroup 6 0x2a9e3788aa710c6252c471864b0df2233c6a28f2f8dea20f2553caa712912eee0928bba9e5b08ec3bd45c3845e1a8c2e143258d1a0c943884f2b86260d0c1b944bd90321e6c25e87de8feb390c02b87f510993ca6162817d03713c4e3a28f129e4f095c7324f2585721ff66b587fd001d3c8e1e184e488c311a42308dbe9e430e5c36683949e3f095c2624c238ac2308a78ec237058a1c946ff836e9e37131c2608059152d075634081d49e330c647524c1f8cee307a78bcc670e913c5639289d29e2700441f94f1185a205041bb4f0f918e279c46d4f0d8e4a04e44e94f0b917a279c4684f09820200920eac319046607540be82029e0f0ac41474f05830e0a3a781c6a3045e0d0c2e183729a8335042fd4f01888a17e2075c8570e7e21344ee830701d61c0a6a5c30b1a953bfe1cd86750bf13bf640c89dd1ab13bee3928141149903ce08a80f302853be625084ff0b9d3bde1e6800e9deb386c1484981930229ea779c06709ad3bc6046800e9ddf01a413c47358bca184a21dc7350fce10ea776c2f904760b8a21dc3ef07e210ec2474eeb91e623ae472855711d52a9e4fa8aa69dd3173c1b485d09c030b1c7004ee7894a2baa74bc5691d2d3b962818db49dc7134426b806d0a493b862e583729dbf176c5144edd915a155c4554ed19da224a276dc2b304e53b6611b82b906d93b5e2528a709dab11cc24086c683a7074c0b2499f8e4a267a769c3111cb93b462ab89009cd739ac01948038062200a767ceab11fd3ace75989149d573aac49e4ecd8e063a2c4468a6b11753b2e7458eb911193b262878d2e9d8f11f41f04ec5979a233a761c8cd1186155c45f4bcf979e241a760c06b1c113afe45182a911c53af615982709d77043c06841cf85ce0b9410581ce9d730c0c45d4eb78786178c120875a9a0303fc6804eb580ae3992759c90b0aae23da758c7a90f6905be70c816e9d5b3ab44554eaf9cca03bc57b4c9f993e1b5a61fcc3f0db13ab619888d29d57155c4934ea9853e0aac4374ea782e60592752c17d04e13a8e23d8a2c9d4304e46854e9f85f20b9a74ec4f11b47010c0074b15962a368a74dc56714a92c8e7448703161a2c8a6cfcd9f112d3a66090803293c3278436b47eb925e241c45188e30fd6222274bc56d00493a5648284a512293a160178e849d27230404088709c8b37fc722473d8e7a2ada748c2b504e93a3e090811f1d1b01240074e8b85f20bcc4474e89918a279c46c4e879bfe09ca10bc223042d3a1601883549d0709046f64e5b8dea396a691cd2304ed3a0615186d89cff22bc152887e9cfb252473a86d89cf7112c1c283b29cb7192c72d4d8b920e233c471892f05e6362a73cc23b05da0b92653c907119e238c4518889129208ec6534e5b8de2396a73bc4f71ce539d645c829f1145396e3298e5a9ce713bc276803301360f5c0074e7187060f7a72dc38b1cb5037e02280de9cdf24e448388f5129624fc41e8865125d39b60b38d3e9cd7075c0b24e699bee1b62733c7250d8d037e07a80de96272c4c6fd4aa9922e24fc55488f49cb718a472d4a2184762882732ca350dad398e2f186149cc337fc15882709cbf230425288be9ca7394c47e4e5d858e320272dc94912961b5c4c1883a9cb30b341384e57957a24cc2f189309cab245c4978ccd120d394e2ab89249ca3177469f4e4f92c61bfc4698e4d8aae235a725c403089e0eca21cc4390ac539261e184a507da1f5c3e44db58e4a36d26adc62b1ab626bc36c4e4786760cf44ae4e4583020b1413c4e43855627fa720c6990c2938fe37a8922988f1c946234e3d868e0dd271dc2370c7e07026b6c7f70f4e35b271cc3a1081611241c44e01804a37fc7004e3782ea36a2526c4a1149938d63258ddc9c6709243bd4e318c7205dc4c44e2f89fa34ba65ac17d04f12e360368cb4819303245c64c35986a0b92716c0950a0613ba067c775019d38ae27c8dbc9c53135440080709c4f08ac0dc4e258332268214ac0910529388e1ed800e9c4304c44974e1f8c721892313c3db0c4d38760cc82b90c7e365c5ee4217842e1b1a70dc349068e00ca353c6a50d4e00ca70cc7830e99385e17589ac9c2b0acc1a84e138566276a20fc41f0906113c1c44e118e86004a39bc2f317ea1cdc3e0445d87de11741f94e0f85663352706c02507621342705c9dd169d38262878dd109a5381e11686c49c0b12943ad4e038c7e3432700c06904e514e62a685389bff0c8418f80249bfb129c2a18a6e9bf713ec2764df98cae144416086e89bef37dc43982a310dd37de15682a5114d31a62ec8c690b9d37d60bb86089be715f45b14df182ea09c25c9c621172618920ecc1d900650c4e18a83130049292e31b8a4a8e97104c3a54def87861d6a6a0c1f11a8107a60f681e89bdb129464f86da92d325a436c4deb8c5605b44c781f104c137a631e86a507a6188a6f3c5db0c5617e2561c2bf158537962b9856f004934ee2ee8d3a9bc707f40c24de1857e2e7a6efc1ff04ed37760c08d209bb701a416382729bb3155c5864ced8d5a33b26cbc2930c4a365c3104dd789de3756021809e9ba7002c00483b7004606126e8c5790afa00926e7c3af17ce1814304880108b207fc0124cf185a61c846784dcd88ee0e1c2154dcb8c8618824d0c6451341372604d8296823b05dc4224047823a011a6e3c5d30d76) (q (ReplayFast.packedGroup 6 0x62c7314e498072073a6bac05714dd348648b88cf1112238c5e788b9048231dc4384cfb82fe181a5e2c88911462f1447141b78d962ddc25140738de201ca07ac2631e5a1e62039c1b701ea01cc1698073059a01cc16b8cd699cb32240c081c3037e08ac0d140739eba01cc6ee8f5d0dca1c840db8f5d0dd2142466bc90711c6228c4a588cf125e3dd44444ae195c23dea645c1811d792a8e2588aa2991305ec6904b719d9e220455ecadf141e29d24b9c723170922ee02b829d12e506de0398b7100e63d7463f8abd0e3e22ec4508915120a24f47ae86f511c2233417684a5036e30dc44348bb80e622ec7ae8c7f83020b346904bf58a360b3c37648bb957a1c7c56e88ba836f08ec5348799036e1dea45dcf5d17ea245c45d893e986f146c16b86ec97ef2c0c150886c91772c5438f86e50dc60a6428d86f517ee22ec469887311a2229c4478e8b1ecd2fde58a88cf1d16241c45c84a5111221c43d3879b107e29a444e4bf58e3e339255ecabd12952e665cc8ab6957b24fc4678f5d00e62fd455e82b71eba377255ec907125e155c47189e7157a19ec6364bf5919e01cc7ae8907125e245c2ab8ecd10ba218c3f684a5199a0e2c302867b128a3d444514bdf830235d25cac2d70dc92af64528aa1848222e2526c2b71bb922964318bcf19f625123aec9071eee24ba0dbc5e3128902e64fb887080e701cc05c80f58a022f8a05cc75d126e241449e88cd00e63d7448a80b90e461bac47980f504820af445b40b98eba241446680731eba245449b893d0e3e02e447980f5048208ec45b88a5114103d625285db01e902e638f85170dda02e40db49a38e46146c5ca48c184820be414e8c74914b0adc372487184820a84550475d93460b4c039871f1eba1d7428086e28ebb268c160807313461d7452688c51cbe229416b88c1118e3d744388abd117a145c0db4abd87320f0c54287f7059a26ec4f5888c949b01cc4d1875d0532293449888db1162243c1988241094a2af44bc82d711012af63d387df0dea2af2526c07313461d747ae8a4d11b222bc198824105ae0a6448684a517be21fc04089790f561f2c27183c3036e23b25efc5170a3623b443f83c3191225e2526c07313462fd416b8bde81731c7c2508a4d0b9e02e463f840f07063a6a5efc5db1eba2f7c0dbc71f0942175c2e780fd1d2e050c017802d036e1b2c36486810d552fd62ed80730a2e146c5ef475d85a622fc3ae8be38e3e3d74371475d8b66145c280851b058214a43ae45cd846e07040e1815f1bc606141bb81ff0b992f7e5e788f5122e222445c83c3191503d65ef80f4904b209462b8a0d02ce335a4d1c0731eba268a581c29b053a21ca4d1c71f0dc91d7647f88fd11a621dc75688ab11ca23dc2ed82f304820a8431689790f4e20644ee87b3072e279c5fc8c3705c903964698ead17ea22aa039c92f1296039403982cd120e155c76688630fda238c4518cd105ae2222072c0e5125d1cee4718f71114503964a5873b01ca01cc467890711c6228c11d855717da22245f1850911723b14277807916051cee49f894b01ca01cc467890711c624e45e788a30476155c53585db1909039649f8f5d01ca1ba428286f51cdd03964a580e50737155c48340e580e63d7448386e901ca14841f286f51cae2c8c43188670fda1fe4409883d1caa233c4718939122e2f3c4448da107360e4c098824704921cc459885bb0fca1232072c9070a3a233c4718939122e2f3c47a8f6f05e6176c31683c301ca0cbc782407385a601ca07ac4a50bb61d7439d83990c5a3b7c72485f90d2a2fda039cf5d1345011602280f500e53dfe2848d6e9efb0bcc31680e49ef71b444bd82729ef33d743744f779296238c44488a31eeb08ec5f64f738dea19aa7b8cbed1111232637a88c89edf3dbc4a54bf585422fd2619c5db073230ca7b7c8e3127222e45e789e70bb609046424f6d88b211443654c33986613027b5c1ff04e13da65ef8a289ecf02045444f65873223d27b1c1f903f609da782c9e900f23c12546c1671519322e1208c8a9ec31f2c3e4481d873209cc138804b02ce20727afc15f001d3d763298aa69eb728a47accefd10453c1678287fa9eaf07e40fe8372986b20843df4a9584820bcc6a2833118691e360c08cc4840b0cc454a410986b20d6c10281090f193c062208f009eab22642ed889a9ea705f475e4f518bc63cb27a7c1190242030a743c2c51d0d3d36118836c9e67155c47f48658962165c4be40e58bb6155c381886310363bfc42e87b10fda0e644c888650982131c33b86d109520b9417180e502a23cca7a5cf4b11d93b4676889429e9724c447e8ed7121919ae5918ec31ca63b443358d4511a6376446b4f49827e17527a3c2d106e93c2e74587009dd723cc7758f0a9e8b245475988d513ce23027a1c08f001d3d06175831704c608ec46743018da20c0279fc5db131e25ac2fc4f3d8436058c0d14f3b8da2130a713c519059601a409e8b6a900f063c7134565803a201c2b24a81853e2a0279cc0f901f609ca797c6f3119d36ae1a38daa954f1bc45534d598e361c441bb813b13f52a9e32589490c52252c37c88cf0dae21344ee8aa711463cbc6b84aa78c9624e431489490dae213440c89dd12962a9c1628d5902213cde2898d2e9e6b00940be8e609e671d24719cbaf1c661caa798c3b91419) (ReplayFast.packedGroup 6 0xdca114caab14f221fa0c7c2290caa063c0b981ba9ebb0afc00a822c9beb00546964ddf9a3a377a6ddc64f1be921b67548dbb10d93d5631b8bf496fb0b445be4cf782620a8467b4f4b9286177449b4213879e0e220b0c21302c13aee75d82e69e7f061c5064c318a1e30c2782c33912f93bae119817d038523b6315862f11d93ab655589831bcd396611981c303fe1b12726c2cb1bb938166fb86da9b3f08c41b681a704052bfe09a8afe9adb065c3114bc586062f12638c08107760204638897d1ac9253e2648bf4859f1454167894f1cb61ba2272c86313ba1fe46b684e490bf0bcc42f87a693e314444f840b981722d62687cb1510c621a43ce873f1b3e0c0c13046a98d52343a6f7c3df08f535fe0cc82c11af3365c1a84d6f859e1ef2698c19d0065087623e84810c3d086e10d821d0c41348648b88a311722dcc4444cdb920e3dc448b4cd58c3a1b12328c8a3128a24e42ee8650999b11ec50289870c4132de44c8239115d28fe160835088f718946c8861e88ef11ec23b861e85ab188423f8624859310dc79f42bd8e3e194c61b407386f60af42cf86f900e50af61bd86d50df20b5451f82bd1afe0b2446745c58e3e194c2e28c37002d07ee0fd86ca911b07fc0c242bd857a223263fc0170385303e11c8d7897eb18240ff8604978b08e414d8a7486f72d141bd4b5780ae099a5a6c8a1116e08e445088b7110e0a745644b498a0a2d22116c22d09cf06540e0437b89ce2d5c378837b0df2194c4dc8b71059a141400b88a5119e3b1449f890711c624bc47a894b1efa24e24f4c93d126e176c5a644e796ae0dec37c80730b5616a432989b909ce27a25b8c6531efd2d5e37c837b0de2194c7bf8cd696a302740194b4d8c5a2642596c71315b91cee39d88a296530b3c5184b21919e3b144838bc5125d2b863bf817095ab193416688a493d3271450289e8957f040403b4ab985822d0a39dc2390e752ad61a58cd48aef15dc2ba869119f529d660787029467176c316881c9193060472c4803848a1cc23ffc01f0306262a3d1c60b1cb6181a1bdc6d50df20dea39accb312951c8e1e387348dd728cc3ff8bc28dcf147432b8d6e8ca3241c4978bcf129622e441e855704723682164c93f00e6168c2d082c90ca2241a164c2c90e461b9c70d828f0b7e336c0194651922e01cc328858d094a24e447a88b90bb6200a15ec2bd147e17b44498895113601cc2c68bef0f461bac37a8b15113a178c46442bd80e628fc2c68f551126225425287230f4621b4545888b0ca60af2328c65114e928fe4518a3f1543191c63f4a758e3e145c16686ec947f24fc4518a3f0bb624e251fc71f15ba1c7c690865317e90dee1bd8948914b06046448215838606fc10a81a287cf04c415088710f4a33da1bdc37b07ce01ca401c2411bdd0f9e32988a486f724fc1bd83e71146176c49c86470bc631b433d894486f70f9c40188db118e243c47f892700e61634378837b1279200e46783e71006241a4d1cab9157e21c242ec9bb13ba2b843ef437b8aae12944f3886310ce1fb43fc877d10263334558837b0492091c68385b70e5604c43b0805a900701cc3788803165a1634451885d13d2048c01984730902252c4f4807918c60adc48b84a5134613843fb89dd1dd60f0c78286290c5a1ba449c85210166060474849a3894a01e432886e90a3a138459487f713ba24a40d28d3090bb16344d1885d059e19445a6485d922e2a8442e49a39112245c2528a8b117124a66a28e4d0dfd18660c6861887cf252416ac2d5127e04462f1811085ab24fc46786f11eba0f9c16a48c9894a1f243ad87cb07863d2c5e1887517de020445443e78b4616842c683e7120e08ec48b86eb10bb12943ad83c311e91e8e32989a28b8b0b4c2e28cf087cf241c1f3891689bf238c534888887cf129411d824b12961f243bd87cb10ba3b5c78580330cd223d438f8651094228fa16acf5d05aa1bc43d1890f11fe249c46386cd0b1a3aac49e8b7115aa2b7c5a8886311de1fb43fc8ccd07ce137a452c72105a608dc5bc85af024a2d5a3d1c5e31192178c36786f1120e1bd44528943196e24a23aec6c916421b0a16ac93f1eba1d7446787a305aa1c8411b865316f216bc0928eac8f471bc42c68907156a245c5f7823b0b1a1294702887d125a249402b8b8905f21b4c3bd87f70f461fa45e1826713d629d403d856112d5381611d87210b1a3dbc70283c311e6194415e4f7194ea222255ac9171ee221f449688ad05f22ad27b8c94b1edf12946ca4f4591122ae445c4b518a3a005432b885b0b5e048c08d8b509e7f0a9c437475d9eba1d74745c6f112952e563898653172925d65f08f3e8ebb233c37a823b0dfa163412588a51e8a19ac3ae82d7120e2e041258e8b047612943bd8d950eb61e6446b83c314d225d27b3c23102fe32b27aec07312913d461d6802496eb14642508b749e530cd473c4a13893a284a76fc0590ab2130a756c13506e922ee11c88ba9bb70c846ed45cd8c5a3b7a29cc4a70a71171639285cc8b8717142e14e31801a38c26bdc23b1af52a7e11c8a9e9d3f08c47944e9b84763a7a681c62b0db92fde0d08bca886f0d5c5fb43258e360c921bec43706f90e161c28d029a3b080468e4d958476155c6428ade995b0b446ca412d866a04b465646838d06181a737c5971cc704b42db4e5f8d32)))) (q (q (ReplayFast.packedGroup 6 0x85635d8c7c83470b4402f8fa882bf0084011849d030a0eb450c8cd50815022e1688015011616bc0af86451f7e38dc2038025046e38ec65681a3006604d405d806107420f3c7af41a3893a3ee435284570d89057e0af83230b5e0854289851905a208dc32a86f113f6356468684510b0d057e168815f0096195411b8d9304e6057c02581a3034a022c1688b530b5e2c9c1b0836913aa0f8c11084528347022c1688b5304f20d9c656415f842a141c28985190a3a0b4400a815f0772068c7db82371b26061c2068913121e11d4486440d9292103447e88ff08eb18ac55589af14191036252840d094a11d4273c939155624fa23ac84d1376130c49c862b1d9d103636b884d10a626ec41384c31272283476743ff8aae252a0d1c21502be0ffc168801500c202dc20684e702ea09bc00783cb0066273c0d284750345139e11b8cac8457193c726415f845601842d782d1002a195411b81c1195a057c1d0422b8b5e139c115803101160b445a98655046e0f8c4ea836104e516be04582d100d204ec5a944e7811600541688135017600b432a8237195a0f8c137847586922bfa1f1c2d1002a3e440e0422b85a200541f1806100662c9c11586550382364424e86c508ae102a206c08b002a0b4405d822b1f6609bc65643e38caa005416884e707430b4400a8eeb004a005424e840b0742003a10ac08b05a2005406083e316fa018409a84750b5e139c4038215081a16bc0458b7d026a0054168864512133efc019440d8caa34b4206844f1dd6009210ac65501162df400a82d1018201841f184750b5e04d42738807001e0f3c0198c9b1a5a08540be849d0049201e77b84f28b5f022c00a82d10182018432a82d1002a08dc24b81c1195a103c0af83cb001d11d600a84750caa216a23ac08b16fa04d400a82d10182018452785af09ce3bdc00a808b16fa04d4527847489cf05d4403803288eb13c42d7440782fa08c432a8cac87c70b4403480b382762daa051ce9f0049022e32a808a811b129c25289088117022c05982d1002a02340178093012204d46728d69014600346cd40a3811a02cc168813516d600540458091042a0484137875e811b022c05982d1002a028c7d883e300660f441e58faf001202340d189ce87c702cc7d8808b05a200541158cad038205d40ca83e3011e3bda051c08b01660b4400a806d00c201a405884751b46101c20683cb079a00cc051822b09cd11d60068175191228ec0198faf07a23662203cda3074237fc01282311f69022e05982d1002a19147df808b00660f4c7d8840f00c211d45048a070145022e32282d1002a38dc059808b024204d40078b6b079e01a4207840d089e37fc7a6802481670b4400a8a3d0c8a38dc059802f1f7a38e46ff40b3802a0b4451e86451f7e02cc283851300660f4c2038dff1c8a3eec13c4e458c8a3efc01983d31c8a2994051800b076e125c2054407947a191400a84071f713efe0cb822b038138e60458e39001d3ef60598a3d0c8a0b4400a8e37016a09e47d9803301160484007836d079e3eee0d286249f730f4c248840a880f02cc51e864505a2005471b83a108ae003c7d482370d4e101a722ce45075a26f27dbc78d0c9e339251ec0b505a2005411b86551b2632b40af8fb51bfe05d47db800f0742005432a849d147a102a7dbc2d1002a023432a849d147a05d42058457046e1b140e0822103453ed67d981c106da0a340d14fb3806200b411581c1140a0db27d8c2d1002a2dac207840d0276113c593cdff196a009251ec2d1002a2c9c04783d1079a024c0078a3d00652c9e1688015046e0704656815f07c62c9c046819500660f2c7d743e3834600c401683e29f5f003c0518fad82ea06440df43e387c6002c0514fab82420d527d4c08b026a2d4a71cc3cf1c713e9e1a881991b2d3e9640c8d3b02d62bb44ee85dd161a2a64780825306161f7c3a68bad0ac531f631b860497db11d424085d6964318145bb86cb08062e8254fc4a7124527f62778093006522ee1228c2700e5091616082d3048a1be476288e3059a228c45c890705ae222446782ed117627f448b4245848a248a4fec8a3117208e44718889120e1be446782ed14d21e644b28a9f00f227f4590424593720b0445c82d705a60a6437188a30472241c444805711c60914497871512960c0c2a68a74848b228c11c88e31112241c5f687131295021636882450486138c0428c7c9f472a440394ae58b66136c4918b1b15c93e8647185b309b61bcc37c8b8312962c6c2568ae58a8e2b92465c8a31a4222243d487c316fd227e4658d7b113d3e7e38c8d14821b0434085828286fb0a9436d41cd86fa07343314f65920e3d9449c488585422212102c241040931b631c8c6c9f3b15b474b8f9b82fe262a7ccc6710ce61d327cbc5dd19093d1e09a8f469f2b1f2c2714f938c66187a4c0c9810db53e466568f8f82be068a7c4c5dd1f0b0a7c7c440838e9a1d243988f850106317217ac72b0e621d243bb81c705ea03441734f8d8aaa1d227c5c181059609c27c4c2391bd93e1e0cc8dc29f0b1d54395808308cd3e0e1cc8e649f0300544524f7d848217c22cbc98b02fe0092042c59701093dee6a288be9eef23b447789318c6224c2545c5dd15153dd6796884a9adb19146b64f71844a0d7a30ac62b037a070c0c382990c2a26bc6814f6f99fa) (q (ReplayFast.packedGroup 6 0x4740cc8951130e0484149465b8cb614ca4f6c2d113d92ab62568f689523115c26842b7856e09ca546c55f0ce21bfa0f9c1f30379291634a86669383150c25389c0946b390c02b8a3493a3128432a840e934b08dc32a8b3c93472a1411c8f60923b194c4e848f9895e17a43ef48e985ae2c22428cf8f038520be27f83d509e5206e4fd806f17a10ffe1ff89068edf0f6c277808f8126023c698800e89d713ac091847a8e0b015426146bb85d632f233cca4517b2024c353428985121ecc3cd832f14f60bb411d816705c6098c0e2819f80960594747411d92a20f6c0cc863905aa3e1c6e4800f033e04745a8463b9172245c44489a311c516be1608b808a73238c36c830310a10e7e20b86970cbd0e361628f18800727744dd84a7197a1bfc26081f101da110c3a48733003a1d943e7882f071a000c02d82550b5e1aec3ef4003800600ec1cf438d9376129c26084430fba0e641c686790b5e016c01d80390fbe196c29c45af937613042218be10b5e1caa2ffc2cd01cb03945598aa10c7626946138a910ede2adc474892f0bfe2c6c4a58b290a0a005c48388e31246222446784a702622b344f345ff8c76269455080e5184e2a443b788e911f2141448386f5167e25144718939129623d47b288cf0e0a1774431881b0fda17fc5468bc69237072417148f991d22a44559894b0c76269455080e50ede23e46b78b7291f32a444a5863b134a0394474891711c6233c4f389dd0f4e18ec4d288e911c6222446788711f4e22e2474cab70ede2a4461380e515662a8437c8b1b09b6141437b8b3f12961bfc431881b0fda23a45298f65182d23a647c88e9123624745e383990bba012c55685fe956f2a84548876f0c76039455989a5156e2cec47d88d3120a23dc5948877026216dc40789dd13ce2f3445fc6f7117d2cee559892f0c76269455080e5184e2a443b78ab71296238c48b8b290a0a22247b281310b6e204440787ed13ba13044f384a717052ade548894b167635bc26d8aa115221dbc31d80e5156626944838f6516e62adc3f6886318de1bfa59dcab3125e18ec4d288e301ca2a444a58b3b0b6e04c44444b7d9bd200ca59dcaa101ca203c4ee89e71272233c58686f712891dbe559892f07fa357431d8c2709f62a4455989a50ede2c6c4a58529122e238c45c8ae591123354644476f87fa309c27d8d5d0c762a4407289a5122e252c47188b9111204c42db8811101e1dbc4ee8cf71b0e1c0a4dcc923095a2b9246bc8d7115a21f443888c28737211c4a540e581ca0adc20340e595662a8431d89a5059a26e4548839b1efe13ec40386f91d862cec7b988690e7e03944974b3b859a2cea1cdc2cd1522252c31d89b9194614545508ab31ca60b3454888070df23b0c6778241134a0e6c5be86f51da23e5c335439b8c7626e46518515073533be76e88b6994722e455982cd152224bc651894b19cb151c66ac6f91245328e559892f0c760b3454889a511c6252c48b8889191302e44674c7d801a2e4a637c6f7167d2b36483886310ce1fb440984c10b763d942428acc81cb155c0728876979b23f4586890096fb242c25288fa96e73d9447188cf1caa283c4f34ab38c761c7c55949d7914e34a445b408d93ae023447b428792563a4c1434b3f907a252a543ccbb098a28064798399126d268e4d188ce93af023459f498d91c21534469486b979a24aa382c2f30e09122e2668e8e8913061c5438624828f194c4dc41158472280207dcd7b1d72328a038c0fb022a051a021c4fb0086134c26a8455076a002c1c1886b013e048c276404389f612242c68dfb131a010c7148071070600841da448993ae252c5be879d10c61e8440989d709f61ba414c82d316e6238c497893911ea222445188b9060604c45bf848b0b7216dc19c8337091215743aa8cef0e912df64eb84fb0dd20a64169804b15912dce02587c30f3a2b2647188a3117235444a54a7d89e213b40918ac894030bb45008a7c96a73a940124ac99baa027c269800b0b060ed24ebc6530e26275a51cc6f31295287e49c8a1f1472252251ec6310dad287e1f28f65120e24e43f68a1f125e28f40b5816d0ca6293c4838bcf094e2ebc49188bb0a12222402b8bc70ab23e3251ec7ed1272241c1f28f65143e24bc51e879d10362644314862d127e293c3688bcf094e248c37c88bb119e14244448ac916ae0a6417c8b3b9522252a527c4c50982015c2ab8889172a252a51ec6cd0bba13044a285570dde252a50fc3e50496287c2e288e2943f28ec1f28f65120e0d5c15e879d0fda222450f84de94770c0c1768f2f1295273e5a288e2935f06cc3724921934622e248cc68515e5243625b851518de294a1e0c3bd0782257a403c919124224b42a189048f4b0a7c11c86311a2d1aee64785e90cf116be632823d0cf211d62f587de885b2dcc3d28cf6881b190c37244078c863e9a1fec6431afd0fde54684c487430fdc1d983df099a320a1b4c47708590d9e7b38f50842b241c5e784c483eb07040df82310309068e50489510692261a0afc0250d222cea03ac01505a23efc04582371c7632b4019813502be007c0ff81f503fa05fc6cf83771e9e048428980bb00ea374c0d1861d07fa39620d1c40b0d66210a0afc015011608dc1688e3b195a064c0af8135004a06140d18f5f079e0e9420582151e8e0ddc09080ff0175) (ReplayFast.packedGroup 6 0x33ac4a285dd033218fc197828b0c4a188416a8d11199a1a5459b811f119e08ec1768289033e11b453d826309be059c02589071d1e01240b281df02e6005c20083fb1c5111b61dc89450bba1e7c3cc879d105a1ec443182e505c62a640e581c70392252c60c8b9d096614bc298846d019210fc32f419f85da08ec197877d0ef61ed43cc82e314f6098c0e28167033d0a2614c82888e13066431f8d788abb18fc29cc2b31f4d07d60cc863f03ea0acc6cb8e1483eb18fc0cc862507b60f3c47a86210d4e0e0c0068ceb1272228c0fa88e30a7218fc0cc86210d4e24e431283cf001a07d42ae834d119e228c47a8ceb165a2b7416086e912962cfc35a8f0b14c6218c00b8515143d157647188a30c7e066431283db079e23d41c18ceb147e14e64a486310a710a5615f829483eb066431f8237057207d41a4885f002e378c57f4539922e25142ee8357055214e436e894b109a212c3cd86f3119e08ec79682ed179e12b41318923009632620f1c50d132904463298385014a12dc5968add1bf20b044a587210e3e23d400b86e911c624bc52983030262078c49c855d127e0f0c31681110f7a1f0c408886316fe0d7c2ca8e6f0e1208243aa87911acd1ef631688248abb33ac5318945044a2a640f5ccc706bd078e56e871f0e42238c59684b70ca60b043748a5309f602946fc8017070a1ef4497813112960c0c6fc88f503d615742ad81e283d724bc381886310ce1e7440985b716922c6a0f1c92f0262252c181884716921e843cd879d10261f04431859516fe0d7c10486f9119e2f046b8875503d61d22088cadd0e3e24bc596894b0aba156c423872111c604c418184b70ca60b043748a5309f637e447a838503c62a3c5a4879f0f36209c3e0835f044a07045318187127e04445544b4982ce264c5924a8f95ba0b0432987bd83861af430341e382620c0c160893903c6316c0e181bf127e08940c383c306be30d450641e382620c0c125816718ae1f0c5bf832f1ad606140f18cbe870b0aac14e82a7129222e4471872115b9058636086c309320e140b086668d471a84351803287231cb41c8872e8dd7090463b892a8dcf01ac08184d286a700bc01883528caf150c491442d885a241c32b85110e261b8a216c6570f7a228c673892f096e1b9c16082d705a6091445c888911c6141402b8917085a020476286eb0fd71be458d46e7896e3e8c25b8b49179e195c3de8ce716361b9c66588e28f7b195c1668a8e8dcf12dc1ab87bd00e6195c67386e7124624bc2a184b71aa11ef625b840d0f7a1c5449780e50fd6150c7d1892292eb20644dd89749aa3248c25387ea9a8f15cc039406580ca003a698cd471b81051679c81448f8f151c3e38b4e974b1c947a445e58bca2e920f9c3af1b7505ce0b981f31d4d34a61e78d1987461022677c3db1a31328e27884eb09d932866e88e0c992b169c27781170ba13226037857d09a511ee10e847a98a718e46ee4345868a00ca628c889054a22e25f0c4f509de0f542934b11824a2c425a9ce7f0db51c9e421845708b23bcc1628727032605d442fc63f046e06ea393c85f1086115c22682c5001e084c393806d04de005c31f8c9492cf386c70a485f858a09cc138806702ea003c31f82c504e205d413980671902210c22b8459089a084c1c484d1002e0f647118fbf00660b140728f0d0a49210e16288491bfe2d4a3e9c6ff12951c9e16282731d0e347422b84d68cff252467587d3125e1c9c42186690cfa19fc5b1894b0dee233c4b3885f109a27746a28d710dfe238c45183ff058a21224b3c8b9054a39d4151888911c604ec6ff89d290bf1b6c4a4485994da2d3a421c7270fa624bc67588b90c7e1a7c4a48d270d86238c11282a30dde252c37b88e31172233c17988590f82277437a89ad12451c9e377894b0fa61c9c4b3867b127219a44978949108623d451e884d13ba2d3c71f48438c7e1a7c30f83b918a6061c67588b91292210c42f49678c7e08dc22487d319d622e434f89490d8a2f840c3861f077211c4251885f80ea2f644448917054a020436d8abb10961b4465044498d3e008c33f86c5089231423e9c63f0d3e25243e9896710be19fc24f86c490bf25243e98ceb11721c94471871912960a8c31f8c53030e322433489f710be21aa644c7190e4a1bd462981870d3e187c4a588e31172373437b8667119e3b140e2824105e621ac75882e292cf1c944b34c518dee314433349678d3e18fc310822519d622e447182a312cd27de37b88ce8fa71a7c31f862119d622e44a487d3046e238c151822512cf061c47188b90dde1bdc4a588cf10b227dc43547d399d622e431f869f12921b0c36486690cf619f45b184850932128449c894b11ea18c4688803302662f840c386f70c3e233c1dc896710c61f4c4fa8dbf1d021b6473e890711c60a6442449678c621c046a282eb11c622e411b8f0d06e639d4197896698df0c4c1a2837298a3076c6294be18c7e314a428c6530a2a2b7400b885103812f3625b86fd125e0ffc72a87ed18a1148e2ea85d30942148a421c3d310852e7e15a8b9e96e7134426983ab00de009259ec50b17cd2cee68880328edf28dc3b784ec93a3146400a89d096530f8450e8acd801638a2561c6851455276628189d8956f01b4559c50f185105263258e4c823700545d480951586046c0a449879f0e))) (q (q (ReplayFast.packedGroup 6 0x351449488d287bf0ffc49740d981b2003a1ecc4a50e821b6a167c4a515ea1b6a164c6cd0dfe12e42fc40e981d203c42db427f8d9e0f0c25387f710463b5c4ce84e31452185c2cd803f04fe083c04341eb80da3a420d9c5150dd106b650b8260833f0c841b640c580da031207dcf590b99025e47a8945127e178c03984b70de2252c167801715aa24e43168147035a294c7ad8073059e005c56a892f127e021630789391cae01cc34a86f10ca6052c0d984fb0a2a144448b88f5002e18b44a2894b1112238c07d82cd010a22e41168efd1046025c55440858de22cfc4a5860f1cae01cc0428d45164903ee30780730d2a052c37881b30a2213ec48b88f511c61454444894b0786228c0cf8111070a0c0c43188b901f61e743d487f90672316463841b38de2183c0398695029624e47bc829905ae0b34160894b1146251459f819f111222e447186990d2e21a4098823906061cfc1648b7f06be05b40d8c339195502161508081128a1a5c34c88630f521fe44f8808511ea1df44bc8285077612c478241ad880e14345f1414b8ca60b4c6788721046e144442880310eb9025e0c3855d1332318c04b8b06824f13ec0a340dd8bfe2d14203865101ba144400b850d09f6190c378812718fa06c40d6894b02961b840d981bd044a238c44488a3125e067c181813103d50d3e3538622836706cc4468185004606da0a5c643029506c632182c11329049e06e84070ca2061c0cc8127035b10dc437888b054e229a0a5c1c1135e06fa093c8b90de2228c4a5819f121a358a07dc8e31146252c49783031195037606e84070c86309c16082d30532347c32886f112961a9407d83df024e18941ec8b92824f061c093858d0296067e47188a3167e258a0a5c889122e139445c4127824e150437c814b1d99049e2698bfd033d03ee06e86430dc6309c35980fb0362187420740fb8c86101c06e86e30de2309c16989970d6634a435a86a7058219444a582991a3e18940d686f9069e049c1fd80fb037a15040b38ecd1a1e238a1a7c0091c523a8c1d583fb02e6379452c8024835b190c20380dd0dc61bc461382d30d6a0b04328894b1a3e14f407dc4d107f61be40de8b1502ce238c4518b3f059103762038c2705820b4c68f86430ca203ec46089bf00661904310861f032606b41e7800f01ba0d3c2b385a3033d0d3e378894b024e0fd436286690df2052c78588ce82973b1443187a91a41049e00780dd09a213544008da302961be429e834f024d26fe1e986230362268624b840e81f7101c1ef88c101f50f7e61382c11a3e194432180430b3e159c58940fb880e190c61382c105a61bc468f865112960a64310861f035a03ec01783df07b339c456640fb80660f6459c86f90cd2341458a84d5009603ec45146518a2a0b5c613440780e6190c20388c114121942460c1971b9519460398643118226fc01989a10bfe1bc451b865093430b5c4d049bf91820b5c03989a100e623044df86f10bfe1942203c8c100e61bc415e85ff0d4e101c32889bf8a12024c66f49a18a36309a320c641140d101e16b840691832d1437c80731242230432186f1139a335a4cacc5b1342298a460c92100e6190c37c86f1132a005c46082c10332316c53189af98fa26860fc81849183241c45188cf1112252c7b28917118222e24cac6f1124201cc32186f91176145c66b42c992c60c0c1648ad6924317fc039485f86ee0dbc08c8cfc908f0f6c30f432d81fe07f4137832c881b0b5c20647359112238c39a8a0f14e520b649789071246222445c82391381195e32b8906886f10dc581888e904b064c4d0474b882e1d2a005c65300151f0627684f114fa048c6ea84d48e27245c2568922811b0e64477400b80161c4c37886e3011a13ec286851516362b743e04811919e222449088e28f831bbc3798c191272245c4a288cf111222e42568a8a811b2e543898b1d0e261b8c4088501011a1bcc378800b13c62b7458a88a3119e069c47182ed0f81204604687130dca0a64379800b1022228c48b86471112241c7b28c7513c628ec47148118e262c72046c7130de61bc467a86e30a0a278c56e808c8f8700bc01686aa8f83228c49789071eca137c4df8a4e8c772f6c44c408d811a2c6c31d4647919e08ec45145c7812e003a0d3ca9f120d002e00586470d0a181c38989ae80171a1432387130d961b0c0d3802d04460884302860714c2059c3798ac30dca1b8c14c8b21139a143428d85c71c961c4400582eb138e028414b8ec5162a228c13087990807259469041a78d0a1c4c3238b770d861b2c377860515861b8c3558403164214342e381a68c83141432083d51816120465147bd82821c941bb47b5971e333a3cfc22f1c7909763bd88170fd2264412e84c48e2f1c3c639857e85ab050438d82c706460ddc6ed823513f615fc16a455d98c630244cc45318af62a72236c2cb1ddd0b56191828b8e3a1c42144c06917e1069e14487130c8e1b9434286050c0e1bcc3888b2f07660e0c0d38e1e85131c5c5c241f58c863dfa0cfcc4f09a1012631f8ceb03321574451870905320b0415c8049052e01e44a486250c420ee4353809d122e067c55d84ad1705067e48b88e3127225142ee823b05da067c0ef84ad1831077e7ca87c8833f25244a58b3f16dd01260fa855d0e120ae447182c112920afc14c89391146) (ReplayFast.packedGroup 6 0x238c081829905ae0b3444488a302620c0c37c8ec505bd040e2888b08808703f42b380e50086245c497800b129622e42948b4511c6040c16b8ae482072d14471800b1296194c29481b315c903f607282c10ca601240398de5058637e4444801702223bac45140e58a82039407e86f10c96040c55c85af0b921be446782c112962fbc52688a3137225640c1886302ce3dfc0d987ed17a639520c1c8890496044466b41038de2252407e80e50a82252c36d884d13ba1be44dc870303020bac75e410185e6362207ec64b1d16040407285410206252407e88a30db621344ee8b0b145503f6080810301fa2522081c23100e503f652b824b0206060c49788b90a5203f20c1c0e50a823a5c2b48725046a1a2436186cb16ee172c36d884d13ba26e45078f2b0065040e12586fd020203942a0823100e6068c4a44101917203942a081030202252437881830347228c4a588e30db632bc42641018c9a3e74471864d0aee252c55088a3060608e40728541125e068c118890711761cec0d6851d0202059c4c486ad0c120e0c30f41a3954219342bb894b0dc6103439d8907129e3792081c1030de22d140c1c94901ca15044a586db109a27745858c6c820722e431c823111462d1431c85771296252448385291f3a24bc07ec41b1705039607288a30532060c07e89491432351c31a8b450d5a238c545829b117103f60c180e511460aac44486d5154e39d475f86f5128a116468e8669053215dc0818e971bca03f2081c0e511461b54553857702062fd207ec90712961504497858b0dfe08dc07e886306da27d41a081a30dae233c49f862f0bc623d46ca80cf179d060e07288a30a821e8c0bf85751d2e37944a5810112922a9c08186048203241c3d18167114601cc4b886f90716233c32382f91372218c3f6879d1caa2d5c0fa888881cb0a640728181170209e2072c2990202252432686e51626172426580e506f5040608086d5170a060c012845908aa2a9c3024b85853209c45c0cd1d0f45040e72d829904960aac75f8e751112040c52bc907046337942b98f9a8207396c1c5854102063a5c664817f1ece08c448b81bb11ea353c0cc862f127d040e25b84550716252c2c58237020603f41b68e1b0682233c5e68095019e16a45d88a5684ab095479d4009960a26a4091800896ff0bac51c4b7593ba352a272c59309c92dc62f08b39848e1dea51cc39b0e06252a4dccb39119d20460fe80ff0049126e24d83ad08211c4e44489171172238c4978b1b0e2626e451c8810969b002c4a58907122e24fc039892319c6000c3fb4b49919e0be453a42b78016252c48389bb13ba33444f388a3119e1be44918cbd056e32ea59ccadf11452cb624f857918d12c86005894a96270b345c0407f80fe01ec4af42c3858606ca1fbc81913760fdc2fe42b780960ada583c4fb0a021bf41ef42b785d60ada581c52d05cd2bd636a862b15bb19fc49f4ad9861230846354ad780ba000472444cf96660ca4599818304ee2ccc0c185850d22133c3054ad58b22151424385b4959b1eb442b8e04958f064c0b94aa99abe360474e4a9f804a37442e7844f09a12a761118e98951f12b46994a8b8c86282253ec4ad0b3601fc27040c585960312539c0151f5a128428c8b7508220e0c0308ef10181296e1e68d1894b316947154a4f8b4e363a107c617041e184a51fc2b5190114d61658c8085bf34d4381410b8042127c22a8c688087194c0938b71008503a603180c0819f141c00a8f5d158e04d45d4885b006500fe2c78547109a212c42a89dd145e204c38181f10fba12b427080e90b6e1f7c29a810b007e1d2416f80ce94771c9411b8a29894236ca50bcdd11861255e2568956941f04e439286b7093e31ba1eec6a70c3e0f7459d4a078d8a27c624b8032926323b449849e3908636ac15c89d51ad6027404d803307ae0e9c4f749df8b5616a401949db8d862ddc35540038a9a000a23ac24308e926fe15f89be88f713c4276809308f5273622884a2811f0f6c1ee808e93831a9c36249bf812a276a4d7c7251bfe0dc41b7813f046a00924ccc2331b65265e01e8c1a887b11541da43918036111421e83911e2526561cc86310d9a34fc4b7816d02d62ebc3a18749088a10fc26383f300ae00424c2c6d713be352a4c1c50312a525560a0872513d924a61818cbc897f17d425f40a18242028248dcbf7052d24362a3858f15b2338a25ec16b097a319215dc14105760dd2460cd831c5a0654616488d85720dba43dc237094219544d286cb0cfa1a1434689fb14b621ae5d2813f09022eec4c283729017284434289c717721c440bf857e8ff318c451e898310151ea62b0805514dd1d063188d3a8e6f18e40d18bdc800726ec0018cba82370afc283811a897b1b3436884bc87232f5c2fd85f902d60e42370c4f91b9d1ace1d282128cd704e42ea465184821cc439687591c8e246a320c2b91f4d188e28784d317ca018a310c2bf1f4d18562ed861487eb1bf41fa461d9f42233a2aec6fd0cd5045614d8114873f09ec43540db8bc60e7a033c57b1f3d003e033800e81af035c007409f81b6003a04dc09b001d017e02f800e80c7018c007406180c2003a01ac035001d0026004809e81430024050453d90ee21ec65e888689cb150c731419f858a067a21bc01512a9101e5a6890486630cc439b43f59d86)) (q (ReplayFast.packedGroup 6 0x1c944c5813f02c2031c30484c9009604140268033020e2ee433487070cfe25143d587cb077600e407387b303ea194400d84670a5a0bd2087c0411272192c17c881913ba00f40b380dd12921e6c11d826301fa23d40258725046e039c3d989bb02820b444aa80ef03760cbc5028eed024205440f280bf02e2143c2818785120e2f3c1ca875080830be440c89dd007a059c06e89490f3608ec13180fd11ea058401c8725046e039c0b6816b0c62099c020888905a2255407781bb065e386c0c389691171010611d80dd007a039c0b5879b05f2098c0b0803902da099c40c89dd02ce252407e88f50c621c9411b80a500ae005c48386dd038606f442582b9030e259445c8d650502043c03e833b122e010427b829f0e0e04e42d38bbc81fb012c11b8a3b0caa26943348cad0e0e22242a08057120e03f4285893909b23a841c586a71bce24fa0b0c79b05f208ec131804b01ce03744a4803d0f66277440c82e51d360cbc0e28151041607944aa888918b2015c48381610272099c1618a3b134a03f428586690d4e24e4383893f0a82379c1c584d8858704fc09c832f12aa08dc0b388f5002e070c0de82b906ca22e419e810f122e13dc14f893919422864101429f830e18c436e88531096209c4b28d6500f20a7c49f8197179613c214fc3c11419099e40c8629154e192c32a863f124624e414f88f482c31e6c13189551112015c4838c5900961c9411b89dd10320dd41b982b911720584491826711ea07d4314864b0c7e24e414fc93f0e5217941cb896c83eb099c11b894902ce07d4087891684cf28ec68e81e683eb13dc0fa8a3b1a3a342a0fac725046e005c64185410afa34743838d270d2a07d44c5893883eb25242f6861515ba20f20b0c725046e25245538567009a05840f3810f122e167c27b8dc683cf142c685410f911202040b388f5002e06f40c3810e82c3159c4448725046e059c51d8d2711ea005c0de81871b22168c2e984f7122e0204087cd650f561eb43e5885707761b74395863115c1039e06e89490f661e6c4ee82f90476092c3818c2501ce2d6c49782e505563afc73a832f05762222068c9dd05f21c0c01e87b31dda28840a8852d004d010633a8160804f00f44ee8d7103de0be438184450ea21e3c3a687830e661de43d9823b02e22a640e7804101a2009c087850c82c31ccc3a681030ef21cc43ef84b301a1056e11d803d13ba0be43818d71088a040c3ef81ef0b661e6c13184bb0ac600f44ee8d7103de0be438184450aa60b0c3a640ef82821ef4026c49916ee1b245bc8d1d19d900f63cd823b05f2099c58787b313ba35c4381844501de01342f6803d02c21ccc68487790eca056c15587df0cba0b8c173810f007207d4068416181ba25243cd823b05f2277438187b31ae22fe40b08b570aae12dc1978673161e1bf453d81e7053e220c37a853c853f0cbc14f82bb11c50a7e2ab892e83cf0a7c2ba41618f3608ec17c82670f6627746b881e705ce00e40638bf9021e0cbc339804d0e0603bc334804b161e1bf40ad8a7b053e0aac02e87610eea034429489ad02c215d645688a712aa3aa20b0c16110ee234c40382bb846e1c9415d41618c960b6c303860502ee0ea47468ef10b8e21f444188730d461c940b0415b81ba252201ec04d0f3608ec17c826713ba1c0c0778d71161e03743d984bb007a056c33981e717f20b9c087852d01a21ddc3b1805d0556247c4a0415b807a12ec2f680ef0a821114334804b05321ccc68487650cb2017405282ab053a0a9c48188b511be08dc32584d709a60ea41d883af002e1cdc11681c313b605fc0bb8725004a218429280d901363a32026c79b04760be413389dd0e0603bc58780dd009a12ec01e815b00ba0aac4a4415b93ba0be43818d71088a1d943998c67127101363cd823b05f2099c4ee870301de35c42228b0f01ba1f7c0ad82ab009a24d428dcc8f1e2d056e11d89dd1ae220f432c879b05f2099c0ad893883eb32f402e415b93ba0be438180ef1ae211143d9823b18ce319439987510ef21d943c78ad7039e15344ee8d4b05f21c0c6b887b3047612ec02887df01a2043c7768a2103ea056a161c9dd05f21c0c2a98d71088a1ecc11d82c28a1b30f4776441b875e135a206c64b1a4d0dee32582370572070a161c2c302061f7a161c52d175a054474d410383de386408140dd858603744ee82f90dfa28e40f1c65303c50b0e06e89dd05f2248c13cccbd120d08c632981b3848a1bb206ec23101ba010c3cd82f9047601cc13c84d11cb606ca13cc79b0a2a2224286892f096e0dec52942318f3608c413c8bf3160e245c16180730a1a1454497888906f704441c288b9132602e40b381a311c50b0e1188bf3160e245c326879b05f21bf411d82c30a1a145449788891afe22e405c89ce8587241c1ef851b12e6137a13cc23113ba0be437e8923147232f4286890684631e6c4ee864d0dd20a646b88ae3132507d601380d083671ba4269829916a9068e678865305a608dc28a851118fd060e31f8d26820717cc61d40fd875e142c26a40e5845e1c940a087bd06ea347410b404381fa22e407285410016194c4a58043120e01cc2ff86f91176228c46781030a3614742848f651799040e451800b12961be432389071112015c14e8b4881bb1bd406e40438ace24bc005894b01fa1504021851119e2) (ReplayFast.packedGroup 6 0xe56325837b85663772196c32d0c150d9651b86a71b4e00ca19dc64917d10cde28984d8860f04c415689f30dbd06c60c082b30362349217ac6870c190b9e0ba804285bf03c42b142d795562d4a169ca6d059b20f437f42c3929224e46ad893e85833aa44e542bd8ce619c43a442bb8a7614dc5d685490e990ade7a184ee854f235c485426d84de09b40e141ef873226442fc81ef02dd0a7e1d5845a85370fd437f40a185260284147410b82161342133cdd11905042e08583b484bf19542044245858a3772118c135012602fa0fac1251b3907960db8711046a2cca0f1c2370c7e202a0e2c5a51c5906ce16289b30c960604190898a83631a1c5b441ad97d205fc59941a38486200a0b0c6551a4d056e3ae84710d91055630483831311052e2af8b8680271d1c00941478d0a271c2984127893e380a08ac499006504462bc8c4681fb08dc07e410f80362722081ca3b10f61a2c4e340fd85a2364a07dc0791501039e4268d0281bb18c436e40d194c206da063c64b142102e60368d7702fa382204bc3a309a1021633d8c050d3e1bd4333844b1b9a2eca039c45f0b6d014e09c85cb0d46399a021c2c51445010602085530aa21d42020c7030dfe0c1c33a8750807b00946e889f88017002c021803d0a2e014a005c03d0e3e01045a18041157222e401e864d186e222402181b30a02245c040800b1296241c47a8299059a0b4c45188e304720c0c54440418086241c01e8f650082190c0398299059a0b5c12282d30582228c444850111c622e411c891718ea0c0c59040738082190c0218f65120e00f4039894b0e3e0af458e80530092222445185c50a0222e411c829d11c6245c1818c7480e71c543724041808600f402089170a02014e01e871f046101060218073034e248c49c893f0bb623d43168f65120e00f41e1800b0e3e0af43298b1d1296222400b88a30a9a01044f587ef0fd2059c4108f3f037d010e0f1803c80830b5c1608889134622e201ec03d125e002c67886530082241c45d83df034e031c39a81471145010601e88e9007a051c497803d19e2238c44481311146014c02184d30096010459240539112044445c82390016252c01e8cf111c60c0c153892f026202144a28923073602e404b8a3905be06b4029886710d20cdc19c873f06be2a0c26a82270e960e2c3c887930eaa1cbc2438671088d021601e8cf111c6002c4a5892f0dea0e6c0638889010a04c445182a702220c0c16f86f71d89031e01e88e8817300f402588e9012f002c1cd803d19e2238c4a58889010a228c0888bc511710216329803d19e2049c50d87128083044408a88b8807b24bc02084b70a2a294c4448b4511c600f4451800b0222252c06388b8807b17fc02085110a2a005c01e82d30e4208dc48e814b0442214201ec0410a2a222404288a3022200f2042c00b008224bc25b8a530a2223d428a888911c604c449f894b121a248c3298097149a1bd4020851111ea24e431682cd096e294c4978945010a03ea04bc0410a221454166892f096e294c47a888911c604c449f890d124622e404b80b913ed010649789070082141428e842d179e22241ef8b4511c61cd445185ff00e61c4c58d8acb056e203a020cb4501a2238c02088630016252c1ef8a6a808323d450f80411641034647a80d1114623d449780dd014a14242ff8b4c81bb228c47a80171242228c1668907125e248c0d386570016194c2ff893f114a24e458b862d0bb61fb440e886316fd03464518907125e0ff449f80731246069c32b800b01a20bac51c88630fda2c5c4bd878d1271034645182cd1466232449c403d927e222445c892f096e13ec2888a5311ea034440687bf0f321db406e803d11c62b4c59040dd9172222414e892f0496059c0d188e3026233dc541859504be232c1af8337036100f645c80dd096e1444529803d11e9037645c8889053a01cc416403d89b624fc444829d05a608e449783e50a4203443cc826105d61c8411b814b007a0dba068c3c301020a744b28a2f1aca2a141dd8f2307922192063c0b90c39010637e864d120e0f7c02088b90472031c48b8b4511c60c0c535829b10c606b43f68b98818f22e4483892f049619347bf8b450e75010637e83df120e0104497864d0582031c518898700e6069c5f78734818f0b0447a892f0c9a14840528fa71699010649786fd0a22141428e890707be2f3c48b8889157a1cd466d88cf0fd21be45178b1b17de3d1201ec22310a1009e50c86891d81006e06e89490496039c013801b1d7e056a013c0e7007a1ecc4ee82f9047624bc4d68d710e0607bc222873302061de43ef80d1004e00040a88eba803708dc07380dd129200f43d9823b04961c9400d8299055639d444482bb1c360cbc0778eed14422a9c0a881e512460334133401b807a059c3cd82f90476098c02580411272043c4448057120e006c269864b007315f44c5401b808224e43cd82f90476098c087888900ae241c01e81671032277406e894901fa005c1bd88b90c9608dc0de818711ea05842d980e7105613dc48b80811aca1eb442b8e43127e19fc5dc89450cd21c1c00d816902aa05443ef86630a5a10e200dc03d02ce010449c864b046e0be440c89dd01ba25243cd823b04c603f40878017037a222447a818706f622e402b890709ee245c0408d650f5a215c721893f032e))))) (q (q (q (ReplayFast.packedGroup 6 0x5428c8091045914fe3538ce8845b066400a822c8a2714fc491422d8c8a08b45be42d78d4e3e1a149ce2d185a065414942a995e60ebc289880114310a96450865b05522382149c095057e0a4a084c1570211002e70282d70db615241528880800f002c003437d80160df2109c00b04250b0e00582c28dc3002c5f045238016148a33fc00b0cfd1b560058ee28d7b002c4cf469d8016329a28fc00b0a3d0b6600582d88cb7002c4a3452580161492293c00b122513560058526807f213401f8e0a886b19d470587c7101e10d221ec3c70cb61c8a1dac00f076a10f426a446983122d2c59584690d351a463ef85e5096a1cac648468d929a22bc55588b08cbb18c41cc8af68cb7083c34d40838bbe178404146578caa37d213ec5db095a255c1e187df04f9194e0058df7116a221446f4651907a2dba326c0571bf9190e1c58d6080ab13042618055190d18de36d84128a8b090463c453790be1c42270c0c905770aec2a28536839319840e4865e816f02dc0a2445988b22a42259c4ad1ec21382209c00b1291033620c841312d901762ee88551026213441588330e9a2b5433684130d3a197a003c6db10ae1cfc42a8813109a1ecc0b6816b000e18dc76288cf0cfe238c45c82ed1cf225145e080cd174e194456a80c8800f212c003877b0bb624fa003c8570e7e21343cd84a7175a12cc25a8795000e1d9446788e305da359c1318131025e017231bc5ed00910bfe15482fe840708cc10146358e5e34da312cd390e99187627c84d2806f00ec01b45f58e722d6221fc6cd0bea399220dc74d190e1d8c20d43f3847e1cc21f7c62b109a206442987d50f3626ec1cc83ef00220aac75a8a7f13290fbe31585db109a20644c8816b02da25bc42987d513760e641f983ef087e0ef478d84870ab22654262461592fa2a8c70880ac86db19cc17d8b6e840b0ac45cf89d506da02740a2407d854601f410286de8c1704ac03e80a88c1320f46a2443b8eaa334c21d41718f0205c204bc0970769170636185c10d89160635786b10e4a1a2c4fd89c70b0221aa093c1270515031e11b80c6868b128432486c086870d0c1a24607846e0b141b745ff81ae07722f9c6750e5d0eb616283ac8b97210c2bc851d0e4a311c2e785cb06c235ac2f3c9e50769172e421823706de386c5488ed4851b050428781111bfe39720e0ce15051a384a074c08b018b144c0628f368167144c05981c10a26195407441c1826a070212cc5fb04b21c022e4cc2d1c59090e11b87bc829f053c121828089b30b2c3278f80861b03b418644898bce1cc220dc4c51d5e016a0d3c1f30c6e002c4a48907114621b40d38489179e106a244c8b9047218dc5fd83d50c4a061c11089df09ea01e414286f10f4e2c9400d894a883722e444489170102228c02b800b129208e443684d912ca28bc24441a7914607cc483888900ae002c4a488b9047221b431b8923034e106c26c8a2f0b92245c040848989120a122e4c63703e6241c00589490472015c20d8bfb07aa18940c38221050a01e46ba8543125e30b4417441b92ca136202fc2d100be02ea0f9c637142a19ec0f941dd83ba0ba2109c6db113d07ce31b8a15143217241d78685189207cc7aa81dd1a2217cc10985cb079e019420d85730df5172e31b83af0c1228547c98e1f0d5e2db2109c6f90b96084c03280d71d1a048417445f38d4e292a2e5c477085d172607f8d1d0835086e3538dc283bb086c0ee428d851a365a0bbc1770c7236a22e3c69f0d89171611b8449108516be11b836f13a6349c08c86a682b328bc2358821005620dc34e862f0786185c0ac877a8b2b029c21d458b8bba255a2c2c84d0fba27742a38b4f0cb600fa2bbc5db141a083c0c64575871e17e22a4c8b103660b5a1bec947116e0df4443441f87ae107a29eccb10e99028e24c849f0e4a3c746ff89d3023204fc50280a28a7713fc1ea863d0f8a33bc04d84f08a5f05fc296c50b1ba22f9a290c2d116f51476158849f0932386c4d74517846e3c421b8c36d0d7a0dc228ac3990ff10a0e0c387fa82b305640c640c3913a015c4414037806e0a0a048c1370122030a288c05b000e1d92286c89100ae21d2284c057000514164ee86f70599140637b883c875b26cc4de83ad1bfd13ee2a18c3289b31fa43cc8b9a899324144038b16892311f414981251409121e028805912d910de3aa82bc884f351454a88630a5e1df20adc2370c7e056c30f427d83be208c13e8a0c87a70f5c21340c19e860302059c06b01650e8e2c289fa81670b440594289857e3bc414940c5802a0b2c14480c483f31d443cb41bf87a62682074c015057e03a40198195037e00941d5841108a213420e0c091086d03a600a82bf090e00946c683a3037e064477880e8837f06fc0fc81c0890f0eac248841088e31954539446795461d2222fc72b057906363ac87890319112e09b8db10179051e48c8146810b18cc042428b938e0a2a223cbd9160a26a431e86a509d5079640d8530828f1a1438d8c490c66271c0a381e4888b1a3429844398c921b820e4c1c9038e1d2a08bcdc50232045c148442d822e0db2204c47d1bad075e019834b17fa102403280ff03ae0ba2204caa9188a246c1f043fd824a36920d6c64f0b0a1a440d643f58eaa2eda1e0c17519890eee1658cb4876b003c269439b80da2f7a17ac3b105e9) (q (ReplayFast.packedGroup 6 0x24bc45c8ae7122d0176377841300e201740a788e3128a322c47a8a3f111224bc07089390bba02a402584d704ee0e2c73640a98dbe21543b88939026202a405780791d7a01244e28167127e061c72883e91655038631488ed056614e407088ee840f059c75e414f836a017620988e300ba053c3798ec903f322e44448917119e2b34438414f80ba238c37985350a4a134c45c892f1112245c467804b07cd01760f284131c5e238c0388ac30de63064762807d0c1e22e44978939111223d446789450bba04c43188a3d04820c1c4258857193e0bc417789650e7e0e7c1ae820710962594426881900ba2eb40a7866d03f2089a03ec6db109a214c425882712ca22e449c888911ea233c4a2893f163e18c4120807d1cbe14b40c4883f175a1d62144c9391d5a24fa110c06d044109d663d831d0d1e0ec419684d684d7179c01241b58a6227ec0378eda83530a44707809d006635ac2f3800f099a13a44f740e18c523e9c372409b8042026a038c41300e202ee44482ad11c5028629280a10bcd01c60da858301c21db414c81eb00da28fc0ba84d7074e3bc47468071017606a4144422187560cda0dac29918f609cc138806f02fa0092070c57b05321c640708c7b04e61c4403789fa81c315ec76486ef18321c643b68299093e1a2c38984f701c209d43c480b481c31c64388826b016a038435582211b5d038636081b50d8d02860c880a08137134c26b83a707821ff404d848b01c23a323b6c73508250eee19483ba8e6b238c15188b88223050428781108e672cfc4b1894a8e53164c4ae46819106030c1558cf2881300bc20446398a9a35f42d841bb8ad211fc6ff82350d02014c1bb41b9837206ec32a80168c4f37c40074555826a08dc36581b713da1144092811f0a25148633b816d0bf5141e31f823712aa36e407786a7153a27621f1c71b06c23a141aa8711139a085a187c5590aaa0c3c39987b886a7140c28342b78a0630b41f182b680eb01d401783528a0f30b44fe436786ce0582278c5f90c0217840f6816e864f08dc4fd871b064d07fe00a86551aa607fc0e142599032277412c4371943204ec18a837087f3141c5b54327864e14821f1c50319dd057e193815e86cf03f432a823704420f8c352807486a7195411b8031092e27041f1428f8e3608dc686868b13f6271c290405f802a0e9402f836683af159c59e41af92a218e4738860483571cc43f241a59c5a0cec27b8c83149e2f942768dc507c212642e8419b8b3e169461685a7067613dc64184d117ca28743948e9d033616b4735817b03ad045e2d281fa816b1c643798353093200c4159828f0522045c4ed8ed5035602d208bc2b3093206bc0d2876d016b33142ea85cf016a045a1b2c4a10caa1b020fdc7190e2213dc5e884d101fe099c50e803d09420fe40fd426797a203fc27b871909e2260c39a8c4483fb18cc19d8c490e3a2ee40fe881104ce06645c9427584ea045c2ea8dad0a5109ae1358708834313dc22384d1149e00cc353877906ca06845ff8627021630bc0438b2e8f131264352863f0d811e1659c8e328f07008c00f85888f030f6c1c447798c660d9223fc5690ada0092207c40f08fe34b23bbc1390d4d1dd66d58c2c8edb126424086c08ecb10840194761845e088436345a1893216842ea475d89422bba3a7c64b0e4a08dc09c8a1118dd1d2e6ff849f1dc9035606a8512870f0e1c60347478b3e13ba39dc5e30786077a063c725018d1ce639285170c9608dc206801713b608840de4737945a144a39ac71318f51ca65688ec717551c8e3348c6c80bf04ec02f47218c962c6238fc4a719a917fe31985a90b2e2c642ff471d875218122d4c63919f511062d4844100651c5e38d8182839717740e5816b03121d3a382c5590e091a465d6874c89c3013c64342818b1e17742568a3d0c6221344258c9f0fba28bc5b882491806305406684e083d30a040c481e90d211a262a1865c8a5f178c6618e408a5b178c34b89aa867714bc296868906751c56182872e8ce31b5c2a6884e8b0b12b442685850ce2382a37dc2ab119e006c443462d894e321465e421b940a086a248c09512a612445d440f5847603d210fc6311f05063627f8c2d1b7a00ca043cd83043e2e7a000c617041e0634000808681071b3404144c98c7e132225fc6cf097d16c62538a868b5f08b456445298a5216c22d6c5290df516ae29485ac8b1314a42c445878a52161a217c529085d10ae294842a886314a421840e18a52038206cc0d9124515be2b789228ae715cc49140d581aa248a2b8c5711245108e21189228b5316ac49145a38b46248a2d0c5a11245167e2cf89228adb15b4491456b8ad6248a2b4c5691245159e2b38922885310a449144418b52248a210c42112451096212892281071b3c041439188820e4221ac55b086909f6316827c853b0a7461c44c9858a16ba198c52909910a8615083308b970b142e540ef8e4a03ba389c0211659193e27e876e840308047b543a187060e8201ec50b0079165e32585968c170a8430541b18c9206c2238c2b508e1033e32a80ce8c8b1c7438b43678c9e0d9a03ac64500e9196e36b865a8e0f30b473b41bf8c7a06fa37cc6450c811bd627c8a5a8de30ac477a41038e3a040a376c2c5164d1ba62c18c548dcb0f9449846e395ea104a2a4ce75082508b675f84128123) (ReplayFast.packedGroup 6 0x228c1768a7b00e229a407a82e30112071c0b88768830b340c49c41698de63b1401b80071832238c48388b9128a233c25382a3048205a449c8685136e2ba45618167071606820b4c241054617743ef85450dd6213403c818701ba23d431e83d5105e169c1a74163937620642a48d1b115222bc45588b311160e642ee8631094e13142fe82571a2d00de3778169030a00dc3798007120e245c45c8945127e178c0b141859586152201bc1690de61a1400389b70c662ba40b3838b1832238c0c280368343228c1768a7b0fe21e643d087b10ef6270c17185eb0bd213040e3854b090d00de76286db120e2f3c48b88b9128a233c426884b08ea0b3c12089bb0f362e9c4b2854f042a29ec4bc80370a21061614c8ddd0a9105a600388e3120e24e448b88b9128a177415186f302c73a0c467415991a6237446c88d5114e3e24447414d8b3e38b209ecde10696172208bc59f09d9032e212845a80fb0f546b68c2d12c101ae40c89bb0fbe3c7c4c84035894e28d2006c4a7176900264fd857b1852134407c8d050bb20e0c357861e800f104c47180070d0a2bcc379807d000e1a140658009001a3afc25b8c19125e23d44678647127e18bc176864b16322b6c61f871d006a213442988570f361ecc2f288270e7e29ec03881670d06251441f852f0a5a1d6401587630e621e5c03581691971042e11e83f28197002475f8007136e059c03e86f31302233a03ec009114501c60658f2880d704bc4cb406782d634fa003c009001a1bcc451841311c608b432388cf127224bc31b884d0f3629ec0038c18803f1b942ba400d80e215ec38c806717a213dc527806b003e00346e286850ef2045c2e9406b97a215ec29d807d14b207ec03589fa801b019c038800d003f13dc2bd84d117a21bcc38c8953038a01ac1c183e113f60684298400d801215ec03384f709a201c45278bd10e32042c6e28017001a0e0c6af85d90e0e099c00f8531030a1ae435f81950379019e3798009029a143c03381590d0a14c459786e70b2d019e60c850f0e3215ec03384a10bb204f409b89fb0a5212041b2415988260534559806b13f614c4175804b0de60024451822d11ea24e43238631187d053637986ef00e2002403e814d0d0a14c40fe8c1908263afc4518917119e251449f86db095a178c7ba407d8e3215ec285807c829b104c00486f30dde3afc60c891711ea24e4323894501ff18c42c5407188261bcc0048b1500e2152445188e3119e0bb436d884d0f36098c0258ab280e315ec038850b0e3201f62508c690bb203e426940718de601f4038841280fb1c642bd800917a213dc389807d0d0a1c4407f881118d22aa44db8499165101f627b857b09a21c6408583830f8101c676280090a921b6c02ec4031095002647186ef00e2104c0048c7b0b0609d402e82211c5e01f40a686db109628bc0f58167056a10cc18e8c1902b20cbc49787b5122d0566426885710321cfc49c88cf11ea245c4a2892f050218c42ee8d40829b1bbc004831d18f6160c02e8221082638bc13a8c19025b24e445c88cf11ea245c4a282410c6212b42ee8c9e80fb2adc02ec8e3183201f40048c7b00ba1ba41f28433063a0bac20980710db6212c42a80a9145e204c44488cf122e24bc199812d095a03840988b3107ea16e202ec8e3001201740a68c1900e201f42098c7b0b061b6c18e82eb01520cbc15981a90135053603e800918f6160c18e82eb082601c429285e718321b6c471884b145e05340548889119e23d448b892f0666163c6708ccf182a0efc03f40a990ae1cfc4448e2106b501f6004832b065200f402e800918f6160c13a831d05d6104c03886ef0e323064345849f0e2613dc36d884d1096215c415873f00fa238c13d8939119e23d448b8945066a0ccc25685dd02b22dc40548631193d02a612482e10cca106420b895e80fb238c1ac835b044a04a436586c70baa120429487c3024a048c30d40318062238a02ec009063a3b1463d82eb082601c402e807d0dd21b6c4258965054e238c649888880fb0174004831d1d8a31ec2c1827505d6104c497807b11120c1c471407b91ea18c449c405d80120c7463d84130e321c4c47184f703f100c645c8889119e21c448b40098dde14d40048031044e2cca018c00900ba187402e80091856104c0388c191db602a2004c05d00de01ec37480251ea600242b8805d00fa01bc03d86e9004a0e8c379870b088e05f432a82330406276c361884509f2003c0f083cd006200b46ea85ab09e5002602e806f00f61ba40128f5300de017403d8c110dd2009427c809702f200244fd86550466080c0b181d1037a10141fd86c5188613b203ec1e500f7017448c807d0de60bbc02e841300e2306436d83e510962154517881305e224bc47189391112245c467893f01c204c42568ccf19c22dc44ce85b9180201ec1e381ab09190bc631e853885df104c702807d10aa1dc4425896500961bcc15388e31112245c67b88b8852303842da407d8af60174285844516e50176377805d166601f403683ba80fb01745998f5300ba2ccc03e8226829f1e04217802f08f22c0203ec071082601742b884cf029e2ccc26586f3052201f44714291802e1f041ed800f0c7e2b1a113c17d04ed053e038841300ba15ec054857081c3163c48b40a98db6212c51780a8815f18c447a40a99112))) (q (q (ReplayFast.packedGroup 6 0x19a44fd80f9153617e2060c00705d6271c130843302d61a42058c62b109a206457688570182072c336896c8113001c11b871b064e13f416881270112124400384fd011207d460c86f30e363a142d583e309da0ddc50e870f17450226003871b06de0dd44e3870f17462fac22780b10d8e31345244071806a0024003871b00e20c9c3778e57024e24bc209893911ea241c7b2893f1eee022450586471832129c27d4089928a228c209854911721b7411c884d103226ec5768991152605ac78d855901122ebc3ef4127819e0d9a038c0350012001c1ab86fd024e1bbc72b815b0cd227ec0718945125e104c4518939120e222449f82ab00ae18ac681884d109620643cd897500e2379c576826309723cb4187415b800e08dc32a871b1426271c0b089db0e221f0c1118f6e80e308fc03841278012001c38d8413114624e447a89071eca222449f8f771c8628d43fa82ab00ae176c42684ab0a82049a01ac009000e1c6c081815b006a15ec27b8bd1064a13440db81ab14ba2a7a0dbc7c1081228720adc00702820c9c16885030c8a311c1454035800e040c004871b0dde395c20988a3127223d44838f65111224fc7bb8035146a0aac02b8d030ad612ac426812790321e6c0388f410e21041e00382370e3616044ed8d0d0446127c4e38ee1051500d645188f5120e3d944448035127d033609c834906e9002600382370e3618fc0048127088e344451b815b00661a5408380cd0c9e04947a340cd8c7e001c32085490de62c5460c80cd046e1c6c20988a3127223d44a28889119e18c42ee86dd109a1e6c4158a7f039219a470181b71eda113c38882eb03c1049e004863f000e08dc38d81270cf20f5450989c702c61a9c3648d6d13e1058e5288bbb0dc1049e48380090826001c11b863f01b6033438d8127064e0a3c38b846f0d4e1554451893911ea251445c85dd0f49049e00382370c7e036c0668c190a92049c492887f0c9a2262093c4a703ca049c44b86891121049e2a48127115a19344374127894e08e43d2850d0bed002631f80070e36040c0b1857b09ee00240934163920e24e420981ef000e08dc31f810301b603340b18c1883df001c19382d10a0d07ae1a1837282c7152425381e503d6058c448850d115208e42fb4163894e152431880dd0732213440c89bb02c611d454984c10f4a153c0f741eb916622743d288f083cb18ec2ee88f10c620e6434040db857226fc00b8a62819b001c38d869f0cfa060a060c5db04722134429885710321e6c3d987dd10561f7c5d38827039637ac06d84b51cbe1cb45ce8e4701820aec17282f7019907863cd8c1304c502ae15580aa83bf0ac4421862713c60e9c70d8841083d074602586ec838f05ac56740c3926623c40618c8c83571dd400341a981e215920d1c06b109904c62538b64825f18bc472410d8b2604342db411b8bca12243ef400d8d9e1b6c426879b1376003417f8c650bbe03b624382650bde10fa060c5910e5101ce1598c5280b718ac46d403b8e0a138201bc69f1b85001e377841300b6306401d8685006e001c3798907128a24bc0398543094e21344dd84c30982012c1c58ae9127e20fc3c6864680e71b5c36d862906f63afa02dcc1900761a1401b80070de6238c4838945125e22e446784a70a862534120884d107e26ec49f8c4b098100ee20988e3127200ec4a68aab00b500ee0038907006e24bc49c89450bba238c426885510ae20644dd879b0fba204c39f8c19094e150c4bb800d0fbe1304261839300763afc45180c101ea08e4315805b9172012449f403b807624bc47184e50a86129c12580731a0e2b2c299805b0b6901ce47a8939125e238c070859100e624fc31580ed055a0a8c444811b117103b602588f501da06a4094813111120b2c1fc407391c623d40248679117222240d181310fca01ca076c12f01da01cc1af835b0fc208243aa41a98bba16ec31a866f150617ea07ac81901122bb44dd85dd097a06a2043c0f5010e11020d4cbaf0fbe08fc64384c504ae39420b8c52f0ea9016e20b848d00b61d9c3f340f59b0602540c38f3109e90226549808881830c0476f4037806e104a05ac62b10fd00de3778007120e1c6405a86851832129c37988cf128a238c01b8171045a191c45182ed035224fc2f1883f0ef603d4426879900961b743258b1914f6137c3178167057e23d430684a1068a0e9428c80150182103a0d4c0b50de6233c471817111460bb4323822d000e241c3428c19094e00dc3198ae907161fc402b8621111105c656180b5927205c449f862b128a1774003890711c600dc2d986f30352306425380b51a060ab444488c108e2245c47a81ab07861f443fb882304fe077c3ad820f133a0716089843a816b001c4838945127205c449f86f3035218ac2ee8037109a20640d581c5094200dc38c86551452266436082190afe02d435541c58bba19a438682070bf506ae00389071832129c49c893f0c5600dc7b282b307ed06a6467862b0bba08b432388a31a06213440c879b0fbe12f40d0ca9315da2efc54b4185847e321c78f85fc82e3012401b4169973e0ad4248408995da1d22038c66913f617ec2fc80e312d500de20986ef006e136c00386f31d8a05a460c88e3120e22e44a288cf127e0a8c25382410bc620fc3bd86d30dd6151442687990f6e06240c285ed1586) (ReplayFast.packedGroup 6 0x20644dd806b0faa1b444ca8baf00321d0c3f08f1b08ba03c4620801080a33ddc07a80510bb63ddc36b8985109a214c40c89bb0faa023c63284a5132a239a028c90f11de12941cc86d7130a197410f884d0abe01444ee851b00d503d60008e9511e6280449e85db00d6213432d4091800e030c00388a3012203d40688103127e176c36c884d1032277400d84bd1dfe319c6a588cf0e922ebc3ef8239027a22e207ac8a30122040c28c84a1000e034407a86290c5600544e886570822103c42d83cb076e269452a86db08ae236c2e888570d8a0c0c094873f1ee1040e75f8efb13a203f41fe895481eb24fc2ed8d0301bb213425e808e81a300044a540919146001c04840c38c5624fa05bc4ff09423be42ec85c318590246000894b127e222431582ab0dae21344ee8c671376261425e808f0d9a1b3c2ed814b0be2040c440408f8dae21344ee8c671032261477f8749175e327c11f8c871e4e34fa02bc725046e0ae406681b90d46065408a8e66801b000c36b40078826241c0478007001a1a7c31f86a915f60ada006c00d01a2023c00380a501ee38fa006c00100ae03440478007014a245449b8e9519d622dc11c800d11e6280431880dd0e7a2134429881913761e6c63287df0faa13142ef805900a20e44243816d18d607c4300400d8002023c02b80d1126e1a7c00389a5012223840068e3e80af0004450808f000e029402b80c2811f001c45180d1016e03d428180a50c7e11ec047874701ef1b6c001c003109903d60008503126e3d2c31f89bf0cf211ec45b88f3011e1e943a340d181ea3afa05bc0d1107a228c00380b7107a2dbc175830302b20b4412140b7833202dc29f8b6f052a0d3476540d18002228c00389151e963a5400080d1054a03d605b854881a3000449b8091140223cc31881a301b902460008f85116e0afc04840c391321b5c36d8631053222440488548806b18c44724007800e104a004c23913ba1e6c66087df151a33e4254896c800f241c00088a30012001c01a893710fe32dc62082f90dee231201ac0d1000e325c45180090a9200d407b887501ba015e42680031c7d00d60008c97110e23cc02b80dd109a26ec2d88e3e800f24e4451800901a21524003883d0db62dbc4268309061620644dd89dd059a37042af859f0e92258401a80c310ea18c407a4007800216cc45b89431e96221c11c8057000e129c2cf896111e618c406e884d103226ec3cd8a9315da2f1c0d48c0e81ff167c4b04009800203442d9853b01fe002447e8877120a239453c863100e321347d2801b117e2402004cceb000214ec004893710fe20f41558057193a18e40384009801220f408388830a2a21d2083c83d055629e45b7884d06120c2c40c89bb13ba030c54682cd020700d43a440098002250c44388f30556015c31880dd0012213446689bb0b62335207fc0d10a76226444988910c621b5c426881919d6000444c88a1107a18ec4b740d181a2104a07cc31503d50346024867f01a103de02b85490db621344dd8cbb1c7d034645189070a9224e44a28bcf111222e42ee80d0806b1b6c426879b1376015c67c8baf098a12fc01a40d18472001a05bc725046e0ae4066853e816308dc31f8a6480e333544624035800e1ea411e823f190d00262ee86dd109a20643cd84bd03422e22003c0570bed000600080710012001c00086850c96343458c871b0dde08dc5bb840d183202c40838a13028e271c217871102b606b42c38abf0d4e1acc07b8a511d19002600380010d0a192c686871b046e2ddc15c8e1b06de29844e34001801200d400080d1016e245a068c00702060b5400b8118816f000400380350206306437780898a92104c49c88b9128a23d4451823901fd000600380350206002415c80d10dde24fc72b8413122e24e447a862b183212b4000808901f2241a000c009122e12b4068893f0786104c4a280b704f6191c451883f12ae2ab4093873b10460aac34b859b000100d60048035020e051448b4147800e1c6c1938366828b002420980350a92306437784ad000e1c6c49c892f1172251445180e1047217743e487df0f9621347a286dd064e0d9c05740358012245c0048007046e0ae4209893901a224fc3158c19125e038438d84ad0dde395c0938323154a00d43038363120e386c4fd80f916ee195447a4127816e12b4068893f0826001c11b871b0c8e228c3ef84b30eb6213403c83c30dba326c47a82ab0caa222419389da8233001c38d832313a6181c1b180a3027227ec10b8cfe820f001c38d8323058a274c30383630de604644fd83e3000e08dc38d865514260d9c4e3853681f3001c191881c81a3387400340c187de2f543a240b7800e0ae418b8341148502260038323036900d600382370e360c8c72e88430d1614da004c0070e3608dc01a80090d0a192c3778d0d00e202c4093808902b502c6003871b0d0a0342044c035001201c43258685000e343438d823716ee10340a386a70b522e840af816280e3001c38d864b0dde1a1420681e3020d00d6003871b06460b1430389d30de60d8c08c89fb04e61c44138817d0afe051405b808b02d20f8a004c007046e1c6c004803500e21bbc3798c191cae02245c5892f0826228c49c8889127e191c46783850c561b7442688190f361f7c2f28aed14fe12d405888b90572030429b885f06ee)) (q (ReplayFast.packedGroup 6 0x289c6d58b508013002420940018002066a0b5c0010c7105a6000878282c700042d64161800216220afc0010df50576000837c82b70004198415980020f7a0a5c001080d051e00087d2828b00044c6413d800216ba094c00113ad049e00083fe8237000459f41118002221a085c00111e5040e0008914811f00043494089800224da038c6770be5015e0008937169e2492004c93900ae00240388089124e226c46d89c9000224f44ee801b14d633944634089800201c431586d9109a2774044894a80e3000402b8009000e0344038862b0bb61b64426881913ba041c451801b125e233c5af80af0e92023c48b86f7167e17ec380816b0205039e3ef89a7087a042a047c62b015e1b6442689dd16be006c46785db1032041c4258965011e039c07c88b906821bdc52f8945030e1a646ad40f98422062c16140e78002176c31586d9109a1f7c40c89dd020e2d7c057801d0fb61d443c7874d0f9a006c4298827105612dc4fb8b3f128a20ec2fd8b4f06fe0e740b5852d039902be33a855b15f1023e11c88b906821d3408583791e49019e26e8b2a80af0004068805700ce18ac36c884d13ba022645188e3003627dc399406780ae03444e480091136236c18189dd00362a6446386f71275015e0448e3f114601c404480d1000e039c2ed862b10321e6c00d88cf015a2224088891709ee019c07c88f51c860e5c429884b0faa015c290808e80af22245ae82690472059c02b88b8811f176c2d9874d015e31943ef823f0216023c1c783bd082a1d4a088c1111a0502be36880ae8223212c5178853104e176c31582370e4a12b43bd8c65134e29f411c88b90aee0ae41e180cd11ea1a8c4d241078cee1c040f685fa81f313dc5b1857d027e0c5407c8dc6815f071c5d640ad8e4a02b2009c4f71b56004a056c51702220c4a044c0d10b66001c25b80710c561b6442688a31f4a2512038c009127d019e39280b71be628ea024c7250d461b04361849900e1004e61684ec801300044518089129624e400488f501da28f2004c001015e24bc49c894b1146001c25b83e50cfe012422386db107a251445c8917109a212c42a8c9d16de177411c89dd12ca1dc41818309061623e43ef8b0d11c612c42ad800900261d2403388891a421eec3958107015a0cfc106820b02b902be00089391296022445180af11ea18c436c80ed909a006c5c140af8002001c0448567129619fc07680ae823338fc32841158ace174407985131c7e11dc51684d0820f05ac2f7810384a62a8c3ef4089811224e207ac54714ed022600088a3000e252c33f8049107a251445c85dd047203d404488e30e66218c4fa877d0db212b4318891700fa23d207ac0011296216449740898002228c02488b9047219fc4a285dd1296001c25b85b30112245c03e88f50c621b647d2884c811300044a5867f107a01240038089095a03b42a08da080fb18fc28584a11a52209407a807c81f31c947818c2c81eb26a404c86a681db079c3bb89a481bb04fc07c40c19c7e20f2057c83d16de3354765407581e217ec78081ed0ac501c6117803280a3128431e86c08023129c08d4007800e104a004c6f900e201d2003c9071272001c0088ebf0a92002445180af00b23ddc15580510dae26144268853103226ec00d87d50182155c04a85f1132a22f45058874818321f450588c280b302c402c8016815f000400880070012152475f88a30556221c02c8001127a176c47986310556221c4968a01147a213440c805113d2282c0b5824f119a030412e4059833214fc1a48294802300040038059126e394c49280111131016600488a301a202bc36d884d13761e6c4ee8c6700b21b3c0764009920e24e400380091d7e152445186f905560344497893f1112025431585db019e2f3c64f40958aae09441268a031e7500264838001000e228c00489371ca62494008c8050db62314282884c8013001c00486db109a1e6c4ee89bb114602540688c67002203b402c862b124e32cc46d40958002001c00486db109a1e6c4ee89bb114603447278c67107a325c04a80ed1bda23547598a6a812b1b3c37180588013001c45180090db621344dd89dd0f360344633801101da030c02cc0dd0db5004600086db109a27746a58c6713761b3c368823d047e0044643862b1d561302004c001000e228c36d884d137627743cd809501a2016463380ed0fbe03d464b8e25059a3b7476884bb001103b636685e101d903d600089dd1bda1f7c75984a71c7e0b32076c5df029603b204ac0070db621344ee89bb11461b4411d8239047a08fc04a8c671a96321c26084c50aae3b744bf87571ca9025600088cd19b222da00cc725003101c611b82d103fd001e003841280b30c2c2b0805914e9004640c89bb13ba12f43ef8c671a960612003c007002201c447e4091812a326c2e44071800216cc449890511fe18ac038408f803a1d243f3872b091e0e3c1de83ec80e301c436b4067895e12c400e87490f9e1cac1ce80668023004449c406b8a9a3352008c5b3000e228c0488f7700d6004436b85db00a23ddc42688530faa023c4ee8d4b1376206425e8c650a920aac4ca829310e9004647783990dae004442686cd0bc2177c40c89bb13ba087c7908c67090d01ae0008f770b6623cc500893d0bb6004200cc1410f3e1722008c6d714822134429816b02da) (ReplayFast.packedGroup 6 0x3843fb86111819016603182a90055012600082ab004e3afc2a48007009202cc088888110fe08a42ed862b109a0964280815e80933ddc36b884d109628bc068893f125e23d448b801b19c62e0a01cc2fd19b9009e0138412805b00bc27c84ed1b561102013c8a3000200b4013402f879a0f4470d8f24805b228c00085491d7e282c067802b81a224fc467801b109a2b6c47a402785562222008c54711f5002650c8b690049000606b8027005a000406884131146238c48388b9194a24a2000c02d01ae00ac01381310002002406884131146245c48388b90a9a00440d3888919b623d4040829d158a1fcc271877307d602aa008c0f7002203ec004402d804e00ac00080d7001200e4016802f026218cc504819912a22cdc14b83b900f22aec209402f8262149c081889510f223dc2a68d74805b00e400080090c6628244a882bf166e0d42013c02f005a00240008c490056035c00885ed0b2e038c2be802701a2104c45188e3122e22e433f86db14ee0c0c2568239128a21342a88b6f08ea0b04339853c805f00240158001002200e4024834d005e07cc62486330b2e28240cc81af0afa04cc14b812319d9012600482d7000100e600080d719d6058a016c009002200b43a780f6805b002400081f30056004406b802d0d4e1c94624863300b208dc2cb81830d9215f409f8669093200cc29480dd032e371c1a783a109ae012c680832f00ba084c0ae402d8d4e18cc30f802d08fa14a2016c50f02821c946da8a170072126410d8f568057104c00480110002035c01580bd009200b431985a712c2005c04980e705b205dc36d884d13ba1e6c03b867b14321a1c04c86b1013e070c301814e8133034c36d884d0f36211c04c80c680ef005c07382d902ee01dc34f809f07b62c4427a8c5f0b522ee459a816705d2052c1758278813f026404f80c7818e3a32073c34d023901de319884715f6027c04c8e8d00ee00841d98ae8812700240088001005602f4024810f005b00b43198679012501260248008817b18cc51b81f309ee33bc024802d0b4e293c1a984ef002e0b640bb8098807318cc5dc80391b8d00ae004801101ae00040158049017a03444518907111231843a788ce817b05b40168633012738c415b40498c660f72015c633146e2cec27b87250c6604e42d385d309de374401c81211ead000620980d700120124000809301a200ac45140ad8a9a241a015c5ed127e238c48b88f5060612b431783c315b636245b7884d10a6212c42b85510aa627743cd8827145e1cfc4ce8a710b3602b43ac895d00561d543978837057a2b6407340ad860614bc1078ad91a11024e02480ac8003012406b8011001200042d3893f01a2228c4718303012623d431786d91b1221342a0854d0f36241c27b81a501d9024e06884a10c920cec483854d094e35d444484ff0b4e04dc04985d102d2005424d8f090179000602480d70022002449f80d11146238c18180ad11ea18bc36c8d89109a15042a6879b120e13dc00080ed89a6031e025813c815b034445188e301ae0044004833b01da241a032c64b0c5e36245b785410cd22f9426984d1163201940c5404981ee035c0088009114602b43a780d1127e012447a862f0dba21344dd8161120e153407d8cda8093245c25680d10e4a192419d8049120e25142a685e301f6336c3f4877b0472031c11b88b906260d0444640ad927e002400880d701ee043447a862f1146034405689070a9a129c56280fb1111058639280c70dee08dc189817f0afa04fc795816082ff031c50c802502fe1ce20b0c2370c96031c39280330b2e12645bc8ba4828f26ec2848cba815b13dc392864b015a08dc0a38a4717ca134c06e83e11551043608684ff06761c940638237134a058409f8bed01b905b609c87250942169c27f85d6828f374411a857d14321c743658b770b7a0f84689400189ee13441d88be5190606942d28001143a10ac33d86a30cce076474e410f8d3a0342086c4ff09421c9468585cf027e30b450c822f0eb9035e06b841281f71c9406383130a2d03de068841302da228a013c0270e42188a07ac7250b42386c1ba40498cf60122008c011082503b62a68a76802324bc06b801101a2228c07a88e281af034445180ed0db5004649780d100221b6c42689bb13ba241c09388a315be233c66a8b9701ed004600480110c6631240f9859700b21b6c426884b13ba2594451867f1172006c467831317062d3c334871d163201942ff80d7065e03ec74640118826043400485ed127e241c068892f024e228c40286db1792233c42689bb13ba2dd40a3870303e2095408789451f3200445c1410f8cb23424221871f0981043620988a301a20434087892f119e238c6728a76821b228c068819b030a05b437b86db109a214c425885513ba209c4b28813127e24bc4a288f511722d7c31782391cbe14b466a8b4f0a8e043421b419b8012061432583e5075e0aa460284390db62134425885512ca28bc3b8893f125e22244a28917117234842f18081079208e414287df11f206242588614830b00240b681850dee1b6c3f5892f128a245c2c28cd480c70d0415c864b06e22c6438e8ef100c63a3430280d703170ec42cb418586820ae43258a0b0ffa2ad46b586f70e3a2d8450c83151db22d1c174416d821e233a009c013068205b41eb8f2482db)))) (q (q (ReplayFast.packedGroup 6 0x144a010c0010e4a0ac4010813f0ada26bc2d08e1a803b0074003403b89ee167c029856717ca134c276840907c100760d98000800f034449c801d127e18ac36c884d1032176c4ee8107119e238c1798a990c120404780884b145e214c4138007122e38fc02084ad133a154c41b87df16e210f43a482490e550076068893900560074003893f122e233c45c85db0c56090436c884d109620644ee87df12ca041c256806703122a8c3bf8db70182263a013c0010a16025a00ec939127e00ac46780070bb618ac36c884d10a6212c40c89bb13ba209c5178107122e00745e7890716e21dec77f8c2304921d2464389a708361f643c28835009e10741e38380803b000400389170c561b6442685db05623bf44a2801d00020ac442487250a3a2d8c11b80cd00f1007600086d9109a0ac477e8945125e02bc01f8e3e8033080423f40079272001c06880191d8a009c49f8907119e238c45c85db0c560bcc120862d0db22134425885701d620644ee87b31982259439f810715320b8c17281091255006649c80190b66001c013893f120e233c45c85db0c5601c412086d9107a21343ef84a70b3e007401d801700021c9441e82c5046e028c0dd866b010d02360158cbd061a32ea01dc0010b3e1c940a082c70a0606ec2e9401d8002167c41e872509fe12840b680b70bae021c1b581ba803324e436d884b12ca214c413884d13ba20640038027127e241c49788cf1172176c3158dd9184a02bc1208107003a1d2407c87df107211a45d7400781a2009c003801911b2231404688fc8033001c01d85b3004e24fc48388cf11c618ac038801902010236179895b16de00662a680c0800f24e4013803b00aa006400340559eee36ac0b6818c800f001c47f404f894e153465d8b71009e0152003c007046e024a003c02b0db221344ee881915f23704380855f0ac2001c04684f080330004158803b0b66009c2ed862b0db221344258819137627740838907119e01c40608019094e15344448b710fbe092402a40938002147439282b1019a021a038c5db0c561b6442688191dfe2be42a68070810f19a441e80798d461b1a038c62b0db2213440c85db13ba041c4258af90e02379c17e82df07261d24164878480770344013803b0db621344ee807100f218ac6c540799ca63a22038c9271e663c3a01dc05d1b56009c36c884d10a6212c40c89bb13ba1f54413893f120e24bc467893902b208dc6128dd90bb62be416681070cd201c44188079010e129c6fe800d16e200ec57b40878002021c22084ed09ea135404e86550d46281a03cc5db077200bc309820f11ea118434d40598852120a011c725000213dc6448a4f0046386c1a385a5148e39cc54f857902f23982011c0010a3a0ac427b8c891e0e26bc0118459153e1d84616405389ee159c269805909a1009e01380d0809300040be81751ba209aa013c05d0056024c02484f7119e01e436c884d1096215c40c89dd0f66259439f893f117224e412085db0bca041c0298ec5073e238c0f4818905e6279c69d802680a7000436c884d13ba0a3411b80528127000402484f7119e01e46448a4f0566024c04a86291eee00f42508a5902fa1bd40198cc5031e003a04ac02b0db22134425881913ba1ecc49f89390bb6041c47182f313ce15042a9855109a20e2c2fe816f048e2dc40a88b028127000415984f7149e36ac4218c2d006615e404d84ed09260f5c774862680a7024c26885411ba22be4166831f0cd2014c78a4093800218ac36c884d103208dc16285db0716379c2fe8669107a059c51d81b9183a061c79e8a451ab501e6000804909ee32242b3859f1d9201e47bb84a1012617444218c95028501e627b856709a20e2c36c884d103238fc41d40598b3e293c08b80df0a2638fc5168421070d0126068804900b2233c03c80011eee03a40618925115e17d443f407980020bcc02483571d8a1b6408085411c5e02a202cc049119e238c03c805d12721b64426884b12ca214c41389dd00b20bec17e893f117224bc2ed8241015e355407c87df0e9a1d445d6883708d101e600080791eee210c049c56f18a901e600082c50db2018c426405f800201b471785730ade1bb2024c0d100923ddc36c884d13ba017c4678d4505e620f402c8e3e80bf00040248f770db221344ee82b300ee0164175827311c6189c03c883d00be015a03cc00110860e9c1e98e1b13c501de00082b300c738fc49c805f8002013677e89448093012447188cf05e6013402c805d818624e202ccd890a8e24ba026c2f30231012600084f9108600bc01683ab133613b404e85ab08e6097a015c24b0001009e2a885530e9203243c581ce80372d3c37f854d11f5001e27f802f022d000620980011d7e00042a48e1d0826228c00d800105563afc4448725046e00042a489550a2e050470d804d0932192c003850f17da176468e8e668037104c4518001055622240248001004e3afc2a48059003600ac068893f125e23d44838bcf128a025431785e3193d00ae00d86f70055006e0008549004e3afc02480590036034449f892f120e05645e78945012a178c3be877b10c61fa4381825b0985006e07e81910c960054155805901a224fc497890702b2245c5e7801b19aa051c07087f7101e2f0c606829100f20ee4242805f0815006e48b80d1119e38fc00d8d95001a) (q (ReplayFast.packedGroup 6 0x2aac315884d109620644dd89dd184a041c018802f11122f3c0ac89071caa2dc42708ab0806300040158357014a022c15788f50f5e0e5c397402f8002210c2b780a1001f0004421856f046e19541d584d709a200bc137826d037210040c8800f08460e22017c001108615bc1d584d70c4e108c6d5838907961bc470d842d006500b65b180ca80230304380400b80020044467800703663144052808b00163ddc36b884d13ba00e4017802c801724bc00081b30022022c7bb86d7109a2774052800b119e3094016c02b103227744dd893f1272056445c8f65120e176c0838cc1098e3bfc312400b800206cc00880070532017c005884d00623ddc03140118002233c0d980111eee1b5c42689bb13ba00b449c892f006e23d44bb8906806f00046d580850366151c4d682cd05d61a840ef8d2a805f000427e88431a5e11545c6402d800206cc46780111eee1b5c03b884c802300046d58085036608dc32a802f019e00b401b80111112014449388fb124a2aac426884b1376277460f804e80a3014402c82cc80a30144039408580022d443784073892e1a8436240518cd201645a74037800213e4421849d0756097a016c001005e06cc6d5802d088213d404e8033092e00dc497805100b3218c4fa84e680a3049c16640378d420162018c0010037022c628400781a2001c00d803702c6006c0188085000e0264051809f0db62dbc425896500020bac319805100e631b44de81811d8a286473d898902aa025c353834f0252211c0c3846d050d027e04c8a6d0535021604f801b010a001a051c00100361c8c003409f8002001c00d80310c66014401b8c49004a01bc2b984d707521b6c42689dd013e05ec6a48b411771027e06c8e8d06d2144c10e84eb024637ba04cc01b000e02560008633048902160b180378c66014404281db006d020642180008037006c040407191a218c446c401b80020264038883d0062001c162863f046e025400d809f0162259c0778016813f000439280070c7e0b140188d730151025600080070c7e0b1404c8071107a00c405786db16de213417589dd00ca0b3404f854101661c9412180950c0e005c05140af800208dc003863f058a0264038883d0062036c04f86db16de213417589dd059a02bc059ce530c6223aa04fc001000e18fc162809900e220f401886d9109a277438082eb013e02be39280a984863c5430380170272028e7428908813f20f40ac8af88137000431f8727058a13f4283806d0ede08c410e85aa813329b40008071107a1c041758e5d000200c400b8071000e0b1431f82370386059c36d884d103224e447a8741128901f634f863f046e36e422486c517222eca029c0010c7e1712008c54d002101463ff8000806301f40288053000e18f404c866900e2023c36d884d13ba00c437f408f8002128428c822b05960054775841108ae023a04cc00100fa0144029800718da01c441e80610db621344ee8b23006300c40a2854d1ef500c602880070db6212c4b2809900a603fc01840618002128431e8519059600544e88e37037e0f3c0518061089501f6000800700a607cc0288099017201f404d809f01522222055c63d15f6009a054c83d1d8a22e449c88cf122e238c4a282410bba12b42138af081471a9c7038032813f0004250863d0a1602e42b381151912009c2d18049007a064c3538165046607dc2e0409b8002128431e850b1a521a7c57d8027001e37447b18ddf0b8d026601d8006812f11fc2d180d4810f142c2508d1518d21764099852880a3000400383ad000e014c36d884d13ba014441e8b6f05d6021a04ac7250272168c2914087800226943bb8f1480a31c94043869f1c7e014433480ad0dfd021e00087271475006e00d86da80a700040038053010e1b6c42689dd053619a463686db109a2774003867f0ab9021e029800703e6020636d884d13ba233c40a80718cfe001a029c001000e014c01d8071119e0eb436d884d125e24e445c8907024e2f3c7be40718002014c0038c97075a1b6c42689dd02b20b32032c5390001014e000800703e6022c22386db109a212c4ee882b12ca233c444891700a60204120897918ba24bc49c833d184a19fc166883d128a156c38085dd06da0b7439786610cc611944ae4053800e22e401dc2f1000100a60a48000803b38d4000401b909a277400d400781a20004014801d000e24fc46788e305e6014c45c8ec5048228944a285e30c5a241c1cd888905422a3c4978917067613dc03288f48053000400e8007007601c449f88cf11c6241c01488b91d8a28944a2808713fe2b0447a84d91111021e2f1824105e6213442580eb13ba1ecc41f89651a8a0b8c254892b057a055c719402991c60bcc483893f0b6609ec71f89450bc6021c5e789170db637b4426885310962dbc12389dd104e28bc61182bd0f0e20243c283c707b22aec089859d005211ac30c4087928a238c179814d11122b045b7884d10a6215c33489dd104e1cfc61189e7057a021c47a80950c5e14b40b84095866a34f2043c541029a167c32484ff094213b42e883d101e61cdc302407986f60002038c03b003a001c36d884d13ba0a6c33480679456000201dc001003a001c03381d70ace3b2401d86db109625941ca803080cf000400e8007119e238c4978053117217d41cd888880a70e54000404181be) (ReplayFast.packedGroup 6 0x16cc03a84ad122d00160018e69109a20644ee865315f2395c497855b12722be438080f1096e000c083802b0bf6010c3a680450a4a1f3400283e50739002e0168063001a002a02bc00f00c600b4005ce57001624e2009c0630006004c0168e57003a24e402b865315f2010c2a384f7125d015e006800a80872be436c8541109a190c268401380c6000c003823700aa02040218167005a395c009801d00ae2abc73f405795f21b642a0884d00be20644ee84f70bf6015a009c01b0682004c02c4037968e00da031c02d107900ae01584f08003350c0004061876a000202fc5e70001016e264800080b30814000405585ce0002029c1b10001010e021800080a33224000404f8e4e0002026cc6d0001011e1c68000808b00ac0b7404190ba000201fcd23000100e64da8000806f1d7c000403580de0002018c277000100a6139800080470c64000401f8636000200dc311000100660c08000802b05d4000400f858a0002006c2b30001000e01480d10002007405280030172003c49c88f5120e18c4006400f8002000c05c801d014a008c00086550942146400a84110716006c23880b9003e00642a68c171376213401840038002007416580a5000624e449788f50a8e18c44f0800d05d6320448340038002007400f80a5018a003c4838735000618da007c001003a007c06280a5001e241c02e800c806700d447e400f80020b2c00740318d1a016c46c401f8002001c1888f8b003d00be4dd89dd0119007e00080071da60b1c188808b0486007c044810b147a21344dd802e803f00040038311058e3b4c0458907003e00b441e8d8502d500b637b8006803f0004003808b014a3b4c0168f770c52030400f8001046e07542248e00805f056c00e402d803a008e0068906803b3354003401991fe18ac47e400b80022d9c6ab8aae800f001c00580190e69006e000863f1c4e01845b1808e8017007400c800b000e0a6400d8c5100021c9411b863f01160a344aa82431bfe127c2298f6d0d4e049435e401b800e00646288019003a002c04a801b01a2001c14c80230a3e00b441e801f803e24e2016c001046e18fc03e8b6300d204ec0cf80bf0d523eaa011c0010032007400580950036034411b863f0e4e014c01186c50d4e000441e802d1272251447a812d0ff215bc1c586d4805b000409a806d1bfe1bb457f811f020a04b42b94023800201b401186ed094604ec742819e80470004228844f0da9006e00080190036001a010c6a5092a1b1200ec00700323144000800b012a022c00e867f1272046c00fc94511ea3d943fc401d8136017a00cc00b000e0a64384400f8c7e0702005c0070016003c39a401185320072007c00b000e02ec00080190022003c0038299014a11c400e8f77127e1b5c4258a2f10a6209c3ea85b3122e24e447a8bcf120e0f0c77385db14e2269c10781c480330004003800b001e230405d40118002001c005800f017202ea007c0d1000e0a6400c8001001e002c003839500223ddc07488e3055a02d4440401180021b5c42689dd002224bc70b8a3e801f001c14c800f0033006400e805c8033002c36b884d13ba233c471815913cd004605d8006801f00040058007072a02ec00080c5147e3ddc17586d7109a2774008400b81a2001c0078c510002002c00781b30046022c49f88cf1172245c49c88f5048209f2005c00f000e3144000800f0046002c39280070532022c146895504860c846ff8569093e1af42c685a306aa085c5b1893f119e22e448b88f5179e3adc4a2400f800206cc11b80230016001c049800f003224fc4678917127218ac00f8671120d007e0008889127e06cc49c862b095a176c28e85b30532172c42488430a1610cc47a83c3003e17343b58afd1ed220a41c785990492091c3eb87cb0e5a2bac3f180a7091e0fc200fc001127e0f0c44481b3127218ac25682370b660a6434a8e6716c6251434b8699003e1f443fb8a7d0b2a2baa00fc3c30c56176c40c87df0bf6007c123816700fe0a0c0dc40198002003c0d9800b046e024c011808b051a04c449f893911ea00cc483400f800206cc00582370126008c49f89171272003c00c8f650511006600080070532002c51d80190002002c11b81b30126008428e802f000e0a64016400f800218ac2ed8007053200c411b8725019a14742b385cb001e210c07a85bf11ea0f0c01b88171042184c34a8e6708ae113402084d6806f001c14c862b1bce263c1c5816709ae06e406f81950eca144a016c001127e24e431582890dae0e2c426802d009900be010802e8063000411b8141048603d42b48dfe8047002c0038299004631440008503028225541218031024a0d546ff849f01ca311a018c0010e96090a011c001036608dc0058725000e0a640118093019a01546d5818d127e24e44838f6511ea176c2fc881f138600c425380338a9a299a018c0011b56021461680910046008401885410ad207445e340318002008411b80f5005e10842898045008e34ac1b089d4805f3cd4000400b800200bc00581b30062022c7bb86d7109a214c40c89dd104e23d449f88cf125e22e448b89390786309412085db0c2e327c08383970312119a018cc51000d00be000802f001606cc49f892f122e24e42ed80e1095a2aac21a803e805f24bc00081b304f6002c0038299127e24e446789170bb6))) (q (q (ReplayFast.packedGroup 4 0x214c413884d105627740028003005a24fc444894511c6178c6a6800d1172397c660803700721a5c4d88b4b08c60f1422f865e80731d544ae82bd15f22dbc2af8714806f04ac19c860b006e0d6a006c02f0db221340168945127e178c0038cd50a9a129c0068040806f0bac0258000806b00ac003402f800a001c483802b8032192c03382f51432005e01a803e80270014005c039000d0016068802d005600b441e8013000a000c31f801d005e00dc00b803d0dae21344258b67103227744158965145e0b3403285530aa2194c47183051272222445c8917001629f4041403d8c7e13dc677805100c201240c98afb033a05cc0de8c2d1ba21ad435b85ce806f000c003803b0ca639a457c884d0a8227740138701002a064c175803103a600d401e402f803a00b441e86d7109a27745a7892e802700bc0038357120e004c66a402f800a008601680070036000c31f80550102011c11b804f0042016c1a18725006e0772002c02d000a00ae00386d7109a2774166806b120d004e36b884d13ba153437f84a70a9a001c16d86d713c22bdc42681f1088600ba005c5530aa217ec083804502a605443bd84ad0a56198c488400580ae004c031802d0016395c25b80030ca639a457c884d109620644ee870101e224e478081070bf601140a9877b000a) (ReplayFast.packedGroup 3 0x194c01682d280170074002807b0a8e15040048001000a18a40018007088e00b4497850b0942009c0558d29002a064c352843103a6021c356829f002e0092004c021000303440058011001a000c00e80090026129c2a6801f0ca63814537884d0096277435d8000803f001431480790019004e002812f11fd002600e800d0032002c001800700a6002432980310096004c6548011120d004e00e8011015900260028629000e008c00f8008802300d4006400b8016003602e800581a200340088004801b004c00e86d9000a003442689bb120e153457c8c170cd2312a009c0350009003601780130db2215c39f88550ee2)) (q (ReplayFast.packedGroup 2 0x13433480190d0e00fc025802b120e34c400e400380020014004800b003a00b4001803b00e200cc008854d0025000e0018653015a0b4a005c007001e0024483801b003a00b441e8d31009600a2004c0050012002c0068071005a0044009c2ad05a50046002800310fe18c443a400d8016002400080030076) (ReplayFast.packedGroup 0 0x826034400380030002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h56 h58 h59 h63 h64 h84 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u120 := (R (R (R Z4164 u56 56) u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1103 70),Z1834,(R Z2567 u58 58)⟩,⟨⟨Z484,Z4026,Z484,Z484⟩,(R Z1344 u59 59),(R u71 Z2004 71),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z677 70),Z4118,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1493,Z2255,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u84 Z886 84),Z1661,Z2371,Z3489⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3784,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),Z1880,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z522 u67 67),Z4061,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1381,(R u120 Z2054 120),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z729 71),Z4138,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,Z2271,(R u120 Z3308 120)⟩,⟨Z942,Z1720,Z2410,Z3569⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3837,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2681⟩,⟨⟨Z577,Z4080,Z577,Z577⟩,(R u84 Z1410 84),(R (R Z2138 u44 44) u58 58),(R u120 Z2906 120)⟩,⟨⟨Z784,Z4159,Z784,Z784⟩,Z1561,Z2329,Z3341⟩,⟨(R u84 Z1002 84),Z1752,Z2469,Z3615⟩⟩,⟨⟨⟨Z450,Z3875,Z450,Z450⟩,(R Z1291 u58 58),(R u7 Z1968 7),(R Z2722 u61 61)⟩,⟨⟨(R Z630 u69 69),Z4100,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1439,(R (R Z2193 u44 44) u59 59),Z3097⟩,⟨(R u65 Z824 65),Z1616,Z2348,Z3412⟩,⟨(R Z1056 u69 69),(R Z1795 u67 67),(R u57 Z2497 57),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),Z1846,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z496 u3 3),(R (R Z4031 u63 63) u127 127),(R Z496 u3 3),(R Z496 u3 3)⟩,Z1353,Z2016,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z688 7),Z4123,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1499,Z2259,(R (R Z3184 u58 58) u64 64)⟩,⟨Z913,(R (R Z1687 u105 105) u113 113),Z2380,Z3501⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3791,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u120 Z1193 120),Z1892,Z2647⟩,⟨⟨(R Z550 u44 44),Z4065,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1388,(R u57 Z2072 57),Z2845⟩,⟨⟨Z739,Z4142,Z739,Z739⟩,Z1525,Z2276,Z3317⟩,⟨(R u84 Z980 84),Z1727,Z2419,Z3575⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3854,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1235 57),(R u70 Z1935 70),(R u120 Z2685 120)⟩,⟨⟨Z590,Z4085,Z590,Z590⟩,Z1414,Z2154,(R u120 Z2910 120)⟩,⟨⟨(R Z790 u72 72),(R (R Z4166 u63 63) u127 127),(R Z790 u72 72),(R Z790 u72 72)⟩,Z1566,Z2333,Z3372⟩,⟨Z1019,Z1763,Z2473,Z3621⟩⟩,⟨⟨⟨Z459,Z3879,Z459,Z459⟩,(R Z1295 u58 58),(R u7 Z1977 7),Z2753⟩,⟨⟨(R u6 Z647 6),Z4104,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1475 u89 89),Z2205,(R (R Z3102 u122 122) u123 123)⟩,⟨Z850,Z1629,Z2357,Z3424⟩,⟨(R u6 Z1069 6),Z1803,(R u57 Z2505 57),Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z3760,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,(R u7 Z1130 7),Z1851,Z2597⟩,⟨⟨Z506,Z4051,Z506,Z506⟩,(R (R Z1371 u89 89) u123 123),Z2038,Z2797⟩,⟨⟨(R u7 Z703 7),Z4127,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1508,Z2263,(R Z3210 u122 122)⟩,⟨(R u84 Z926 84),Z1699,Z2384,Z3545⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3820,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u84 Z1200 84),(R Z1904 u69 69),Z2661⟩,⟨⟨Z554,Z4071,Z554,Z554⟩,Z1402,(R u57 Z2080 57),(R u120 Z2889 120)⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,Z1535,Z2294,Z3321⟩,⟨(R u84 Z985 84),Z1736,(R Z2434 u127 127),Z3589⟩⟩,⟨⟨⟨Z431,Z3861,Z431,Z431⟩,Z1272,(R u70 Z1946 70),(R u120 Z2690 120)⟩,⟨⟨(R Z602 u5 5),Z4090,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u84 Z1418 84),(R (R Z2164 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨(R u1 Z798 1),(R Z1583 u127 127),Z2337,Z3378⟩,⟨Z1031,Z1777,Z2483,Z3653⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4018,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1991 71),Z2761⟩,⟨⟨(R u6 Z653 6),Z4108,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1484,(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨(R (R Z868 u2 2) u20 20),Z1636,Z2361,Z3437⟩,⟨(R u6 Z1077 6),(R Z1824 u44 44),Z2547,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3776,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1146 71),Z1869,(R Z2620 u59 59)⟩,⟨⟨Z513,Z4056,Z513,Z513⟩,Z1375,(R u120 Z2045 120),Z2819⟩,⟨⟨(R u71 Z720 71),Z4132,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2267,(R u120 Z3304 120)⟩,⟨(R u84 Z933 84),Z1707,Z2393,Z3563⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3825,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1220 57),(R u6 Z1914 6),(R u84 Z2677 84)⟩,⟨⟨Z570,(R (R Z4076 u63 63) u127 127),Z570,Z570⟩,(R u84 Z1406 84),Z2122,(R u120 Z2897 120)⟩,⟨⟨Z775,(R (R Z4152 u63 63) u127 127),Z775,Z775⟩,Z1540,(R Z2301 u61 61),Z3333⟩,⟨(R u84 Z998 84),Z1746,(R (R Z2460 u44 44) u64 64),Z3602⟩⟩,⟨⟨⟨Z440,Z3866,Z440,Z440⟩,Z1280,(R u70 Z1951 70),Z2700⟩,⟨⟨Z613,Z4095,Z613,Z613⟩,Z1424,(R Z2169 u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u1 Z806 1),(R Z1609 u64 64),Z2342,Z3385⟩,⟨Z1043,Z1784,Z2487,Z3661⟩⟩,⟨⟨⟨Z474,Z4022,Z474,Z474⟩,(R Z1321 u122 122),(R u71 Z1999 71),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z670 70),Z4114,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2251,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z876,Z1640,Z2366,Z3446⟩,⟨(R u70 Z1095 70),Z1828,(R Z2562 u58 58),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,Z1836,Z2586⟩,⟨⟨Z490,Z4027,Z490,Z490⟩,(R Z1345 u59 59),Z2005,Z2784⟩,⟨⟨(R u70 Z679 70),Z4120,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1494,Z2256,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z889,(R u65 Z1670 65),Z2372,Z3491⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3786,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),Z1883,(R Z2643 u113 113)⟩,⟨⟨(R Z526 u67 67),(R (R Z4062 u63 63) u127 127),(R Z526 u67 67),(R Z526 u67 67)⟩,Z1382,(R Z2059 u72 72),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z730 71),(R (R Z4139 u63 63) u127 127),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1520,Z2273,Z3309⟩,⟨(R Z950 u67 67),Z1721,Z2412,Z3570⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3839,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1231 57),(R u6 Z1924 6),(R u84 Z2682 84)⟩,⟨⟨Z578,Z4082,Z578,Z578⟩,Z1411,(R (R Z2140 u44 44) u58 58),(R u120 Z2907 120)⟩,⟨⟨(R Z786 u72 72),Z4160,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1562,Z2330,Z3351⟩,⟨(R u84 Z1003 84),Z1754,Z2470,Z3616⟩⟩,⟨⟨⟨Z451,Z3876,Z451,Z451⟩,(R Z1292 u58 58),(R u7 Z1971 7),(R Z2725 u61 61)⟩,⟨⟨Z633,(R (R Z4101 u63 63) u127 127),Z633,Z633⟩,(R Z1450 u61 61),(R (R Z2194 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u65 Z830 65),Z1619,Z2351,Z3415⟩,⟨Z1057,(R Z1798 u67 67),(R u57 Z2499 57),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1124 7),Z1848,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z501,Z4048,Z501,Z501⟩,Z1354,Z2022,(R u120 Z2793 120)⟩,⟨⟨(R u7 Z691 7),Z4124,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1500,Z2260,(R u125 Z3187 125)⟩,⟨Z916,Z1693,Z2381,Z3517⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3803,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u84 Z1194 84),(R Z1900 u69 69),Z2649⟩,⟨⟨(R Z551 u44 44),Z4066,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1391,(R u57 Z2074 57),(R Z2858 u127 127)⟩,⟨⟨Z745,Z4144,Z745,Z745⟩,Z1526,Z2281,Z3318⟩,⟨(R u84 Z981 84),Z1730,Z2421,Z3578⟩⟩,⟨⟨⟨Z421,Z3858,Z421,Z421⟩,Z1269,(R u70 Z1938 70),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,(R u84 Z1415 84),Z2156,(R u120 Z2911 120)⟩,⟨⟨(R Z791 u72 72),(R (R Z4167 u63 63) u127 127),(R Z791 u72 72),(R Z791 u72 72)⟩,Z1571,Z2334,Z3373⟩,⟨Z1022,Z1773,Z2476,Z3627⟩⟩,⟨⟨⟨Z460,Z3881,Z460,Z460⟩,Z1306,(R u7 Z1978 7),Z2758⟩,⟨⟨(R u6 Z648 6),Z4105,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,Z2214,(R Z3103 u123 123)⟩,⟨Z854,Z1630,Z2358,Z3427⟩,⟨(R u6 Z1073 6),Z1809,(R u57 Z2506 57),Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z3762,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R u71 Z1139 71),Z1860,(R Z2615 u59 59)⟩,⟨⟨Z507,Z4052,Z507,Z507⟩,(R (R Z1372 u89 89) u123 123),Z2039,Z2804⟩,⟨⟨(R u7 Z704 7),Z4129,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1509,Z2264,(R u120 Z3301 120)⟩,⟨(R u84 Z928 84),Z1701,Z2386,Z3546⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3821,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u120 (R u84 Z1202 84) 120),Z1905,(R u120 Z2674 120)⟩,⟨⟨Z557,Z4072,Z557,Z557⟩,(R u84 Z1403 84),(R u57 Z2081 57),(R u120 Z2893 120)⟩,⟨⟨Z769,Z4148,Z769,Z769⟩,Z1536,(R Z2297 u61 61),Z3323⟩,⟨(R u84 Z988 84),(R Z1741 u66 66),Z2435,Z3591⟩⟩,⟨⟨⟨Z433,Z3862,Z433,Z433⟩,Z1274,(R u70 Z1947 70),(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨Z609,Z4091,Z609,Z609⟩,(R u84 Z1419 84),(R (R Z2166 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u1 Z800 1),(R Z1584 u127 127),Z2339,Z3380⟩,⟨Z1035,Z1778,Z2484,Z3654⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4019,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1993 71),Z2762⟩,⟨⟨(R u70 Z661 70),Z4111,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1485,(R Z2221 u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u84 Z872 84),Z1637,Z2362,Z3439⟩,⟨(R u70 Z1086 70),(R Z1825 u44 44),Z2548,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3778,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1148 71),(R Z1874 u5 5),Z2627⟩,⟨⟨Z516,Z4057,Z516,Z516⟩,Z1376,Z2048,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R u71 Z721 71),Z4133,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2268,(R u120 Z3305 120)⟩,⟨Z935,Z1710,Z2395,Z3564⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3830,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1223 57),(R u6 Z1918 6),(R u120 Z2678 120)⟩,⟨⟨Z574,Z4077,Z574,Z574⟩,Z1407,Z2124,(R u120 Z2899 120)⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,Z1545,(R Z2302 u61 61),Z3335⟩,⟨(R u84 Z999 84),Z1748,(R (R Z2461 u44 44) u64 64),Z3606⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3868,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1281,Z1952,Z2706⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,Z1428,Z2170,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z811 1),(R Z1610 u64 64),Z2343,Z3386⟩,⟨(R Z1051 u69 69),Z1786,(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨Z478,Z4023,Z478,Z478⟩,Z1322,(R u71 Z2000 71),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z673 70),Z4115,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2252,(R (R u125 Z3155 125) u127 127)⟩,⟨Z880,(R u1 Z1644 1),Z2367,Z3479⟩,⟨(R u70 Z1097 70),Z1829,(R Z2563 u58 58),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3746,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1113 7),Z1838,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z493,Z4029,Z493,Z493⟩,(R Z1346 u59 59),Z2011,(R u120 Z2790 120)⟩,⟨⟨Z682,Z4121,Z682,Z682⟩,Z1496,Z2257,(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z896 u66 66),(R u65 Z1673 65),Z2374,Z3495⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3787,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1163,Z1886,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z527,Z4063,Z527,Z527⟩,Z1385,(R u57 Z2067 57),(R u120 Z2838 120)⟩,⟨⟨(R u71 Z732 71),Z4140,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,Z2274,(R u120 Z3310 120)⟩,⟨(R u84 Z978 84),Z1722,Z2413,Z3572⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3840,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1232 57),(R u6 Z1925 6),(R u84 Z2683 84)⟩,⟨⟨Z579,Z4083,Z579,Z579⟩,(R u84 Z1412 84),(R (R Z2141 u44 44) u58 58),(R u120 Z2908 120)⟩,⟨⟨(R Z787 u72 72),(R (R Z4161 u63 63) u127 127),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1563,Z2331,Z3352⟩,⟨Z1004,Z1758,Z2471,Z3619⟩⟩,⟨⟨⟨Z454,Z3877,Z454,Z454⟩,(R Z1293 u58 58),(R u7 Z1974 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z638 6),Z4102,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1451 u61 61),(R (R Z2195 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨(R (R Z840 u89 89) u113 113),Z1625,Z2353,Z3417⟩,⟨(R u6 Z1063 6),Z1799,(R u57 Z2502 57),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1127 7),Z1849,(R Z2593 u122 122)⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,Z1365,(R (R Z2034 u8 8) u56 56),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z694 7),Z4125,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1502,Z2261,(R u125 Z3193 125)⟩,⟨(R (R Z919 u3 3) u20 20),Z1695,Z2382,Z3522⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3806,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u120 (R u84 Z1196 84) 120),(R Z1901 u69 69),Z2650⟩,⟨⟨(R Z552 u44 44),Z4069,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1394,(R u57 Z2076 57),(R u120 Z2887 120)⟩,⟨⟨Z749,Z4145,Z749,Z749⟩,Z1528,Z2283,Z3319⟩,⟨(R u84 Z982 84),Z1731,(R Z2432 u127 127),Z3579⟩⟩,⟨⟨⟨Z424,Z3859,Z424,Z424⟩,Z1270,(R u70 Z1941 70),(R u84 Z2688 84)⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,(R u84 Z1416 84),Z2158,(R u57 Z2926 57)⟩,⟨Z792,Z1572,Z2335,Z3375⟩,⟨(R Z1025 u5 5),Z1774,Z2479,Z3635⟩⟩,⟨⟨⟨Z463,Z4016,Z463,Z463⟩,Z1307,Z1979,Z2759⟩,⟨⟨(R u6 Z650 6),Z4106,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,(R (R Z2217 u105 105) u123 123),(R Z3104 u122 122)⟩,⟨Z863,Z1634,Z2359,Z3432⟩,⟨(R u6 Z1074 6),(R Z1820 u44 44),Z2541,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u84 Z187 84),Z3763,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1142 71),Z1863,(R Z2616 u59 59)⟩,⟨⟨Z510,Z4053,Z510,Z510⟩,(R Z1373 u123 123),(R u120 Z2040 120),Z2806⟩,⟨⟨(R u71 Z714 71),Z4130,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,Z2265,Z3302⟩,⟨(R u84 Z929 84),Z1704,Z2387,Z3547⟩⟩,⟨⟨⟨Z368,Z3823,Z368,Z368⟩,(R u120 Z1204 120),(R u6 Z1909 6),Z2675⟩,⟨⟨Z560,Z4074,Z560,Z560⟩,Z1404,(R u57 Z2083 57),(R u120 Z2894 120)⟩,⟨⟨Z771,Z4150,Z771,Z771⟩,Z1537,(R Z2299 u61 61),Z3328⟩,⟨(R u84 Z990 84),(R Z1742 u66 66),(R (R Z2456 u44 44) u64 64),Z3593⟩⟩,⟨⟨⟨Z434,Z3863,Z434,Z434⟩,Z1275,(R u70 Z1949 70),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z610,Z4092,Z610,Z610⟩,Z1420,(R (R Z2167 u105 105) u122 122),Z3052⟩,⟨(R u1 Z802 1),(R Z1586 u127 127),Z2340,Z3382⟩,⟨Z1039,Z1780,Z2485,Z3656⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4020,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1994 71),Z2770⟩,⟨⟨(R u70 Z664 70),(R (R Z4112 u63 63) u127 127),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3148 121) 125)⟩,⟨(R u84 Z873 84),Z1638,Z2363,Z3441⟩,⟨(R u70 Z1089 70),Z1826,Z2551,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3780,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1152 71),(R Z1876 u5 5),Z2639⟩,⟨⟨Z519,Z4058,Z519,Z519⟩,Z1378,(R u120 Z2049 120),(R (R Z2831 u56 56) u63 63)⟩,⟨⟨(R u71 Z723 71),Z4135,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,Z2269,Z3306⟩,⟨Z937,(R Z1715 u2 2),(R Z2406 u63 63),Z3566⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3833,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1225 57),(R u6 Z1920 6),(R u120 Z2679 120)⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,Z1408,Z2126,(R u120 Z2900 120)⟩,⟨⟨Z778,Z4156,Z778,Z778⟩,Z1546,(R u125 Z2305 125),Z3337⟩,⟨(R u84 Z1000 84),Z1749,Z2463,Z3613⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3873,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1283,(R u7 Z1965 7),Z2707⟩,⟨⟨Z619,Z4097,Z619,Z619⟩,Z1430,Z2185,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z814,(R Z1612 u64 64),Z2345,Z3388⟩,⟨(R Z1053 u69 69),Z1789,(R u57 Z2493 57),Z3677⟩⟩,⟨⟨⟨Z480,Z4024,Z480,Z480⟩,Z1330,(R u71 Z2002 71),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z674 70),Z4116,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2253,Z3158⟩,⟨(R u84 Z882 84),(R u1 Z1647 1),Z2368,Z3486⟩,⟨(R u70 Z1100 70),Z1830,(R Z2565 u58 58),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3749,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1116 7),Z1839,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z495 u3 3),Z4030,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1347 u59 59),Z2013,(R u120 Z2791 120)⟩,⟨⟨Z686,(R (R Z4122 u63 63) u127 127),Z686,Z686⟩,Z1497,Z2258,(R (R Z3183 u58 58) u61 61)⟩,⟨Z898,(R u65 Z1679 65),Z2377,Z3498⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3789,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R (R Z1186 u8 8) u20 20) u56 56),Z1890,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z535,Z4064,Z535,Z535⟩,Z1387,(R u57 Z2070 57),(R u120 Z2839 120)⟩,⟨⟨Z735,Z4141,Z735,Z735⟩,Z1523,Z2275,(R Z3313 u127 127)⟩,⟨(R u84 Z979 84),Z1724,Z2415,Z3574⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3841,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),Z1926,(R u120 Z2684 120)⟩,⟨⟨Z580,Z4084,Z580,Z580⟩,Z1413,(R (R Z2143 u44 44) u58 58),(R u120 Z2909 120)⟩,⟨⟨(R Z789 u72 72),Z4165,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1565,Z2332,Z3353⟩,⟨Z1013,Z1760,Z2472,Z3620⟩⟩,⟨⟨⟨Z457,Z3878,Z457,Z457⟩,(R Z1294 u58 58),(R u7 Z1976 7),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z642 6),Z4103,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1453 u61 61),Z2203,(R (R Z3101 u122 122) u123 123)⟩,⟨Z845,Z1627,Z2356,Z3420⟩,⟨(R u6 Z1067 6),Z1800,(R u57 Z2503 57),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3759,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1129 7),Z1850,Z2594⟩,⟨⟨Z504,Z4050,Z504,Z504⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2035 u8 8) u56 56),Z2796⟩,⟨⟨(R u7 Z700 7),Z4126,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1505,Z2262,(R u125 Z3194 125)⟩,⟨(R u84 Z925 84),Z1696,Z2383,Z3524⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3817,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u120 Z1198 120),(R Z1902 u69 69),Z2655⟩,⟨⟨(R Z553 u44 44),Z4070,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1396 u20 20),(R u57 Z2078 57),(R u120 Z2888 120)⟩,⟨⟨Z755,(R (R Z4146 u63 63) u127 127),Z755,Z755⟩,Z1534,Z2289,Z3320⟩,⟨(R u84 Z984 84),Z1733,(R Z2433 u127 127),Z3582⟩⟩,⟨⟨⟨Z425,Z3860,Z425,Z425⟩,Z1271,(R u70 Z1944 70),(R u84 Z2689 84)⟩,⟨⟨(R Z601 u5 5),(R (R Z4089 u63 63) u127 127),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,Z2161,(R u57 Z2927 57)⟩,⟨(R u1 Z795 1),(R Z1582 u127 127),Z2336,Z3376⟩,⟨(R Z1027 u5 5),Z1775,Z2482,Z3641⟩⟩,⟨⟨⟨Z466,Z4017,Z466,Z466⟩,Z1312,(R u71 Z1988 71),Z2760⟩,⟨⟨(R u6 Z651 6),Z4107,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1483,(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨(R (R Z866 u2 2) u20 20),Z1635,Z2360,Z3434⟩,⟨(R u6 Z1076 6),(R Z1823 u44 44),Z2545,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3775,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1144 71),Z1866,(R Z2618 u59 59)⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,(R (R Z1374 u89 89) u123 123),(R u120 Z2043 120),Z2818⟩,⟨⟨(R u71 Z717 71),(R (R Z4131 u63 63) u127 127),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1511,Z2266,Z3303⟩,⟨(R u84 Z931 84),Z1705,Z2389,Z3550⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3824,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u120 (R u84 Z1207 84) 120),(R u6 Z1912 6),Z2676⟩,⟨⟨Z566,Z4075,Z566,Z566⟩,Z1405,Z2117,(R u120 Z2895 120)⟩,⟨⟨Z772,Z4151,Z772,Z772⟩,Z1539,(R Z2300 u61 61),Z3331⟩,⟨(R u84 Z994 84),(R Z1744 u66 66),(R (R Z2458 u44 44) u64 64),Z3596⟩⟩,⟨⟨⟨Z437,Z3864,Z437,Z437⟩,Z1277,(R u70 Z1950 70),(R u84 Z2693 84)⟩,⟨⟨Z612,Z4094,Z612,Z612⟩,(R u84 Z1421 84),(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z804 1),Z1587,Z2341,Z3384⟩,⟨Z1041,Z1783,Z2486,Z3658⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4021,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1997 71),Z2771⟩,⟨⟨(R u70 Z668 70),Z4113,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2250,(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u84 Z875 84),Z1639,Z2365,Z3445⟩,⟨(R u70 Z1093 70),Z1827,Z2557,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3782,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),Z1879,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z521 u67 67),Z4060,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1379,(R u120 Z2051 120),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z726 71),Z4137,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1518,Z2270,(R u120 Z3307 120)⟩,⟨Z939,(R Z1716 u2 2),Z2409,Z3568⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3835,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1226 57),(R u6 Z1921 6),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨Z576,Z4079,Z576,Z576⟩,(R u84 Z1409 84),Z2135,(R u120 Z2901 120)⟩,⟨⟨Z781,(R (R Z4157 u63 63) u127 127),Z781,Z781⟩,(R Z1558 u63 63),(R Z2324 u105 105),Z3339⟩,⟨(R u84 Z1001 84),Z1751,Z2468,Z3614⟩⟩,⟨⟨⟨Z448,Z3874,Z448,Z448⟩,Z1286,(R u7 Z1967 7),(R Z2721 u61 61)⟩,⟨⟨(R Z627 u69 69),Z4099,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1434,(R (R Z2191 u44 44) u59 59),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨(R u65 Z821 65),(R Z1613 u64 64),Z2346,Z3390⟩,⟨(R Z1054 u69 69),(R Z1794 u67 67),(R u57 Z2496 57),Z3682⟩⟩,⟨⟨⟨Z481,Z4025,Z481,Z481⟩,Z1336,(R u71 Z2003 71),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z676 70),Z4117,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1492,Z2254,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u84 Z884 84),(R u1 Z1649 1),Z2369,Z3488⟩,⟨(R u70 Z1102 70),Z1833,(R Z2566 u58 58),Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
