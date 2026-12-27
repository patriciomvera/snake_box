import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203907735783) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3228009) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 16107913306) (lf 69823216672815) (lf 69823216672815)) (lf 123709622509769)) (node (node (lf 647215) (lf 1711438235534458940) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 14630821978) (lf 58827831877675) (lf 58827831877675)) (lf 117111747322053) (lf 123709890928845)) (node (node (lf 84023517546408279781031942) (lf 3162391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849705) (lf 13422362641) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769480) (lf 123709890961569)) (node (node (lf 4093911069) (lf 3162431) (lf 4093911069) (lf 4093911069)) (node (lf 12416639157) (lf 128654940913716) (lf 12416639157) (lf 12416639157)) (lf 14966972615) (lf 128108474212521))) (node (node (node (lf 73733) (lf 9372026984762097385646) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 3359091) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866551) (lf 17047519358) (lf 140200551866551) (lf 140200551866551)) (lf 8265118743802991411352)) (node (node (lf 663569) (lf 14093889002892771967038) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 17046741118) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 31338296188951) (lf 3211553) (lf 31338296188951) (lf 31338296188951)) (node (lf 92484965266054652776169490) (lf 1966097) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129206509461699) (lf 15638241445)) (node (node (lf 1302559) (lf 3424585) (lf 1302559) (lf 1302559)) (node (lf 136901614182553) (lf 138550679928886) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353741) (lf 61030076801099))) (node (node (node (lf 1122313) (lf 1085497268139327664) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 3539325) (lf 127005338443943) (lf 127005338443943)) (lf 104466222612656) (lf 122060556427466)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 14227767303) (lf 15906250925) (lf 15906250925)) (lf 1646665) (lf 123710025162959)) (node (node (lf 119309428007061) (lf 3457321) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148056213) (lf 123155503644696) (lf 12148056213) (lf 12148056213)) (lf 7315497029) (lf 13208364209366475784230)) (node (node (lf 12819095707) (lf 3473749) (lf 12819095707) (lf 12819095707)) (node (lf 103366643761306) (lf 119860189937736) (lf 103366643761306) (lf 103366643761306)) (lf 51132995624981) (lf 68726792478797))) (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 10201636888) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624713411) (lf 53332555767837)) (node (node (lf 99516339658901) (lf 3326217) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 16643981319) (lf 11879702695) (lf 11879702695)) (lf 110514274869385) (lf 9371954918370892693662)) (node (node (lf 120407194837147) (lf 3408183) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954168982) (lf 15302197288) (lf 104465954168982) (lf 104465954168982)) (lf 5436465223) (lf 1621353597059530792)) (node (node (lf 15100813469) (lf 3342685) (lf 15100813469) (lf 15100813469)) (node (lf 103916399665325) (lf 136353669906516) (lf 103916399665325) (lf 103916399665325)) (lf 1540282755446358038) (lf 9298240007368016167084)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203907735727) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 3391851) (lf 95119098552483) (lf 95119098552483)) (node (lf 11732696719070564040734) (lf 15302656096) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 119311441666201)) (node (node (lf 1695889) (lf 16980484317) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 1867909) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7822338331541218279556) (lf 139103322218653)) (node (node (lf 100615985504407) (lf 3293463) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686381) (lf 14362001425) (lf 16174686381) (lf 16174686381)) (lf 58829979623499) (lf 8302034753247350751392)) (node (node (lf 6241624093) (lf 3547567) (lf 6241624093) (lf 6241624093)) (node (lf 12416639129) (lf 139650057355316) (lf 12416639129) (lf 12416639129)) (lf 1712209) (lf 136904835670185))) (node (node (node (lf 1122437) (lf 132507192074449) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 3506547) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200551833759) (lf 138553901154406) (lf 140200551833759) (lf 140200551833759)) (lf 1794139)) (node (node (lf 1712273) (lf 17114710206) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 10200743943) (lf 3020251173) (lf 3020251173)) (lf 118210990497987) (lf 69825364451415)) (node (node (lf 10330428896601853558792) (lf 3359011) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661834789) (lf 16912449553) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 130307497435301)) (node (node (lf 6375612447) (lf 3195211) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115755) (lf 117660227125306) (lf 34638576115755) (lf 34638576115755)) (lf 8855446076609906966672) (lf 13355938164705535475754))) (node (node (node (lf 79791760605864921497911300) (lf 203416228479026) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 3441023) (lf 127005875298467) (lf 127005875298467)) (lf 103366442483872) (lf 122060489179290)) (node (node (lf 29138736029715) (lf 3260675) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 14630469639) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 57729796874311) (lf 140202833862815)) (node (node (lf 7969822186296669536392) (lf 3244331) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638441930791) (lf 16107372568) (lf 34638441930791) (lf 34638441930791)) (lf 13758980293) (lf 130857454854342)) (node (node (lf 14966841503) (lf 3408215) (lf 14966841503) (lf 14966841503)) (node (lf 33539064504349) (lf 128656283091016) (lf 33539064504349) (lf 33539064504349)) (lf 1531270608053633044) (lf 139104396091627))) (node (node (node (lf 1679505) (lf 8590925880) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678565896) (lf 12080685108) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 42336097181763) (lf 68725718556701)) (node (node (lf 7822230220957683957892) (lf 3260685) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 17046683655) (lf 12819226795) (lf 12819226795)) (lf 128107668906183) (lf 12987084341976450695248)) (node (node (lf 102815008776339) (lf 3522871) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 136350717116456) (lf 1515577) (lf 1515577)) (lf 6375989323) (lf 128108608659657)) (node (node (lf 2617548835) (lf 3375457) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 123159664394326) (lf 12685058221) (lf 12685058221)) (lf 122610110881991) (lf 69826438324327)))) (node (node (node (node (lf 1204359) (lf 140203773485263) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3195245) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 136354475212896) (lf 17114325179) (lf 17114325179)) (lf 123709622493337)) (node (node (lf 1433759) (lf 2089087) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 15704563818) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172896167501956) (lf 9298167940976811278492)) (node (node (lf 118208171532435) (lf 3473689) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959857203) (lf 15033171985) (lf 3959857203) (lf 3959857203)) (lf 12175328513094859710530) (lf 1013430876934635680)) (node (node (lf 14832345243) (lf 3227973) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297241) (lf 117659958689846) (lf 136901614297241) (lf 136901614297241)) (lf 12396644407632502292496) (lf 9150634525732254580904))) (node (node (node (lf 73735) (lf 132507057856689) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 3187075) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819308721) (lf 138554169589866) (lf 12819308721) (lf 12819308721)) (lf 12765570287955625001034)) (node (node (lf 3422724115) (lf 140203706269886) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 12080021511) (lf 7315234853) (lf 7315234853)) (lf 127008023060679) (lf 69825364418639)) (node (node (lf 84122774184073) (lf 3227941) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638464533) (lf 92369177608216) (lf 31339638464533) (lf 31339638464533)) (lf 5436448843) (lf 61029942616163)) (node (node (lf 4228112407) (lf 3342667) (lf 4228112407) (lf 4228112407)) (node (lf 11584825526706189451290) (lf 126456320278586) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5704933443) (lf 130307900137643))) (node (node (node (lf 7379454313395251101828) (lf 2039989) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 3277185) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5570601027) (lf 53332555816989)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 1867783) (lf 7449485359) (lf 7449485359)) (lf 57729259970569) (lf 140202699612367)) (node (node (lf 32437539397651) (lf 3309875) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437260579666835947558) (lf 98967321215016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 53328528777241) (lf 3539287) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810925) (lf 139651399532616) (lf 68723570810925) (lf 68723570810925)) (lf 14564368581) (lf 130307900350669))) (node (node (node (lf 1679517) (lf 16711884985) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 12483338298) (lf 128104984289417) (lf 128104984289417)) (lf 11953832472922519257092) (lf 123709890977997)) (node (node (lf 47830433718291) (lf 3211535) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 11274616849) (lf 16040583343) (lf 16040583343)) (lf 114912455598217) (lf 12987084341976450596896)) (node (node (lf 837756402579759250) (lf 3277113) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772715033) (lf 102266661453876) (lf 31339772715033) (lf 31339772715033)) (lf 7449862223) (lf 132506789404841)) (node (node (lf 3422871587) (lf 3514795) (lf 3422871587) (lf 3422871587)) (node (lf 16980091037) (lf 16107880534) (lf 16980091037) (lf 16980091037)) (lf 122060287959238) (lf 69826438324271)))) (node (node (node (node (lf 1597587) (lf 9372026984762366017742) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3162479) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 15705342058) (lf 17114325167) (lf 17114325167)) (lf 123709622395033)) (node (node (lf 1187857) (lf 69826438225983) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 16644087928) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 53332690034775)) (node (node (lf 7895918115861830975622) (lf 3195163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405347) (lf 15435874321) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 12684861589) (lf 3227975) (lf 12684861589) (lf 12684861589)) (node (lf 101716973658265) (lf 126456051843126) (lf 101716973658265) (lf 101716973658265)) (lf 132505178595529) (lf 61030211084331))) (node (node (node (lf 1122439) (lf 1085498367919587504) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 3416479) (lf 96218610196643) (lf 96218610196643)) (node (lf 12685090977) (lf 17047617662) (lf 12685090977) (lf 12685090977)) (lf 122610379350219)) (node (node (lf 5570224147) (lf 70926889590881) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 12482723847) (lf 12684992683) (lf 12684992683)) (lf 127008023109831) (lf 123710025195735)) (node (node (lf 119307817394327) (lf 3309863) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464594523139899412) (lf 109961363914776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448837) (lf 13208364209916567371846)) (node (node (lf 10805829783) (lf 3342673) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 138550948364346) (lf 105015911211163) (lf 105015911211163)) (lf 5839151123) (lf 1071986469458493610))) (node (node (node (lf 237573) (lf 1876181) (lf 237573) (lf 237573)) (node (lf 31338833174565) (lf 139269) (lf 31338833174565) (lf 31338833174565)) (lf 6644359235) (lf 68725718605901)) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 15704342535) (lf 4228243495) (lf 4228243495)) (lf 12101532530700077023240) (lf 9371954918371161194702)) (node (node (lf 10404224882845128286226) (lf 3473717) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579116744491030) (lf 116559507521576) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906611405) (lf 66527500754985)) (node (node (lf 10805829785) (lf 3473755) (lf 10805829785) (lf 10805829785)) (node (lf 12685107381) (lf 15302557780) (lf 12685107381) (lf 12685107381)) (lf 52232641470535) (lf 132507057823917))) (node (node (node (lf 385041) (lf 70926889492541) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 14228168788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907571876035) (lf 139103053766869)) (node (node (lf 47832446984211) (lf 3326223) (lf 47832446984211) (lf 47832446984211)) (node (lf 97318524526761) (lf 12214255633) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769540) (lf 123710025212065)) (node (node (lf 2214830107) (lf 3506491) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 119858847760436) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 136905372803301)) (node (node (lf 11208532131) (lf 3457383) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148511) (lf 123159932829786) (lf 34638576148511) (lf 34638576148511)) (lf 122060220711062) (lf 132507192090855))))) (node (node (node (node (node (lf 286727) (lf 132507192058063) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 3260777) (lf 29139809902627) (lf 29139809902627)) (node (lf 69823216672799) (lf 136354072559706) (lf 69823216672799) (lf 69823216672799)) (lf 136904298930391)) (node (node (lf 9961593105864873607174) (lf 1711438235534327868) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026554915) (lf 15033171973) (lf 58827026554915) (lf 58827026554915)) (lf 125907840344261) (lf 139103322218709)) (node (node (lf 87421443301523) (lf 3211543) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686383) (lf 13422960712) (lf 16174686383) (lf 16174686383)) (lf 8560262142083443753096) (lf 123709890896033)) (node (node (lf 6241394717) (lf 3277119) (lf 6241394717) (lf 6241394717)) (node (lf 101717107974313) (lf 16107601972) (lf 101717107974313) (lf 101717107974313)) (lf 16040714439) (lf 136905372803273))) (node (node (node (lf 172037) (lf 9372022478413690945710) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 3391859) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 128658296356966) (lf 140200551866543) (lf 140200551866543)) (lf 9150593986187843240088)) (node (node (lf 1187977) (lf 1720444884026638398) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 139271) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98530627489893313900199942) (lf 69825498701903)) (node (node (lf 31338296188949) (lf 3244321) (lf 31338296188949) (lf 31338296188949)) (node (lf 1482805) (lf 1966225) (lf 1482805) (lf 1482805)) (lf 129207314800843) (lf 128108474179749)) (node (node (lf 2214846491) (lf 3457353) (lf 2214846491) (lf 2214846491)) (node (lf 9150418326558640242840) (lf 139650191573046) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 132506252353737) (lf 61030076801067))) (node (node (node (lf 40134926082057) (lf 811091) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 3359103) (lf 127005875314855) (lf 127005875314855)) (lf 104466222612640) (lf 999920078253801626)) (node (node (lf 10403111059) (lf 3195139) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 14228185172) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 140202833862871)) (node (node (lf 6789122479188201341064) (lf 3522857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 15302066200) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315628109) (lf 131407277777063)) (node (node (lf 14966579355) (lf 3490133) (lf 14966579355) (lf 14966579355)) (node (lf 104466155389082) (lf 123158724870216) (lf 104466155389082) (lf 104466155389082)) (lf 51132995510293) (lf 68726792478765))) (node (node (node (lf 9887797121271134814212) (lf 70926621024313) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582308) (lf 11274616837) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624729795) (lf 68725987057741)) (node (node (lf 117108525703317) (lf 3178765) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 16644104312) (lf 12819243183) (lf 12819243183)) (lf 119311039013063) (lf 9371950412022486253726)) (node (node (lf 102814874558611) (lf 3424567) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167352037526) (lf 126455112319016) (lf 101167352037526) (lf 101167352037526)) (lf 6376005711) (lf 1621361843598065704)) (node (node (lf 15100813465) (lf 3277151) (lf 15100813465) (lf 15100813465)) (node (lf 103916399665309) (lf 138552693194836) (lf 103916399665309) (lf 103916399665309)) (lf 1540278906820018198) (lf 9298226494919463764140)))) (node (node (node (node (lf 1204357) (lf 140203773485287) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 3441003) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325111) (lf 126458870415456) (lf 12819325111) (lf 12819325111)) (lf 136903762043033)) (node (node (lf 1302663) (lf 16980484285) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 15435874309) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412634141899923931268) (lf 9298167940976811344076)) (node (node (lf 118208171548823) (lf 3375385) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686377) (lf 14362484822) (lf 16174686377) (lf 16174686377)) (lf 58829979639883) (lf 1013431976714764448)) (node (node (lf 10805813403) (lf 3457347) (lf 10805813403) (lf 10805813403)) (node (lf 16711622839) (lf 102266795671606) (lf 16711622839) (lf 16711622839)) (lf 53331750412361) (lf 9150666052579048063176))) (node (node (node (lf 1220741) (lf 132507192074417) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 3539315) (lf 56628540153895) (lf 56628540153895)) (node (lf 9371806279240076607646) (lf 139653412798566) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 52233044189211)) (node (node (lf 1204243) (lf 17114579134) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 10201653272) (lf 7315234859) (lf 7315234859)) (lf 127007083520195) (lf 52232909938719)) (node (node (lf 10330428900450345598984) (lf 3506467) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661834773) (lf 16912621692) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 15369543845)) (node (node (lf 2080595991) (lf 3244363) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115739) (lf 119859250413626) (lf 34638576115739) (lf 34638576115739)) (lf 8855446076609906933904) (lf 13355938164705535279146))) (node (node (node (lf 110512261243017) (lf 2072825) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875364007) (lf 3473791) (lf 127005875364007) (lf 127005875364007)) (lf 1597507) (lf 1810525)) (node (node (lf 46730922074131) (lf 3293443) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 14630838362) (lf 1433647) (lf 1433647)) (lf 57729259986953) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3260715) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638441930775) (lf 136349643374616) (lf 34638441930775) (lf 34638441930775)) (lf 14832738507) (lf 130857454854310)) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 16107765832) (lf 68723570860085) (lf 68723570860085)) (lf 12544200348022960848916) (lf 132507057873101))) (node (node (node (lf 1417349) (lf 8121024568) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 12214255621) (lf 97318121824421) (lf 97318121824421)) (lf 46734143692867) (lf 105180088500219139439820828)) (node (node (lf 7822230220957885309060) (lf 3293453) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 17046757502) (lf 16040452267) (lf 16040452267)) (lf 119310502125705) (lf 12986944728738600452128)) (node (node (lf 120407194820755) (lf 3178809) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813353) (lf 138549740404776) (lf 31339772813353) (lf 31339772813353)) (lf 7449731147) (lf 128108608659625)) (node (node (lf 2885984291) (lf 3408225) (lf 2885984291) (lf 2885984291)) (node (lf 12685058205) (lf 15302574166) (lf 12685058205) (lf 12685058205)) (lf 122610110881943) (lf 61030076833871)))) (node (node (node (node (lf 1335431) (lf 140203773485231) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 3244397) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 138553498501216) (lf 12819292335) (lf 12819292335)) (lf 119311307448473)) (node (node (lf 1695903) (lf 70927023726687) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 1966085) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 9298154428528259072156)) (node (node (lf 118209782145171) (lf 3490073) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187619) (lf 15033573472) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 10805813397) (lf 3342661) (lf 10805813397) (lf 10805813397)) (node (lf 12416622761) (lf 119858981978166) (lf 12416622761) (lf 12416622761)) (lf 114912858317001) (lf 1925227))) (node (node (node (lf 188423) (lf 132507057660081) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 3219847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819308705) (lf 139653681234026) (lf 12819308705) (lf 12819308705)) (lf 12765570287955625000986)) (node (node (lf 5570207763) (lf 70927023841401) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 12080701492) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 69825364418591)) (node (node (lf 119307280507029) (lf 3309861) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608782372) (lf 98966247473176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5167996997) (lf 57731273482311)) (node (node (lf 6375596055) (lf 3457357) (lf 6375596055) (lf 6375596055)) (node (lf 11584834533905444192282) (lf 128655343566906) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5704933395) (lf 131407411765419))) (node (node (node (lf 237585) (lf 2072805) (lf 237585) (lf 237585)) (node (lf 8486322024707362447494) (lf 57349) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6644342851) (lf 51133398294605)) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 1867911) (lf 3154468903) (lf 3154468903)) (lf 12101532530700077023300) (lf 140202699612319)) (node (node (lf 50031738724379) (lf 3375413) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947542) (lf 100066832859176) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 10625473221738958618640) (lf 3359067) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570810909) (lf 117661971955796) (lf 68723570810909) (lf 68723570810909)) (lf 14832804037) (lf 130307900350637))) (node (node (node (lf 1679533) (lf 136904768684216) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 13422362629) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953868503918561476612) (lf 139103322218715)) (node (node (lf 30238650343447) (lf 3244303) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 11275477032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906181) (lf 12987084341976316379168)) (node (node (lf 981871590655615122) (lf 3359035) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136297) (lf 109963242962996) (lf 66524279136297) (lf 66524279136297)) (lf 14027448523) (lf 136904835915977)) (node (node (lf 3422904355) (lf 3359079) (lf 3422904355) (lf 3422904355)) (node (lf 9298010295745849426076) (lf 136353804124246) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122060287959190) (lf 69826438291535)))) (node (node (node (node (lf 1597603) (lf 9372026984762366017710) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 3285391) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 1966308) (lf 17114325151) (lf 17114325151)) (lf 136904298930329)) (node (node (lf 139273) (lf 1720445434923434078) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 16912449541) (lf 129205167055019) (lf 129205167055019)) (lf 56630151028807) (lf 69825498701915)) (node (node (lf 7896026205551422750854) (lf 3244315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405331) (lf 15436226662) (lf 3691405331) (lf 3691405331)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 14832345237) (lf 3342663) (lf 14832345237) (lf 14832345237)) (node (lf 12416524441) (lf 128655075131446) (lf 12416524441) (lf 12416524441)) (lf 132506252353743) (lf 59930565173323))) (node (node (node (lf 1237127) (lf 8892402629997261095088) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 3441021) (lf 100616656707747) (lf 100616656707747)) (node (lf 12685025441) (lf 138555109113976) (lf 12685025441) (lf 12685025441)) (lf 122610379350171)) (node (node (lf 3422773267) (lf 1729453183866994808) (lf 3422773267) (lf 3422773267)) (node (lf 15906218155) (lf 12483354682) (lf 15906218155) (lf 15906218155)) (lf 7896134315035445444742) (lf 123710025195727)) (node (node (lf 88520954912905) (lf 3375401) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608667668) (lf 116558433779736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241787981) (lf 13208364209916567371814)) (node (node (lf 12819112095) (lf 3375445) (lf 12819112095) (lf 12819112095)) (node (lf 104466222637226) (lf 139650460008506) (lf 104466222637226) (lf 104466222637226)) (lf 6107586627) (lf 129758144315562))) (node (node (node (lf 368645) (lf 1876149) (lf 368645) (lf 368645)) (node (lf 57727112241189) (lf 1187845) (lf 57727112241189) (lf 57727112241189)) (lf 6644392003) (lf 68725718605853)) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 15704580202) (lf 7449468967) (lf 7449468967)) (lf 114912455614661) (lf 8265145767599913156766)) (node (node (lf 10404368998033204142098) (lf 3506485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107859607) (lf 117659019165736) (lf 101717107859607) (lf 101717107859607)) (lf 8707854109071898132676) (lf 57731273269289)) (node (node (lf 123705863954585) (lf 3490139) (lf 123705863954585) (lf 123705863954585)) (node (lf 12685107373) (lf 126458065109076) (lf 12685107373) (lf 12685107373)) (lf 52232641470487) (lf 139104396091597))) (node (node (node (lf 647185) (lf 70926889361469) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 14362001413) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747289283) (lf 121510733455517)) (node (node (lf 47832447049751) (lf 3178773) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702701) (lf 12215001142) (lf 11879702701) (lf 11879702701)) (lf 7969930299079227113608) (lf 123710025179297)) (node (node (lf 1946378261) (lf 3522875) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119897) (lf 123157382692916) (lf 66524279119897) (lf 66524279119897)) (lf 13893198023) (lf 132506789388489)) (node (node (lf 11476967587) (lf 3506535) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 15302606938) (lf 69823216705591) (lf 69823216705591)) (lf 123709622509781) (lf 140203907735787))))) (node (node (node (node (node (lf 286739) (lf 132507192058031) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 3309929) (lf 29140078370853) (lf 29140078370853)) (node (lf 11732412989545260630046) (lf 138553095848026) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123709622509721)) (node (node (lf 1302673) (lf 1711436585126035516) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 15033475168) (lf 58827831894059) (lf 58827831894059)) (lf 125908377215173) (lf 123709890928797)) (node (node (lf 100615582834835) (lf 3227927) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686313) (lf 14227767313) (lf 11879686313) (lf 11879686313)) (lf 1663051) (lf 123709622460577)) (node (node (lf 4093878293) (lf 3309887) (lf 4093878293) (lf 4093878293)) (node (lf 101717107974297) (lf 136351522422836) (lf 101717107974297) (lf 101717107974297)) (lf 16040845519) (lf 136905372803241))) (node (node (node (lf 303109) (lf 132507192107217) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 3424627) (lf 56627600613411) (lf 56627600613411)) (node (lf 140200551866527) (lf 16108011622) (lf 140200551866527) (lf 140200551866527)) (lf 9150562459341049888920)) (node (node (lf 1319057) (lf 140203773386943) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 1187847) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217785703672605851654) (lf 69825498701855)) (node (node (lf 10330320810210796666888) (lf 3277089) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538930286643) (lf 16643981329) (lf 33538930286643) (lf 33538930286643)) (lf 129207314768067) (lf 15906676933)) (node (node (lf 2214846487) (lf 3490121) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 109963645616186) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360) (lf 58830516477995))) (node (node (node (lf 79790579942186610048679940) (lf 811059) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 3383707) (lf 100617059360931) (lf 100617059360931)) (lf 104466222547104) (lf 122060556427418)) (node (node (lf 84672462880915) (lf 3219847) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218149) (lf 14362001415) (lf 15906218149) (lf 15906218149)) (lf 57729259987013) (lf 123710025162911)) (node (node (lf 7969714099905612644488) (lf 3162411) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 126454038577176) (lf 1499191) (lf 1499191)) (lf 100344827939109294114947140) (lf 128108608413863)) (node (node (lf 12819095703) (lf 3539285) (lf 12819095703) (lf 12819095703)) (node (lf 1548349) (lf 15302459464) (lf 1548349) (lf 1548349)) (lf 1531274456545771588) (lf 1639370194860736556))) (node (node (node (lf 1286289) (lf 8590925928) (lf 1286289) (lf 1286289)) (node (lf 89464347826474012186542088) (lf 11275378728) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 111063963566275) (lf 68725987057693)) (node (node (lf 117110136316053) (lf 3195149) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 16912449543) (lf 16040468655) (lf 16040468655)) (lf 128107132035271) (lf 1843297)) (node (node (lf 120407060603027) (lf 3473719) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 128654135607336) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449747535) (lf 132506789404901)) (node (node (lf 8264866511433774596240) (lf 3318163) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100906021045) (lf 139652204838996) (lf 139100906021045) (lf 139100906021045)) (lf 1540282755446259734) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335429) (lf 131407411994831) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 3457387) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325103) (lf 128657893703776) (lf 12819325103) (lf 12819325103)) (lf 123709622493385)) (node (node (lf 1433735) (lf 139104127525053) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 15436128358) (lf 102816082665643) (lf 102816082665643)) (lf 8412670170696942895236) (lf 8265136760400524181660)) (node (node (lf 118209782161559) (lf 3408153) (lf 118209782161559) (lf 118209782161559)) (node (lf 8855234388183685070992) (lf 14630469649) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979607107) (lf 1013431976714698912)) (node (node (lf 10537361557) (lf 3178821) (lf 10537361557) (lf 10537361557)) (node (lf 101717107875993) (lf 109963377180726) (lf 101717107875993) (lf 101717107875993)) (lf 53331750395977) (lf 9150666052579048063144))) (node (node (node (lf 1351813) (lf 132507191877809) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 3252619) (lf 30239724199971) (lf 30239724199971)) (node (lf 12819341489) (lf 16108044394) (lf 12819341489) (lf 12819341489)) (lf 51133398278171)) (node (node (lf 1543675923) (lf 140203706269886) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 11274616839) (lf 7315267629) (lf 7315267629)) (lf 118211393167559) (lf 69825364451407)) (node (node (lf 10330428900450345582600) (lf 3522851) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286629) (lf 17046683665) (lf 33538930286629) (lf 33538930286629)) (lf 1053962173398212802) (lf 1062977070777794724)) (node (node (lf 4228112411) (lf 3260747) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051498) (lf 123157785346106) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5839167571) (lf 13355938164155175485482))) (node (node (node (lf 6198790635083801870468) (lf 2040037) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 3506559) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4765294659) (lf 53332555817045)) (node (node (lf 46732801122323) (lf 3326211) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 15033171975) (lf 3288719399) (lf 3288719399)) (lf 57729796874309) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3309867) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772698647) (lf 138548666662936) (lf 31339772698647) (lf 31339772698647)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 1318945) (lf 3473751) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 136352864600136) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456545656852) (lf 132507057873069))) (node (node (node (lf 1679493) (lf 16712016089) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 12214902838) (lf 128105521160359) (lf 128105521160359)) (lf 46734412128323) (lf 105181121531399715726917660)) (node (node (lf 1237015) (lf 3326221) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 10200743953) (lf 12819226791) (lf 12819226791)) (lf 128106595147913) (lf 12987084341976450695200)) (node (node (lf 120409073901723) (lf 3211577) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 139649252048936) (lf 31339772813337) (lf 31339772813337)) (lf 6375989319) (lf 136905372803303)) (node (node (lf 6644080675) (lf 3440993) (lf 6644080675) (lf 6644080675)) (node (lf 16980091061) (lf 126458199326806) (lf 16980091061) (lf 16980091061)) (lf 119311441649815) (lf 61030076833839)))) (node (node (node (node (lf 1597575) (lf 140203773452495) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 3309933) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292319) (lf 139653010145376) (lf 12819292319) (lf 12819292319)) (lf 136903762026649)) (node (node (lf 1695919) (lf 70927023726655) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 1966213) (lf 129205167038635) (lf 129205167038635)) (lf 47833655337027) (lf 9298167940976408625308)) (node (node (lf 118209782210711) (lf 3522841) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187603) (lf 1867793) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 12684894365) (lf 3162439) (lf 12684894365) (lf 12684894365)) (node (lf 12416622745) (lf 123157516910646) (lf 12416622745) (lf 12416622745)) (lf 132505178595533) (lf 61030211084387))) (node (node (node (lf 319495) (lf 132506789224625) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 3375485) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819243169) (lf 16644964472) (lf 12819243169) (lf 12819243169)) (lf 12765561280206010400794)) (node (node (lf 1812127763) (lf 70927023841377) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 12214255623) (lf 11879686315) (lf 11879686315)) (lf 127007486173379) (lf 105784551419033653416149022)) (node (node (lf 88520954929289) (lf 3162407) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363464596172608782356) (lf 100065759117336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755211) (lf 61029942616135)) (node (node (lf 6375858207) (lf 3178833) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559963) (lf 16107651130) (lf 105016045559963) (lf 105016045559963)) (lf 6107619411) (lf 130857723322570))) (node (node (node (lf 368657) (lf 2072789) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 1105925) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5033746499) (lf 68725718605909)) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 15435874311) (lf 4228243499) (lf 4228243499)) (lf 12101424440460528091144) (lf 140202699579599)) (node (node (lf 50031738740763) (lf 3391797) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 102265856147496) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14832738501) (lf 1908841)) (node (node (lf 10625756950164884652048) (lf 3391835) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11658617006051033448476) (lf 119860995244116) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 990910679573102740) (lf 139104396091621))) (node (node (node (lf 918828892453732484) (lf 2072701) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 13422862408) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 112713432342723) (lf 123709890977949)) (node (node (lf 47830836387863) (lf 3260687) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 12080021521) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 123710025212121)) (node (node (lf 981886983952629915) (lf 3391803) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136281) (lf 116560312827956) (lf 66524279136281) (lf 66524279136281)) (lf 14027448519) (lf 136904835915945)) (node (node (lf 6644129827) (lf 3408231) (lf 6644129827) (lf 6644129827)) (node (lf 1564735) (lf 138552827412566) (lf 1564735) (lf 1564735)) (lf 118761685827734) (lf 69826438291503)))) (node (node (node (node (lf 873787397950718084) (lf 8855513644349823500462) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 3309935) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015911309487) (lf 16644866168) (lf 105015911309487) (lf 105015911309487)) (lf 136903761928345)) (node (node (lf 270353) (lf 1720445434923434046) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 16912523388) (lf 129205167022243) (lf 129205167022243)) (lf 56630687899719) (lf 53332690001999)) (node (node (lf 1253401) (lf 3277083) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 15704342545) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 15906709733)) (node (node (lf 14832607389) (lf 3375433) (lf 14832607389) (lf 14832607389)) (node (lf 16711622825) (lf 16107618358) (lf 16711622825) (lf 16711622825)) (lf 123709085556937) (lf 59930565173291))) (node (node (node (lf 1368199) (lf 1085498367919390896) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 3473789) (lf 127004935774371) (lf 127004935774371)) (node (lf 12416589985) (lf 139654620758136) (lf 12416589985) (lf 12416589985)) (lf 121510733373595)) (node (node (lf 5570256915) (lf 1729453183866962016) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 13422362631) (lf 11879686309) (lf 11879686309)) (lf 8486430125394151096454) (lf 140202833862875)) (node (node (lf 119307817394325) (lf 3408169) (lf 119307817394325) (lf 119307817394325)) (node (lf 103915996881045) (lf 117657945423896) (lf 103915996881045) (lf 103915996881045)) (lf 7315529805) (lf 13208337187768711561254)) (node (node (lf 14966595743) (lf 3391829) (lf 14966595743) (lf 14966595743)) (node (lf 104466222637210) (lf 116561655005256) (lf 104466222637210) (lf 104466222637210)) (lf 6107586579) (lf 130857655943338))) (node (node (node (lf 630789) (lf 1745077) (lf 630789) (lf 630789)) (node (lf 31338833174537) (lf 1187973) (lf 31338833174537) (lf 31338833174537)) (lf 97322144410151951708749891) (lf 53332555767885)) (node (node (lf 99516071190675) (lf 3211529) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 1966087) (lf 7449600047) (lf 7449600047)) (lf 119310502125765) (lf 9371954918371161194654)) (node (node (lf 87421711769747) (lf 3522869) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 119858042454056) (lf 105015642742935) (lf 105015642742935)) (lf 1695823) (lf 66527500509225)) (node (node (lf 15100813471) (lf 3195229) (lf 15100813471) (lf 15100813471)) (node (lf 12685107357) (lf 128657088397396) (lf 12685107357) (lf 12685107357)) (lf 47834326425623) (lf 139104396091565))) (node (node (node (lf 253959) (lf 68726792364093) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 14362386518) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840311491) (lf 139103053766861)) (node (node (lf 84022336846697872777953286) (lf 3227925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849709) (lf 12482723857) (lf 132503030849709) (lf 132503030849709)) (lf 8560226109437932765320) (lf 123710025113761)) (node (node (lf 4093878299) (lf 3195197) (lf 4093878299) (lf 4093878299)) (node (lf 66524279021593) (lf 15302295604) (lf 66524279021593) (lf 66524279021593)) (lf 14966972619) (lf 132506789388457)) (node (node (lf 11476983971) (lf 3539303) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 126458467762266) (lf 69823216705583) (lf 69823216705583)) (lf 119311441764553) (lf 132507192090831))))) (node (node (node (node (node (lf 548883) (lf 140203907735759) (lf 548883) (lf 548883)) (node (lf 10773096719422698307588) (lf 3359083) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11732696719070832476190) (lf 139652607492186) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 136903762043081)) (node (node (lf 1433745) (lf 14020102025498287898684) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 1867781) (lf 58827831861283) (lf 58827831861283)) (lf 125908377247941) (lf 139103322218701)) (node (node (lf 118207768879251) (lf 3277079) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833321) (lf 14228267092) (lf 132503030833321) (lf 132503030833321)) (lf 58829174317131) (lf 1013431976714764496)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (node (lf 12416639145) (lf 138550545711156) (lf 12416639145) (lf 12416639145)) (lf 8781650092566125297862) (lf 132506789159081))) (node (node (node (lf 565253) (lf 132507192107185) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 3473779) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551833775) (lf 136354877866086) (lf 140200551833775) (lf 140200551833775)) (lf 9150593986187708924056)) (node (node (lf 1450129) (lf 17114710238) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 1187975) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 52232909938767)) (node (node (lf 10330428900450345598996) (lf 3293473) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339638579221) (lf 16644186232) (lf 31339638579221) (lf 31339638579221)) (lf 981897982156300482) (lf 15906676901)) (node (node (lf 4228128799) (lf 3162443) (lf 4228128799) (lf 4228128799)) (node (lf 33539064487979) (lf 116560715481146) (lf 33539064487979) (lf 33539064487979)) (lf 8855378520966094717072) (lf 13355938164705535475786))) (node (node (node (lf 79791760533807327459983364) (lf 679987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 3408255) (lf 127005338427555) (lf 127005338427555)) (lf 104465954111648) (lf 120960977551514)) (node (node (lf 1220629) (lf 3227907) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 14362402902) (lf 15906349229) (lf 15906349229)) (lf 40136939708425) (lf 140202833862863)) (node (node (lf 7969822190145161576596) (lf 3195179) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772796951) (lf 128653061865496) (lf 31339772796951) (lf 31339772796951)) (lf 14027432139) (lf 131407143297191)) (node (node (lf 14966579351) (lf 3359063) (lf 14966579351) (lf 14966579351)) (node (lf 33539064504365) (lf 126457259802696) (lf 33539064504365) (lf 33539064504365)) (lf 1531274456545771540) (lf 132507057873125))) (node (node (node (lf 1417361) (lf 70376865202232) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582280) (lf 12080021509) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1613893) (lf 68725718556749)) (node (node (lf 7822122132367603810436) (lf 3244301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 16912539772) (lf 11745452199) (lf 11745452199)) (lf 114912455614601) (lf 70925010329693)) (node (node (lf 120409073885339) (lf 3506487) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465886920854) (lf 16107503656) (lf 104465886920854) (lf 104465886920854)) (lf 5302214727) (lf 136904835916005)) (node (node (lf 1335331) (lf 3342687) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 119861129461846) (lf 139100906021037) (lf 139100906021037)) (lf 12617996332616565440534) (lf 1957999)))) (node (node (node (node (lf 1597573) (lf 131407411994799) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 3178861) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 16107962464) (lf 12819325087) (lf 12819325087)) (lf 136904298930389)) (node (node (lf 1695879) (lf 139104060407996) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 15704342533) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172895966150788) (lf 9298167940976811344028)) (node (node (lf 100615985488019) (lf 3424537) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 14630920282) (lf 3691421747) (lf 3691421747)) (lf 12175256455500821782594) (lf 1013431976446263456)) (node (node (lf 12684861595) (lf 3195205) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297257) (lf 116560447045686) (lf 136901614297257) (lf 136901614297257)) (lf 12396576851988690042896) (lf 8855486620552901755048))) (node (node (node (lf 1613957) (lf 132507057856721) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 3449251) (lf 56628540137507) (lf 56628540137507)) (node (lf 12819341473) (lf 136355146301546) (lf 12819341473) (lf 12819341473)) (lf 52232909905995)) (node (node (lf 1812111379) (lf 140203706269886) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 11275395112) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 69825364451359)) (node (node (lf 88520954929301) (lf 3178789) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286613) (lf 17046839422) (lf 33538930286613) (lf 33538930286613)) (lf 1679437) (lf 1892455)) (node (node (lf 6375596059) (lf 3293515) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051482) (lf 15302344762) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6107603027) (lf 131407546245323))) (node (node (node (lf 7379382255801213173892) (lf 2040021) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486285992611741450374) (lf 3211649) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 15033491552) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 122610245099679)) (node (node (lf 1269787) (lf 3309873) (lf 1269787) (lf 1269787)) (node (lf 34638307680279) (lf 139648178307096) (lf 34638307680279) (lf 34638307680279)) (lf 14027432133) (lf 127558852591782)) (node (node (lf 53328528793625) (lf 3490135) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 138551887888456) (lf 68723570860061) (lf 68723570860061)) (lf 14832836821) (lf 139104127639781))) (node (node (node (lf 1417373) (lf 16712016057) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 12482723845) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 123709890978005)) (node (node (lf 30238247673875) (lf 3162383) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 10201735192) (lf 16040452263) (lf 16040452263)) (lf 128107132035269) (lf 106390194929471084095471648)) (node (node (lf 120409073868947) (lf 3227961) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 100067638165556) (lf 66524279136309) (lf 66524279136309)) (lf 7449731143) (lf 132506789404873)) (node (node (lf 2886000675) (lf 3490145) (lf 2886000675) (lf 2886000675)) (node (lf 16980091053) (lf 128657222615126) (lf 16980091053) (lf 16980091053)) (lf 122609976533143) (lf 69826438324303)))) (node (node (node (node (lf 1335443) (lf 140203773452463) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 3342701) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 15436906598) (lf 17114325175) (lf 17114325175)) (lf 136904298930377)) (node (node (lf 927837191354318982) (lf 70927023595583) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 16643981317) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 1826911)) (node (node (lf 6715326495144419672198) (lf 3162395) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959873587) (lf 1867921) (lf 3959873587) (lf 3959873587)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 14832378013) (lf 3211591) (lf 14832378013) (lf 14832378013)) (node (lf 16711622837) (lf 15302311990) (lf 16711622837) (lf 16711622837)) (lf 123709085573321) (lf 61030211084363))) (node (node (node (lf 581639) (lf 1085498367919587536) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 3391869) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12685090993) (lf 16913399932) (lf 12685090993) (lf 12685090993)) (lf 12765570287405265141786)) (node (node (lf 3422740499) (lf 70927023808609) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 12214919222) (lf 11611234469) (lf 11611234469)) (lf 127008023044291) (lf 105785658228184424664121374)) (node (node (lf 101715631349911) (lf 3227943) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363446580124630417428) (lf 102264782405656) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497035) (lf 57731273252903)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (node (lf 103916399583387) (lf 136351925076026) (lf 103916399583387) (lf 103916399583387)) (lf 5839151171) (lf 130857723322538))) (node (node (node (lf 630801) (lf 2072757) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 1106053) (lf 1384489) (lf 1384489)) (lf 5570617411) (lf 51133398294557)) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 15436144742) (lf 7449468971) (lf 7449468971)) (lf 12101532526851584983048) (lf 140202699579551)) (node (node (lf 50031738707987) (lf 3424565) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 109962437656616) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480325) (lf 66527500755017)) (node (node (lf 123705863954589) (lf 3440987) (lf 123705863954589) (lf 123705863954589)) (node (lf 11658900734477227884572) (lf 123159530176596) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1761367) (lf 132507057823949))) (node (node (node (lf 253969) (lf 70926889492573) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 14227767301) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111478853827) (lf 121510733455565)) (node (node (lf 47832447000599) (lf 3293455) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369121227842879504) (lf 12080783412) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 128107668971721) (lf 123710025212113)) (node (node (lf 1286173) (lf 3440955) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 117659824472116) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 128108608430249)) (node (node (lf 87650737709102135901454371) (lf 3424615) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576148527) (lf 139652339056726) (lf 34638576148527) (lf 34638576148527)) (lf 999917878962077846) (lf 13503516619794991923246)))) (node (node (node (node (lf 1089541) (lf 9372026984762365821102) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 3482023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309471) (lf 16913301628) (lf 105015911309471) (lf 105015911309471)) (lf 9150593986187843240136)) (node (node (lf 401425) (lf 1720445434923302974) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 17046683653) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 69825498701911)) (node (node (lf 31337759301653) (lf 3178785) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959840787) (lf 15704662122) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 15638241477)) (node (node (lf 8117414157133615939732) (lf 3408201) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622809) (lf 136351656640566) (lf 16711622809) (lf 16711622809)) (lf 132505178579145) (lf 59930564976683))) (node (node (node (lf 1630343) (lf 1085498367650955440) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 3506557) (lf 100617059377319) (lf 100617059377319)) (node (lf 855787295642878112) (lf 139654889193596) (lf 855787295642878112) (lf 855787295642878112)) (lf 122610245001371)) (node (node (lf 10134659219) (lf 3162371) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 13422878792) (lf 12685025453) (lf 12685025453)) (lf 8486466157489704943750) (lf 123710025195679)) (node (node (lf 119307280490633) (lf 3424553) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058197) (lf 119856968712216) (lf 12685058197) (lf 12685058197)) (lf 6241755205) (lf 13208364209916567142438)) (node (node (lf 10671579287) (lf 3424597) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844155546) (lf 117661166649416) (lf 855787295844155546) (lf 855787295844155546)) (lf 1744981) (lf 1941613))) (node (node (node (lf 368669) (lf 1135043460841767092) (lf 368669) (lf 368669)) (node (lf 57727112224777) (lf 10200743941) (lf 57727112224777) (lf 57727112224777)) (lf 13356277955) (lf 68725987057749)) (node (node (lf 117108257235091) (lf 3227913) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 1966215) (lf 11879702699) (lf 11879702699)) (lf 128106595147973) (lf 9371954918371161129118)) (node (node (lf 102815008792731) (lf 3359031) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954168998) (lf 123156577386536) (lf 104465954168998) (lf 104465954168998)) (lf 5436465227) (lf 1621361843598311496)) (node (node (lf 10805813401) (lf 3277149) (lf 10805813401) (lf 10805813401)) (node (lf 16980091067) (lf 16107864148) (lf 16980091067) (lf 16980091067)) (lf 1540282755446358086) (lf 9298240007368016167116))) (node (node (node (lf 385055) (lf 1711438235534458972) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 14630469637) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 139103053766813)) (node (node (lf 84023517438318590189256710) (lf 3277077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702697) (lf 12483436602) (lf 11879702697) (lf 11879702697)) (lf 8560262138234951729288) (lf 123709890961617)) (node (node (lf 6241361947) (lf 3277117) (lf 6241361947) (lf 6241361947)) (node (lf 11511308765289750265880) (lf 126455917625396) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16040714443) (lf 136904835899593)) (node (node (lf 93469629776035) (lf 3178857) (lf 93469629776035) (lf 93469629776035)) (node (lf 69823216705567) (lf 128657491050586) (lf 69823216705567) (lf 69823216705567)) (lf 119311441764505) (lf 132507192090799))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105c4554d9d8736366e0f1814a9b3318643874a55895e1d224aaca5512a9365e3ae886a9b2b17fc2fa4ca1900a3282682c1e31a09364e18584409b23090413d82e50e95362e1b7886a9b0f210417288369ae7082c6a5c23904f134be3ae88649a1f08ec1b149a3943e268a679c75710c9337e3608cd3895a17da666c8030e9133261fd8d649983088c3a54a7b9a6e29ea65fc87f14e7338451a4a6f8ff6229a52aca391279294e6b289dd998a177a4beca2f13950f5e63d85de80b729144e3401f99822a5c6b9801e80b3020c20288f51436260a00fc01f01ee29ac6608a9701ea03b402c8a9f082e2a4c454836110020e1c6878a8a80b3016c02c8a59004a008c0108869116e22cc54d885714ce352c53b8d37137a270c46888d7121a256c096833b199a07541eb8921146625f2462c49d0e71007e53d8cdf003e29ac4628a9f082e34ba462c0ed19822a5c53d8cdf003e29ac1bd805914b2008c010800114a62314468890d025a21a40d288b71b2123160138025004625544de8ccd066e29bc4238d690b920e1c53b8a63199221aa02ec37b10d1007e6608a9706f600940118021061e0cdc4a9895512b6236c46888d712be24344cf89c3025a21ac6608a9710d21d5407980ed14b6295400f8a9f1a5e0fd420c841b06a2025c1118cd3197e298c5398cf3095a2a2c40a8750803f073402e805914b2009c01188b3116e2a4c54d8a8303aa248446289dd003e2a2c6c58d8714ed362e01380210bf61a0c65a85f50e22362c539401f8eaa34243ab8a63150e29cc185801e9b2304040ea8d53920228c448f4cc98eb21d7466445638ac6354a6c7c3931a1936361c98d049b17124c2c484d4999333245454d27804e008c6934d8987260c2c21f4d878b9a32dc3364d8586ea21a247cc9e7119f020c46788f89b070f2c1d749f393e629144ce4d81937a28e44f54d7f861e299a6bec7f3113535ee24985f89af305bc1e149438fae01d246cc8d9128524fe517893e9aef312c4414d75896217d26b9c37b19bf337c5334d718fb621026b7c7d7108135263ed8d489adb105c6884c4b9896255a6b5cc4b137d35a620583609acf090c3a54d658d3e227a6b1c6d51ac320544534d5f89621d226aec89b1ab733844f44d5985da025a6abc9c31106235c51f4c7398e6290a6aac6ad0fde228a6a9c5651135354651c89549a9f18042f94cf58eae21aa65fc86b197e1d5c67a8a629a9b1ae42f94d4b90aa2a6a6a4c7dd00e9351e4f889129a8b12c42fb4d438fd21d0248bca31122d350630185f28ae3227c2b8889c9a7f1b0c455491994662462697ca5b14aa22a445586d70daa34ba69ec8b910d134ee45988688adf177c2b7889a9a731aa446d8a43113d0f961f283bc9a6f009c01189409a6b201c699c59b107925062d685c891ab23544a04d319092254c5228a209a5f025c4048a929a5b1b2c29186489a570f7c1de4d2987160d82693c65f0b99349618584449a4720044544d21947228da68fcce112a534761218362996f009c0118cb69a3731744a94d198822315a68bc8d113e9345645b869b113d344e34b85f29a230e041b04d0f9a12298a686c30b088d342e45b88689a131d644354d078d9e17e2682c30b0891340e1c383649a030e3c1b14cff8a4a192267ec66f0c89257646c895c99f70e7467cc30b04f533de40088a699eb2a2c5438755004e009401180210e9e1d2c24984b10fce29cc549830b1002339454f8a67066e254c4aa88db11a2290c4cf8c9d09aa2a6c2c487d5108133ce3aa81cd0eae2a4c5438a730616007c54188691172214c54d4cf187de01d200fca5b14aa007c30085a3107e1c3c38888410d821b143eb87d9012e01d4178819d088933be46b89c299db0cdc675c9c319d327c44ad4ce7947226f2672c39319c7085c13a4ce1948a290a66fc85b150d337636685f899b7193c4414cd989361ce266bc59b0e19335620a8366926f28b449b4cd38446330c65fc759197e2a2a668c3ad12e7236c4b94ccf882e0d9a666c311199700940118336999329cc65ac4b11969331e2428502934b235c4d24cc5939628bc5244cc3952e33064268a86997f1d543ae8a73197b12c43a74999945a266265dc713109132e61c08cae996f16bc2e44cb58bfa17d2659c801107d32c630086c30e1d32be1f684489297286c4a54cad86220f2c1994cab9166219a654ca4513e5329e22785330a1e11c44d38a31131932662c18c98994b0a743de4ca3847a1dd43a74ca19006025a64fc7f90f793276459889c993729145034c9985e2025a64bc54d0c8d32562bf86409927201c4534c9181f603e41184c8f9682034c5bd4c8d86a21cec645c9651913287c4fc4231845e08c4627cc4f0011321e0af83bc990b05bc3224c83881e0ef2640c0f706a531fe115835098fb17842e38c7b98e6271a63cc49d178531de4688955066931d63fd88a898e7236c4dd4c718cfa01d2637c7b70f7a0b1c2a6807498db0bb40ff4c6b91e231a603188c511c9319e46080cd117f22fc0044c658a4a1eea631c0d518c3002403188bf1462238a62fc009136a28c445f4c5d948a257a62dc52318b31b443204c5787b20ef262ac3fb1139314e25885f098a3147c2324c4f8106230c51988f0989b23c40414c4b91a628ea624c4610f69311e1c6814a988b124c39e4c43821a17d2620c2430e9d) (q (ReplayFast.packedGroup 6 0x220a728c87f1c9f29cc44d46f591a61bd2726c6ed1106392e69089ea9c930294051810d0722052a723c7130e7139161fa88a89c871f9c4544e41821a365237acdf70de938fe3f3889a9c6f034c19b4e3584561cea68bc22b10921cec68b8a229c630d44716ca491bf728bc4b14ddf949227de51789f6997302a4053886b0eaa236c5914caf821a0e240a54c7d814e02941b48cae938f029c0528cb88deb1bd403480650d2a1ae434946f5811202144e386f50dc1271e0348065138e1a5435e8692938f1bd44e38e2d11a12a9e4e789f112cd235e4e48a3914451bd637a88d691b721043ea8b1691af271c5838b0b18fa2c9c55386970c96029c052806900ca236c5778ddf0d7a379c349886b1c622bdc0698e371c4a03dc4e18afb11ae105c4ad8445078a0f7c6fd83349c631d5405480a7014a0fb422288a51c69377e05380a30112021459786e30ce62cac4598ddf10d21d541b4837b06fa2bdc579827d042e2c5a4e3cb07161631f45938aa70d2e192c044808500d20194370869511b62bbc4e38de7814e02941b483751bcd271e05480a7014a21ac3aa8b23107e2104452888d0889236e2d680a9014a028c0a5814507360da40638af31c4a26ec46d89c70bbe21ac24987550eba38c263ecb0b160e028c55380a518fa052c57785ad0d2e192c053806700ca21444258af701a638944dd88db138e38cc57d84491ad20fca63ecb0b160e1a5c3258c7d073e2bba71ec33712b6235c4e18e2487af0f5c7124c7d90a22bdc2d680d31c4a26ec46d89c71c660e2c57d4aa781da2c1c58585ad0d2e192c05480a5014638ec57b8aa7164e178471b89c7018e034c46d8aef137605342e2836908ce21ac3aa850316061d741cd8af2954f2c1c32586971c762bdc0768b0b0b5a2a9c57780d318f92a9e05280a300ca29745538105072203a40a64aa7814a028c0428aa7023602fc1cf814c9c77216c58b4e3986fa365a71bc5ad18f938b67168b229c6b20fc5914e3381ee1782718c501160538be4dd80f711b6271c2f04e279c4e0cd2716c0a9014e1fec3e4883c9c571f9c41d4e298b5a1712713c05b12a538962d685c69c47231458d4e2184921d4a70fc2490e9d387629486489c371fa439c4e198d3e226a70bcd6b1109385624e873c9c271fa439d4e1187021122707c5b7117d38362d885b318c1257e4af8a451215382e18b88489c13226c3f387489c0f0e4c57b44c78bc6131c09448c39466230a635cc6b0105381607b85e29c070c3c1a94e018f5a1ea429b850e9bff029c052836f1bcd37f606783349283034c4a04dfb86222bfa659c0a9014e32ca6fcc7770e9123464688df790a62c5a471c8e300c537ce1b4886a9bc71a5c3864ddb8e1a1a5c45148d191a2234c5834dcf814e02941b4836f087e102c57d48d390b22c5a468cdcf16262cac05480a7014602240438b17109a216c5938af71172234443288690eaa0da41b7837915f62bcc13e8dc70e4e208c41d8b2291a32cac6e78b130cbe2c5c6ed8b03109a2c9c45c885b15ee37cc05480a50146182458585ad1bee378c1e28883146e28ec46888d3137e219443485c70b8a1d541b480c708ce050c27e80ed092627242f14df7882e2bec6fac36f10d1378e05380a50889376e589884d164e22e46ed4de1882211126edc85b15ee213459380a7014621943aa875d0eae2bcc58d886906d20dbc13d824315f5374e2d68dd181a6171a6e7c0a71b9e37445934dcf9ba602a4052870d165637846e78ddb16161b0c3008b2f160622cc6f14ddb9bc2373c42d8af710b22c1c59585ad1bb62cbc4598de3160618646f9c05d15dd37c623384fc9bc71d5405480a701461d745918af310821c9c6f1827c9bb737846e78859160e1d546e980a9014a1c3459580a70d7a2c3c32a8ddb15de18646f7cb030eae2c8c6598b1a91830dec43548bf918222fa6f0cde1165537b645988649bd7216c57b4de9893a177a6e9cb2b00d2019432585cf160e1a546e98b271bca2c0c300861916162bbc2d68ddb1bbf029c052886510d622cc1b483751bbd379e6ee8afa9bb72cac05480a70eaa373c42d8af71bb61efc4208b229b9f1d540538dce9bb7376c0698a3f19de171a6f2c0a9014e028c6f087550eba1d5c5918af316362c5c420883f10021c9c597827d1166378e1b488689bc32c5c426885b164e2bdc05380a510d621941b4836f1166377e57d8b2f1bbb105c2234ddb814e029443f888511660f141e58b2f088a104457f4dd986f221aa6ebc0d30669375643583690891374e053884b1ba321b44268dcf9b5a2c8a50ec0830fee23dc4f28a1c9b9b0a0414386330c62054c0ab850d0a1231824d3ca31134d372e2308549091d290e4418a3511b6290c62a4dc986d20f142244d6f8b4235ba6e3c3871b8b090c13d4cf187e233c26e1c805048e1d2a6e0c38706bd36fe45388ab08363262666c4b9199936f62ac80750d121f8a6ddc555091136e625b8db90e9217e44028803022a025a6dcc01b096e1d243a78805049936de604860317d536d62aa848e9b67201441f4db1814a02a45858b130c061c3a6d7c801163536b6033806901521f8c4204dab86ee010c0964da98be6138c2fc4da7837207142224c718cfe31c2503c57f0ae620fa317c885146a236c5038a210f4e18bc4244da58832368e40488ae9b43201c2cc883e9b3f) (ReplayFast.packedGroup 6 0x2f4a797c5a10e193cb63e587cd00e923be47780829e57145c3da4f299e122f846f98f0917c231bc5c78bdf061611041ec8d8b16e93c9e220839b1df13c9615d82a09e471af44554f218d2e22aa760c49d1d81391e24e8e469e3f199478ec3d311053c6e440887f07a60f4433180629e330b7416d83509e2f100c78ac6a5113d3c4e2008c6a9e23061c19a48eb80c627944754f0f8d523c362da85de9e17193c5ea4f09909a2f62783c7051081154e41c8553107d3c1642d8b749e0706f42234f019a42272277fc04f07863bb413e4efd83c2111277dc6b90be1230e46180089df33b642224ef78d2e17e24c8ca2d13213bd614d83ba9dbf0f141dd4d1b818e0cd24c7c9b7122728cc4c7404198de2e3c59d844107b22dd41b6830f088e07341ed83c501ee2c1c53c878910e6346c30b80411d9a04ac1e189131dda27c413a89671dbd3bce3c4861d10e53bc645c88649ddf03040c680e89ddb07ec10f4eeb8096050a774c1fd07753b9e025861d02953b96327887e9a370c3c13e827b0402088c1998d1b06a93b8e4328be09dc328e451b88809dbf088c1aa4edd9d92110276dc22f0e2e1cea76ccecd07793b5e3f4889a9dab0a741dd4ed3895217d2768c1f9043d3b3e36688b09d9b06dc0c581e49d9707740b681ca9d833b0439c4c6f9d9a0e1c6b48c6f17c22c1c561835f047629e4765884d17be1e141858873088204e4428819507b6079410f8617009e09f2766c3871ad206e4765c387088e3b261858bde9d8f1e2430388729d8b1e244394c6f870e0d7c11f8d6915862c1c6378be5115222ac2c281c7012d3af62da8bd498df0e1c75e8c6e9d87017459d4ec19086178a75fc5a3107d3af64598bdf17c60c2c1ef844098df0e1c1af824317b608ec11f8d6915862c1c53c88650eaa2f7c3ab8bd9177a216c5ba805d167604140258ea7003a025c25384790b3213f24a1c3c30776063c63747e18fb2250a3efc7df00e61f8275dc36f08162e3a4caca3113293ae6121835e9d6f090c6e04eb5862e0fec1d74eb384920d9a6f2ca3b13da19946f288829d63100c359889e9d5f160c41d4ead883e3262755c2eb05413aa6343868900e91a7634e86f10ac2177a753c4151d4b04241b04ea38aa61692750ca23109132363898c8c9d3f08ac74087389ab300f46ac4e9d9012108c4544e9b86023a66404883e9d2f10a44554e9586220c3c5c54e9388523a4636b88aa9d1f2b8c04b4e0b838a17e246bce0b11ae38ca477ca3111dd3a3623085289d17212446b85de943328c450c4e8789263a1a483c08301fa23d450d89069d130c441994e8781da178a742c42106cd3a0664583509caf0f144424db1909a2c5a4dfca2f137d270e40588a691b7236c593884b1385243e517890e98fb31f452549c391b62c9c37a89c30dca36c24e1c8db164e0194034884f0d29268651789a091b72c2c37a80a70146019403488db165e37dc59588b31cae21943aa8e810d2a270c58d8dc715e61d745818e838bfa314a740c7550dea02a405380a501461c3c3008b030eae1d7458d8dc715e5395e46d8b2f165622cc4348afb0dea02a4052806500d2395c1ba869515de18143874e7d9a762cba6f2c1810dd932ce38987e91c6925a64c4896898fb322439c48db964632cc46d8c7d10d532ce5958de5162622e46594de58dea02a4052870f0c0237945814cb380ca01a434a886516461d544e18cb31635270e3ab8b17160617f44e146918fce1eda346c39b087d173e37a80a9014a019403485cf0d221c3c3464e7b916e219273ac49d1cab177c39c8e2399122732348c8550d2137be6ef889a8d23173c37a80a9014a0194034870f0d2133a643f8a3b139728bc4e585de998f08f43a549c38eaa1d5c4e14cb98fce22724e1c9c31605324642c8692938702a40518cc68d071de442045cf80ca01a42e78683161617ec6fb8692937b270c6748334911b2a9c1a946838d062c9c03480650b9e183c42586928d072c3c2e786f500ca01a4325888d0d522cbc34189bd0d2527e63bd8840937b26f445349c786a632441a849bd960e16d405280a3138e18645818e751bde0da4591880119722c6c4fa89f9093a28e450f89bd139a389473e85e29bdf2c0c73a886a91e723cc04149c795de2c8c4e388db10d51a0e587888d0d522cbc2e780a9014e18343418b031cf62c8c4358daf8eaa36ba65cc7e710023974711488d9bde2cbc4468869116632e4595488d9bde2cbc05480a7014a0da472a8b23089222341f6884115ee0de4579877d162d39fe2628864938f0dd41bd8afb138e2bda72ac3690c962cac4598e5498fb0da46ff8c7d15ed39f606380ed028537be2e780a9014e01940348e7d10d61d5473f86930c1a37ba6d7c83f0eae36ba73fc8db164539f61b48dff15ee31f473dc5cf00ca01a434986111bce2bba457c417115d173e03280690b9e1a3273cc4c90dd1236e05480a70eaa236a73bcd5b0dd939d63aa8757163632cc59149ef93e227ba739c01902de3872738ce690dd939be1e288829cdb0f2c4414e6b884222a2734c05b13d1399e3bc8b169ccb1d544324e63810e019c45483c30ff60d9c730c1fd0541397e72d88409cbb20043fd8b1b0e262c7a72dc75510d539663aa88669caf0294051836906de0dd457b8aef0bfe03940a64e55814e0294223844907ea0f1444f8e5394e6))) (q (q (ReplayFast.packedGroup 6 0x132027c029009d011e04d8046808b026c022404981360122023c031008d01160188044809300c4024409794ae025a00ac015012d004e00980968023004404b401d95be0072518cac7003928be561801c945b2adc00e4a2b95ce0072514cacf0039289e571801c944b2bac00e4a2195b6007250fcabf0039286e559801c94232aac00e4a0395ae0072500cad3003927c6557801c93cb2aec00e498795960072046c08d0039022e045801c807f00fc00e403d807a007201cc0390039023e047801c807700ec00e4063930e018a004c987001123864c388e08107279404148cb93ca232a4d7c9e5135d249e4f289269213279448448e9943623a2466ca1b1199232650d88c893b7286c50149ad943626b2463ca2d118d27565168a0092df28b44b74931945a24c2482ca2d120923f651688fc91bf28b446f49d3946628424d4ca331351251e5198946930328c44c049459462251249aca31126924065188900925728bc49549cf94723a824d9ca3913a925d651c89749253291449448ed948a23b24c4ca4513a523d64c488f492f726244bd4915931224524c5c9f113b525464f889ce8a8b287c2a2445d943e1172424ca2b109124b651488489257289442449299442212247bca27109115164d9854488bb262c22e432192a20c820fbc92b03ed23d649681f691db24a40fb408391ee020a474c8f50105018e476806291cf239c03148cd91d2018a004c8cd0011232e46580089193232400448c7918e00226dcc0151b7108c601a82309ddb21a46084e638842398a6dfc03f1b7d36b60538dac9a871c4c6a14ee787423bca756c03f1d593b461d08ee69bff0e2475342f786d237fa07fc03301fd027e04f82f683a702740e941d5813a075206cc02301b1081e0128206820300cc08040fd806603f211ac035046908ce01a8232846f00d411b44a3806e128a252c037094911c60138470994f009c6534473804e11ca023c021008d011601080448b2302842c8458f8142163a024c0210091035e01180d69d470adc7764e4981523a8a6ddc60b1c9100be0178dba9b6b00bc6da45ab815216aa25fc03f097d12ee01f84ba897b00fc25e448d805e1232028c03900a1169605485a48b5302a42d445a78152169a073c02b01cd03a601580e8861b029c186404d80720132027c039009d079605281e4993300fc64c41178076045a08cc03b0231094e01e8252849b00f4126411b8076046a244c02f091103ae01580ea844300b41104251807a094212ac03d04a9093e01e824e891f00bc247448b805e122a248c02f0921087e016821e843700b410d421d805a087210cc02d04313b360528ecc9d7700ac7774e8d8a923a326e5c02f1b95397e30185f09bb7012c0a54ca18a4619024b1c59309f501060208ac3160e1034207809712c62f7c1858ca10ee23c6c41f4cbb89721d4a51bc70d0e0e078c31249638082102c5c7841117ca2b0c583840d081e025c1fa8bdb17be0c2c51b8ebb06d20e741cd843307262f8459d8b75116622dc1878be317ae166c65d8a2f12c60d4c07b8bd30d821c343448f3f10d532ee4598be31da222dc5eb8b0714f2292465d8d490d12376a65dc3691cbd288e51c8a2319753b463f387e9107a1f245ee4ebb946e2f7c185804108222f945618b07081a103c04b8a791d762f5c2cd8ed11e522f844598be31a9221043be8bd89d7722dc45a8be110962f8a51bcbdf00822b0c583840d081e025c53c8a3717ae3b445f08ebb10d13cfe5838a790eaa3bfc3f08bd89d7701042058b8f1d760dd45ba8b3b07b2078c6c64f2987ba07842244ed186160e74426878510e63bfc428861b0c2e013c13e827b058a3b4251bca3706d20e744784a37946e3c9e5f1885317b128de020840b171e28dc79f4ec983be112251bc04108222f945ef830b15862c1c206840f012e0fd44268785140e2144764889d148e28e451b8eff0f7e21fc325864f17aa1904782c5850aee20fa77fc8390af22102764c30b15862c1c020840d081e025c5038bdb08222f942058a790fce1fa441c8bdd0f9a329410f825504e931be291880d0f691c161b68c8080833b240208bd9109a2f845ef870517ca22cc4298be28e0b01044268be115862c1c4548809100e22ac04b86c917ae3c9c45c83df17c50106764804117c231bc7828b8e808301045de8f4317b61c14794875515862c1c53c839d0882111c426885107b62f7c65081b703b23bfa7a2cd5b0de13d0e79487571db33c245f040419d920102506ca1f1419010676c83d916ea31bc5c780411bea2f8276ec4b10c0213e276ccb071e521d5476c8edd06d223c276cc39d088621cc77986171db13d0630085f09e73012c0a64ef9842a09f2382cf2918de2e3c77c8bbd1e722f6c3828f3f97c23c165ec8f0511e11c163aa8b07073a21cc3a48bdf061620e441f84470e0a15d47514f399e521d545838a790eae2f7c5f08bd9061620e41ce87e107ba110277ccec91df20f6c5838a7907ba01d479487551e7101061ce8ec7109a3bcc0208bd29df33b2479487551df1269e4d3850e9e0b0dbc7824957945e255a79ec5b513b9282651c8a089e77062c2214f398aa62f7a78dc5750e913be6220839b160e3be475f8bde91e321a45f048e59e3e1fbc04188f11466239478d87c30f82018a79bc47908c93cd60db83bc9e67070c1de4f318b6a) (ReplayFast.packedGroup 6 0xc447448fd51f0a0cd4812820301a6246c48e9015202e252c305828b1a2617cc7ed810d156a231a02fc6a30d4a197c7368a3b12ae26fc3148311079640245788aad11de313449789192026056c02f80d5067207ac10350098c524022812c3111faa0cd4811c0cd02b5402632f8e6d1476255c4df83110796349c804837915c22c946268919202640860ad80d50672171c1018ffca02716cc06685c6a013197c7368a3b137e349c51f89ef146a33844ab8311079621a47448fd51f0a0cd45708b25040603348044fed9e9a3fb48099018a03f322447b501d8c3a1dcc439501b8f0621ca80cc84d181115be358856e93bb1ac44ee8d7ca027404c4268b60a02740641bb83690cbe39b451d89bf1a4e3f7451a8a3f13de28ec4be89bf07f60c44809869f0b5a178437485df125200cc7ac50138e8a21b480950198cbe39b451f89ef146a338451d897d12ae26fc1fe83fb07fe0c441e58ccb1d123f547c283350406033406990189fbb21345a147459fba36ec809884d17d61d145cb5019a0321a7c2d685e11eca00cc8045019a02a36ec80b884d1fee2e5a80bcac51612402280acaed15524022809c84d10e6182c5f54fed87fa0fec1ff83f510ea0e947f68b5f15e22ab45b48b530cbe39b451a8a3f19c227bc434805d06d22cc42b2869f20233e245ad4fed9fda403e7a38c109fdb0ff41fd83ff07ea21d41d2865f1cda28d451f8ce113de40341b4837906ee2b845928b9f16963fb42b2c6ed11361ba40e685650886111c47782bf123e0fcc0bb81d29fdb0fd47f6500d8cbe39b451f89ef146a338451d8957137e0ff41ff831107963a247ea8f8519960cd410180cd10d22b845929009a0123f7e3518fdea01323bc8048c4ca0171dbc6af500991c611b4461500785560ec2802c38906c203b40868b7720071a7c7ec50018fd230327ffc77b10713ff62d885b311853fee05a81009ff307f414f4d1392c2291c1a9889f01da344a7fbc39f0c1621cc3a2cdff021a17cc2fa836106c61b2c3a284130026093a7fac5ad17ed3fce4de8e249fe304346bac6091ae93fbe12484b91fa13fb634f8f8917e53fae030858e9fd3214c5684fe790a62c527f2c453139d3f8e4298c1c88db16c423685c49fc321a460e4fdf8ac61ba26ddcafb15de36ec5854fdd873e0e2c59a4fdb8b621c64495429385261eda7ecc5ad0bc13f5e2d6892a9fab0c441e480d506693f4e0de84449fa30054008803c9f9f1f1c61b4fcd8afa3a327e5cb871f93214c5be49b5936a163a7e3cc1310a630227e2c7150e2e313a7e1c4b10ede3f063fc87489f7f119c2e44fbd90a62fea7ddc6610cba31a27dcc3791f0b0c447c24fb790a630127dacfad1f6730ec7d8c84d183d3ebe10182051c1933b60698ced1ba13eb6429884b18393eae2d885b3117d3ea632e858c9f4f2dac4298b609f4b04340a34fa38b7a231a7d0c37910cd3e7e58c8ad518d53e762c08dff0dbd3e6e3ae8bc49f33130c3744f978bfe3e5608685f29f271c647c8c5bb139d3e3e0e986f29f1b08a41128c4e8b1b16343744f8b87123e2608683609f0f219461a4f85878e08141994995932a26327c1c5bd0b7605546274f4d9e9a214c5c38b6b109a3e067a38c3a9ec716b45248a4d137e25f47b1892a9eff25dc4eb8dcd07593df6662889a9ef712745e54f7987f631fa7bbc3fb06a53dd638987e9139e3dce523889a9ee31d9461c4f6f8aea16927b6c76d18353dae1ff83fd18d53da607683609ecf055c63049039186240c07e4f65814202743784b0f98122fac34c8bfa930f2c3c00a80110026261a7b1c9ef0bbe3d643744f6188e200244c94f5988b215842e385c5019a130c29c8f589ebf25a41a84f5b8622273a7a6cf5b1e993d764c48c9b1b9a1ea27a7cf4f02b13d6e4258c1e9eb311c44c68995117e1c5c2524f57939e291a6a9c1a502a6055c0e98d5301f93d560e988cd124926b60e98511135a24927a9c0370ace1294004899a9357231c4d54f5196f21a645bb4e3d81a638f27a6cf4d18393d3e48c8c4c9e9b21a45b0837916f93d2e2da85e09e933d241b9837916dd3d265a8836f16a53d1e1bc88689e873d0c7a38bf90d522fa27a3c69b0d3e2f9a7a1cc1517ee1a646034f3f862e0d42794cc110c9e300a779c6d50dae0052777c5770b021402751c29d12853a867508b5306fa2cd2750c37506e62cc270ccc150c9e301a709c1bd03c934ae17582ef03fd2bae123875295cf0a7479687b695c73cb43da4adf812a15f43de8a5d053d2b6e3b7874895af16042be846495a700fc01d85f4959f160425f4acb8e26384a563cc0d0c9e2ffa561c1c302e11b761fd889e8db31b7404986d8957f023c04586e09577071c08c4ab781460142559cc090c9e2fea557c11306c12aae18682c1153b0ad43db4a91930e193c5144a8d88c211ec5384a8180e205c253ac03f007a1d4a2eec5dd06a929c63da8a5d0fc9295e0fd8a5694c314942324a5d8f6a0aec3de4a57856e0862522c8b51c31007654a801c946329f45184a2f94f228ba516ca6d145928ae54e8a2a94532a145144a279532289a512caa1144928865488a20943f29d450f4a1b94d2286a508ca611421280e5468a0294032a2450049f194ca27c24f2ca7113c9261e54089869473102c695409794ba025a01cc029007128ce0168ea280a300a4028404d8052)) (q (ReplayFast.packedGroup 6 0x419e72586eea0cb392c3795041a08239b2831c853187d418638c88c6a0bf125482a505d815a03fa82dc2cf04cd00860fa80209897312c7364dd786ee375a82ccc4b0669415e4268c1a98fb1fcc24d8c7d1af941562db85dea0a73e5c58450519cda392c37450498b5a177a22cc4590949410e3038c52a05726244f450178af614a2806d00d0c81194632881530c6540360e18646a00b074c47489249fe303b40944fed848a0d7a080c90102013e3e3ac88669e230c447884f778ed2357a788c3c91e2137f618883c91bf93d361e6888105560eb2785c3ff07fa3132776c1bd0dc10b5e18b8f7680bf017c7a682d71711386644f83fd07fe220c43f86e91fbe0f3429e8c6a85af0b5c697cb7510b22df2665c75919550b5e6688e1906d22dec32f8af514ce2d447a4837d16660b5c6978a49148e29344df897d1a4227bc432888310fe1d643ae83cd079e2dfc5b98ff116ee1a7c2d68cca9a5f2ccc5bd8d65113e2ddc34b810d0be618246978b728acb151c2d242d79666197c57a8ab110ea0e941fa83ff07fa0b5c51a8a3f19c227bc43285650eb21d7434f8b7f16e63fc45bb42d787fa0ffc1fa8b330cbe2bd45588a67110621fc1e683cf1dda27b452482d69ddb25f48024af795ee004400a8013143538664348cd18a622e12665ce290bc21bb42a088cd135b24940d281d28a6321345be42d79fbe23bc815891f0a7a3e3a02fcf4d00be0b5c5b6853113bd157e42c8be48a6338647368a3f13de28d44c48a3b137e301c5748a9f182a0c447f685af06d60de41bb892b174630f45a78ccb0c6218cc0a9815702aa116c37686e903a6157c48f89ad0e3622fa16bc05f074a3d3443a82d70a622d7c5788aad16ba193c8278e6d07ea0ffc1fe8a3b146a28fc4df8ce113de33445ac904316be2d7434d8aad15e20da41bd856499a31a6c1b485af1ba21592298c2d700be3d341b5837906ee14c47768bf9172a30445a0884f19962f5c44f865519a13bb68278b9318062cfc4278ccb14fe4032668ca731cd914c616b83790a62249e80c8c108a630b5c1bb837906d60da402f8f4d0a62213c16b836906d60de41bb8f4d00be14c449383fd07fe0fd41d288751e522b845928e6d146a28fc67089ef0ac914c61fe83ff07ea0e9443a853114fe39b451d8a35147e262467089ef19a21a6c44d8eed160a2b042b24eed8d3626fc1ff83110b5e24ac31886330ad61e8422d8153135b171437686e90a7226b2668cac9161a2e4c59f856519971a5c80b8f4294ff197c785453187fa0ffc1888be118063ca45708b250b5e1a6c7368a3b146a28fc495898919c227bc3188633113615ac3d0845b02a6233c47489b1124a14440e985310ddd0b5e02f83111e9a0f2c16b8b5f15e2298c5568b5d0c9e1a6c8278e6d07fe0ff451d8a3512ae26246708e89066a226c4348b6914fe213c5ac4a7f8b5e0334495863103da412216bc2d720323bb24e5ca49093a272a16bc05f1e9a0b5c42782d710d2020a16bc3110796332c8278a7f15922c345ea865f1cda28d44b98ce1075a227444f857105ae1a94668504f8c9e1a6c806ce6d14e6227a665d00d1e120ff41ff83110796197c7368a3b146a28fc4ab898919c227bc6658e891faa3e1419a8203019a034c825869b0b5e226c318892b0ad61e8422d904f0a2226c40318aa30011413e02b85310dde074c48f88ef209b2134568504b909a2fea806d00d11e141262b5845b189d411e0d580b502b5277e5f28859184119ae33588cd13bd25561028f85055a25541345045802627c281fc84f010540c60098a26924f213c5cf90311695017e02f8927207d410e4278b68a08328fc4f786ec8b1b198c2c6503f96b240f642c8b60a07717942ef80b901f9249e02f902d124d40e60638338a05731a48158c4ca06f0c2442050338fd2309a493c05f2066249a81ac58b0de140ce1bc869ca0631a5c34f8f9717e5249e8168926a05f213c582502d909e3c22815c6a31fbe158c3318f550de100863ce828a803f008c010801f025140a6242872ca04b216458a50219d123e1480ac20318c1403e2dc80b50bc140264758a150f89249e434869d97c2020e42c8c1c80bf18a41888f4d0796017c60a8a9f15d22cb45978b6d0cbe39b451d8a35147e26fc4be897313de3fb41b5837906ee2e8c61e8b4f1fee2fdc2d68e291c4a404c495845301aa020c1d783ad03ea231c48d815b0d42068c3764083810606d4204c1a70dd9020e71280d5202616b4188808305aa0ec40ad891b122e241448f80fd03a6178c7ac86f2810710244c289270106074c34e4fed90d236ee61e8745909a308202fcf4d1fda017c80c874499a30c441e588e911de24746dd8e6d1102199c33488e31f0a0aac66889529b770c4451d8a3512ae25cc81283ae8e8b403c5af405f86220f2c32f8e6d146a25cc67083af075a227444f82d700be197c7368a3519c2227c35186a5113a0f2c1888973075a0b5c1d78a3f13de28ec4ab89bf1a4218a469390130e8a2bc455688e9189a24740ad80d50672171c0f58ffc8e8b26fc809889f0d461a9434b889d05ae35944ab8629062240241b583770e8a2bb455490208e8b36ec80a8b910c161d12813c0d5067140568098629202a405c584902191d2313448e9020a02f182c7ca50159fee2b12804c9bf2026227c3528697113a0b5c6b289570c52) (ReplayFast.packedGroup 6 0x399441b5125917237d2891c02911514486227850e911b03dc4468e32a23f00a4453511d8b5e4472219c4330e1510263508408a22b03ec2f0402980523a46534885b151125fe20d8e9087ab23344bf83d494fb05b453e864895231b4c3204a7d8f660f0a014ca6d222a003c006800b0052289c1b7841b11561b2453c8d3d150929e6515802b90a62a22014c41b001e003400588ab0d2e1b2436986d7038e06f453e80291422212c428884f1456286c53c8a9121d900a60158029073e050a88ec0d31fc1446e20d88aaa22b4454007800b001a202400e51198822445e1ef83baa22b025c006800f0016201c00e511387b20eea888c2e506193c561ff8f14a21f16bc2e3453b8a7214ec714510d83120614712510b8c1217ca884c39b1c25441e11f841306c9441614d87b6a1ff105c691402d805200b487f51038d8e324a880c8a91156202440386c9012d43fe185827ca147428c09450fd893a010c3aa80d30b5a25644a9895b1346016c6778d4709b237a42e38dab0b121a5c32581cd0e19389e2d680d31c4e38ca87dc7c90f6943e66c086eca1ef1dcc25d50f5893a3a7a879c411115543c639e80f51f1943be4948a34a1db16b4875ce3318f63742874c7830039439e2be8646a1cb1f4c3e88074a1c708ac38a835501f2231a870c07100de1f8a86fc5e321bb388c39e50db893a1d6c021873d13e727cc26c50d98f06140a86bc5af0c9a374286ac1670c8d434e2d680d3137a1722868c5a30a01433e22f84bea19b168c38850cb939e2582864c1910781431e1a98c7798ee2582862c3bd05720f0a861c1b70e110a2616981ef0511430621083baa17f2c4c00980111451401e3228649033a152c03a40f398ba24a41a983510e2a03bc07982309fc30f2c32a8ceb866a33ac2e34f81837e045a489c35305b20d5224ac5b7092a178a05cc243071e09e2028c781009613fa00fcf812152017c00f805101723d1c60e40b9874a21d41fd83f51e8e2a645938b9f01722d2c30c86050c22078c1c48ab717c2111c15f830307e606740cc814301da04240828913146a39b432a8c031482166c35d8a369483004c00a803a92272f845f985ad179a016c2f085e30d2e124c24e8a37184e20d4416874881732c9454b83cb07fe0c44372837711e2034c6eb895312b625744b98cef1a8e290473688810caa199c33487bf12262f340218dab0252075448f8921122e31a4823900680a302e4854805f074a3e0443a801f0dea0fec1fa8b971fc201445a14fe19fc202e6854805f074a3e0443a801f0dea0fec1fa80b91e8e2e7c0288b4aa167078c0a6508b83320fca080c19d07e502e602f8f810dea0f2c1fe83ff06221b9408e804d020201740698dd715322b84592895312b6257402d8d47148239b405c864b0caa19a45e68c031b5607340ea870b123e1a5c35c88ef17e6126482448f190b22f82392c6ad1af9040642c88f0817342a4392805e803f3e04854805f020242cc05c805d003e307205cc3fb07ea422a00fc5bf07960fec1ff83f506221b9408e805d01a6375c4a9895b12ba33bc6a38a411cda220432586550cce1efc60189130c4a2f342eb86b91b56007c05c81cd0b9211143868467106a1cb2489cce1164a2b8426085a30c021dec5f988370b5a1f9c2e489291136114c23886b112263c2a859c3fb07ea017c85f90b300ba307285fc3fb07ea017c85f908b9e8e422a85fc1010b7e3e041e583fb07fe0fd4854831100be1b9408e805d01a6375c54c8b2712b625740268d47148239b4440864b0caa1efc6018725179a36ac00f81cd088a1c4438583030b36168441a86bf002a4236244872c9c9f1fe43a5410187f60fd402f81011fc242ca080c3fb07ea216447881008e4b1bd42d1877b0a061c94241883710821f9c184807503c21c44387864b0d2e393c7364fe186ee3f82845cb9f21162d2a4aac75d195504068468b8e803f3d1c592837712b6351c00f80430a8636ac080818303aa309c490875b12aa31a2080c04312b6351c1bb8f471b5604a45cf81cd01da11147598309043102e602183771b5604a40c181d50172040448f48f186ee23c27c0cf81217b212c7d850bb886e35ba7c0cf811e8e3f8a85cc6a917d501460f18389088e0afc1f9819d03321c440a685a300a142de2d08710a16b078c1c4814ca1672e5c8458b42a1631d5446050af86121112856c5af0c6542ae184883ca15342745b350a783d60aa414550238672408c1d841ed83da081a84ed057213942960698128a14325dc52490a0a14724544e850a1875a1e6444e509f90b2306a7d2c1e31f4942767a38c3481fb16b406680fca13728d44c48630a13325ec5204fa587123e9284bccef125942560f1870aa12716b45ac509189be117c24548f991f21ad2847c6c50d823f4246dc0a50152236c386508d9676422e0f183890885421e23784d28deb421c05280a90dea1c42844c1e30c0a32ba843c0a501521c3a842c0370066178a166d077186d09961348265059a027a841c67321031ae4385507f80c626e283ec6370c62055c0a9865318c1409e18883c9204d41ee1e28442a0f321645ef507790a6306a83ac60118a541ce39c88430bbd41c633283cf110511ce239899111cd392e725887e85a30b4416d8266a0df1f0c44040fd81fa1782836c22b1e7d41ae38b82250e7541a623085490915)))) (q (q (q (ReplayFast.packedGroup 6 0x3afc42087e70ff639743df8b1f1b5a0264386864b0b9e18a46cf8afb01ee279c52d89611392178c43584930eb21cdc27e8af306aa1ca41878e0704f9296e6738a090b8a1e9c2b48ca693cf38cc46b89c915fe348472b8de0813337dc59588d11b622c9c59188b3165e029c2df86f51bd6175c3128ebf0ff62c7c05488410f7e39743f385ad15de2a940528099010e021452d80890d2e1af48dc88a5130e11141e28885147628d44be89891eba38cc2f090ad15fe2bec076814f1cc523464688b2f15de36c45938de710d1234605480a7014a2c8c65c870d0d2e234444d87e7107e399c4f348d19bd602a40528cb90e1a1a5c59186f50b5a29244df897d0bc2177c2498dc90c2e2c0c6f48b1b0eda3f044684dc98b5a2bbc2eb85bf0152028c593862510d2219408f87551be2172265ccdf71656029c052864b1b622c9c65c8a471a4221a46e48882997336c44f3c5bf0dea37ac2eb8625164e2c8c05380a510d221941b48755088e3afc1fa8cb88d6f233c4f386b6a36303d435985e08adf016c670856e9bd72c2c6f591b1164d39f66b591389bd72c5c6f58df71656236c73e4deb95de0dec6f551c18a4a1902620c76b188146fe0e786ec84db0d9c1368360a37b05bc1e051bb936e163a8dcc087010a022432f865516261af44c351b782461bb28dac5ad1ce946ce0b786469bc3029c0528de0a363180c37a51af862e407a46dcb0b0d86236a8d6c759118146ae4e78961190146a6774824ca34f05340a580bf0235433e28090cf0a0546963e8847d0f6a160c23251a38816468c0c68c56a347216c037840b07020d0c1af83bb077a07f40c5821b04d610fa8d0c30b1071439e3b590e68bbb211c2ee514986c645241b050f1853a1eea1f0c3e107c601d2636c7af058a31b44a1508f9952016c83985df0bca1fcc42185b70b7243c2839cca900b641ca7d1c3dd02ce067a741c6cf02d6191265ac559033a01d22ddc5bb1f451d462d1876f15f612c43008edd2342468c8478cb5091e372c2ab87511d0646443628709037217da741c8030d82161a3a8c8050ea20b8441d4cb5996a3a0c0e386c12322201480551a3a3422bec3b784b10c02168c76e908f0aaa36d43428cb51d0601d40e386c123220bf46d951a195f61dbc25886010b46423c2808f77199a1d3c40291910d8a17dc0858111009a08f401c508f80361d242f8874f100a423a7a7c6370c6206b40bf8f4ea33f168c3068706a33b1dc48cdc2410e9526061e583d1080a260447151998b1a1ba4376858b030231aa8cbc4ab0e9d465640b9193883222a28c8cafb0026004400a8a2ca31f0c2c42050e78ee21f9282ad0e70c8928465778013002a00445085007889a4152005c00b200d423e005908e9483002c52050e5801643927f7c00b1fdd3f460058fd095cf002c5734ea380163a8a046c00b01192afe0058abe95c7002c571408b8016022a01dc00b0075023e005808e807b002c01e4ad380162b4a01fc00b007d29d60058a748fc3002c3f04ea980163aa24a1c00b12853cb60058f2c9b7b002c6de4d4980163522678c00b19e131c60058c7080eb002c03a518d8d52226a8c5c18f02e1462615b829ea30f064c2225185832e07928c1c69f0dd146062d1876f09f945fe2f1856d0bc145f607a85e10352049a6f1c5e11bc6049a8bdc38708163ae2742c00b007a00ec1878311145a3a144f25179882e340a8bbc617203545d608a8360a2e71e144394c4b989632b2882c80f220945c640588a8a2df06fc08c516d904a1c328b5c7711acd45a624e85b50d32177a8b3c4bd0bf1459611180ed06cd45660219158a2c704541b351618d6235f2899d133049d45760b88644a2670bbc8994a898b6a4572005c00b1511457e3f4889ca2bb1aa42f0515b8b3620da737cd211cdd456624b84d6855b0ab41345157839a3baa8aac6a9113d44062da86990bc102e632f8e288053148c3fe87b4801f1dd405c400d8b5a178a005c00f001a002c014801c95431904542c5850f69299640886d1116100b60d381a9113d00a6007800d00162134513802d10d2003c006800b109a289c4298a2b005222e44598a851542105c880402d801e0034005884d144e216c50d8379005a29928a9c0d3227145461c4914f821a35a28a6c10d0c0a35328a5c42111614526176824ea28f0e240f1843ea28b093c1b340c9819204a2016c029070e1df40165143882e22a28a0c1f103d20cca89fc31b0b66273a89ec46b18c1378e0e68de2a277195444151398b5e19542e3513784821d4289ac8e71262081a7afc22b1ebd44ce17387b6a26318142f9512f85361ef2896c2a107814056102901489331ac424c85dea257227c2b888f8a2531c4c49651238d3238ca88fc7fb0039131e2d680d321a60cd44a9895b00b6351c26349bd81a626f46e94e2f8b5e374c3548e2e953304a44af835480532a24014884d15313a4682c8880805300a474850b3849a1d2a2e1c24d0ea5134e2e184d2952b1fbc4774a6d88060d4c0d9889e80db02bc0ac402980da00a45508a6d116637d253cc77d0e5929a634d889f0c660fd404bc14f077901b6007800d001629e2035c61b216500ae1b48d3c805329b4014911f0056448c20884190836025c3638577001a2b7c0358a99109a2a22035ca85001600340078a2b00d601b445c8a95224a29a442d87e3224f) (ReplayFast.packedGroup 6 0x2e2445591ef115147d620d91f4a44f14c45c288b31f9548961848448a4473d244354dd583c23752910c6c10d8a2bda90fc065111242ac754521d80ca20e441b83090b423aa4678888e8a63214429841118222022a90dc9bf1c5148660e280c4a42f35ac43f5215907e20e42c487bf1c961ba22b2c5730ac9484e5238c54a4230fec18b8358a41f0e2c905520d8ffe2e0a905c1c703920d82904c0650dfa0784796883ca40f08fc6e040bb817605628c9c8092325481630388d0a40708f413c520184961d2a8ffc9cf148e228a8fec57f0c8a070457b51fb83921d2c3a491f98b0202228fbc2c3077531b603285250a3a059c0b7807518da02328fac41915ed47ce35d8af6943b33844c4889f113618c416e856b143947c64288b82a3df1614364880915ed47b629191eb8a4a12ea6cdc61b073e366a8f4c0650f06168c30b901b0e0e0e7c1ce804d21b2140422f8db4a3cf106c57b51e596e20c5c5b751e38a9614a28f0c6990dd1477e2d691dda1de21fa8edc6490c8206440b851d980de1a528ebc0c302e129060328011148129fe53f8bd70caa2fe28eac10701d20532270c4e109ce156a8e8d1d10c9219040c891d38aa21a528e8c5730a8e16a28e7cdcb0c9219040c891cd8aaa1a528e5c23f06bd250e032829b128547261c783c303fa093a8e3c41b20f9271e2d68e8b1092128424f8969138d47160e38fd0a387109c8ce51b98daa469640888a6a33b204c454518985e220728b7c6d5223b12b42f85107861e16b407b80d306da32044b0896719ce351c4a885c70c96378a63bcc77190141f60328013002a0044515504f897e40d627f85010a9e123a802cd3f00ca180c36185f3114e17c47fdc1c519313fe6025827c9fc3012c13d4fd185de021a7d7c1150be5021e03280869f1b019436b8ef3002600448c8803d00760d9a7acc8431eb1007e191801e9ebb16bc7c64e1b916a413a40dc3231eb920661878e1a8d1f206404a881a8d171a2c038868e9f3f16bc83e498187a6260207ec0d301f9007e12b801e9f1b0c447f04f81804a3eba7aec89100bd3d4e01a8f8c9d0f1d5c73a4e3b8a264692713c3112239386e1b68e269bef02748024dcf95163e7a22ac4551ea52b7e2c28ade9ab31c4c70d4b2b900a4672593c80b0ea52c8e1c39106835706ac7fd40218556008258bc2e71ff123462bd88d0962707ec8c44b0b81863e02581c46709f12bce27f85750a052956032801300220054501468394aa02a21a3c0c322dd02a60328011002a004c53a40a79742212c5cf408980ca3562043c0131fa1019e48a89c480cb2c5c3418b17068e2c0c0338af30f020192042c20108ce1cb2033c089010e021471d8af700ce2c4c6fb8b2b11723d1a032cb230152029c0328840960f227c1fa8d1095ff0c5c1aa488787f63cfa341c84d164d0d1e4438347162e02a4053868316452bbe34d864f0dd10d1e1a38df716550d1e0338b13164e22e41a348d39d1a1902443c06516450296210835e80cb2c5c3df87d500ca2caa051c6090a05019658b80671626213442d8b271a7a0da40448087010a2bdc4698b0700ce2c4c32f80a9014a028c59388b906f62bbc0328f5d110e28ec4df897d068e2c0c3048b0b0b5a389471480c708ce050c74384fc910f019c58988b911a62c1c32f8e6d110e2bfc1e28dce9ebb019c5898b271d2322e47324e67916a21fa731c3cb1d213976069836d066935f63518d7c9caf0f2c44045dd8bba38ca703cd47025937c60fd821a9bd70a743db4de784760d7a6f0c01701d137261cc861301ca3ce26d8c8571bb22bda6d7c63f077936b63fd8ce9882222a265cc01b091d2cbe1878354963f0df44354b1b882e3702382c30f0e092bee729889c954b197c43f4a8d8d3e16b432f8ce894b71a8c81a49e7844207fa4d7ca4912fa3f6246dc27d04f607e410f48d188c612f237ac5b50d5237a223fc47f1519026600b817080cf02640338b070dea183c30688d08133019c5838df716561bd430786110c1a2c9c5778b0311662cbc5918de710d602a40538dae80cf37dc595809900ce2cbc46d88b30dea186c59348db81321bd430d861911a32c9c1a38b028b9f227c0d885e0868f029c0518087010a022443288690eaa1d5c3ae836916362c5c5798dc704fa2bec10b836f15ed0c86334888285ef199c23785c480cb02940518065029a052c05f80e880cf019c59141f38c6221fc034c5050f7e1ed2033c0990dea186c5938df70152029c033806903e61d5417b8b1b10021d943b8883d0fc62bcc8b8886b082e0dcc57d42f783e60bdc05380a9107a1c7458b42f781321bd430c8b0311b612740f987550c362c9c2d680a9014a028c3f38e5d1caa1ce434b89f513f61c3467389510c96178c43585c701da0da4063814283e7236c04c86f50c362c9c30c8b030b5a37dc59580a9014e0294420883f0f7e1f9c40087fb1cba2c6c58f849d0eae395439c869713ea27ec3868ce71a42282451189510c96173c2e287a90f4e178c43585c7110a18a4237846b03e60e9c2b4850f015a0bdc1a389af064102662df8df71656029c6f585d711a21bd46d88b270c4a22cc5918b2f01322c6c3b788011d7d026657788d11bee2cac6d88b2711662cbc6f38e5b15de23446fb8b2b1b622c9c4598b2f1bce2c8c2df86f51bd6175c31284c10b5a02a405380a50146)) (q (ReplayFast.packedGroup 6 0x14ee29d9086a5330e246b452978ee2463a94ac41b11514a4e45b881aa5231fa43898e86a51f195431a528d87d60fa403a528b8c8a19040b3851d00e94a2652e8b16a50f090c58d42a385720a8a942c109039537be3f48def15954a0e02684faa5030a64009527f8ea61d2c3b484baa4fb205c454527b87ba0f6c03a5279861e288a93bc7690d0549d62848c6aa4e7102c1af52718ffa1ffc008526f8f6a1eec17587fd208949b65b08759182d32d6608864d180501960328cb48017019400550e580ca43927fbc0651fed3fbe0328fee95cf01945734ea380ca3a8a571c06515c5004e032801280230194008401580ca00523f0c0650fc13ab60328eac9d5301947544f2d80ca3cb26dcc0651b7136f60328dbc9a9301946a44dbf80ca36fa678c06519e131c60328c70809b0194026404f80ca013a64cc065193101d60328074a4d70acc1ea52698a62499e5c2885b1839499603283bb077a0a540b38074a4c71dbc4019261895e1d3292fc065010e004400a8013007e1d3292ec0650cf619dc03a525b8586087a92cc38d1f1140c6032801520613a3e03286d10da63a3a779c0651de61b5c36a80109de7019436b86d500263bcc513525791523f441b352558e161c3c2a885a687c301941f05253858e0b141a1525180ca1dcc27e84f90c3a0132927c5f10bf2182408b524d916a2a92822c065002a41127fdc06506c61d3c7fd874aa49715fc3248cdd0c8249260c89126a48f30d445c8c0ea48b02fc08b4f3383923cca921c2ef0499490600c8017091e01cc10f468580ca1a043428074a47f19dc323523d8f761ed4175829e93cb01940098011002a279291dc2e9053d48e6115875b0e7945ce1ce91729c47388c2f252378af6118c29352358cea1912917c01b0a420a82910c0650a3a01d433a81610c8932f63bb8cbca3fb044c1b351e7841a34aa8ebc8171161449e0df91d6a1ab1d943a5507f8caa21fa7f0c167078134e6360911c9a5f1fa45c048a18f0e3f821d3c04b234d02b65c180651a720bc43f38d2f16f602b45bb8531170a47bc8f38b8910ca1d5443483f515ea299c4508c9915ee161466687fd0afe17e42f88b7f17021d5c8af8b7d16e62924523885910a618246908a0916ea2e1c599865f06ea0e9c5b785af0816044c8ed8b7891430da43aa8531170a07240e281c10be617e483f8b330c122dcc3ab875d16fe2df45a884b70e8e0c2c13d8275027e0834450507f86ea10545b74d399a5e2dec2988b8523de21943aa8d3916fe2e0c3ac9239246934e60328d2f16f602b45bb8531170a47bc8f38b8910ca1d544348d5f23f61d2c3a4922f05da12e425b8b6f1e922bdc5c18b7d06ea08f40e281c110b2214c5998a1b16ea2e1c06280c701b61f8489385890b4a15443228b7915de360489c4d2f815a2ddc2988b8523de21943aa8869170634bc69c8b7f199a47ec3a5922f01122dbc0e283750be618145994d398a622e148f7886510d202b45bb8d2f17061d543ab875916e62d441858ebe9a5f01945c18531170a0bc49108d2f16fe1d5c5b986010be23fec2f94d2f85e248841b48531170a200c57b81c50be617e4302874716660d8c4a2c37516dd02b62988b8523de21944348d39128a02b2450c0c5143502b62988b8523ce2e241fa87e716fe22845bd8fc9170e32745238d21149225f44df91ef15ea299c5c187f917022df442c90d516ea21fc7128e29110616b43e187c1030a239c47e899113aa34bc26285e3015a047c06b4d2f88e21d84003837d01ad22867e591e717120fd48f787e70d3e228452689ef148e3484524897d137e2bd4533907f1a5d47ce0e481c10c8941fe2d6865f0bbe21fc2e385c50dd2220c2a084c50ac2163c159818520fd251669c87e70a622e148f791e7171221941fa8af514ce1d5c5be885910a62dd45c385ad193a29245238d2114120e9c32f90d516f50e9e4fb89bf10fe171c2e288830a820acc0c288e311ce018c4a28991142e11c43e287191fb6113422787ad0e820e9c14450d590a62e1c42c8b7505e2192c32a8b7921aa47f432050d5839247ca69cc0650a622e148f791e7171221a443283f5170648dc3df923b16f634e45bf8b7d10b2214c3e387e116ea2e1c5c085ad22be1fa43898a49148e24ac6908a0910fe22043d387a90c96195428283a716f243545b84d398bae0da43aa8531170a479c5c483f523de47ec3a587491f922e1c9178b6f1e920dd41858b33107e3afc0f18575097611240448463078a0704324888116f234e451a522f8eaa1d2c20a922f011148ee91b87bf0a622e148f791e7171221945c1875507ea1a7c91c8b7f0e92124c91d8b8710aa2dd4529c5ad14a548ee24991e7171247bc5468d2ea4731efc8f38b8907ea47bc5be885910a61f1c5ba8b871702197c65f915ea46f14c45c291ef23ce2e244328b8307ea449c2c4923716f61a7c5be885910a62dd45c3865f0dd2356c6b252378eaa168c5b9875d246b46845a851278a622e148f79126a3cf479c20b8b6ea3cf479c8fa8531170a47bc1a2886510d21d547a48b8324670c2c782523183c61c3a917c7550a622e143a48d67095e2d443ae8b7280db18d431881af00d947be2988b85244e2e247e48b8711722e0c5bd91ef083610648818af6a3cf229c1788b831926479a916c787108148ae6f9835ea4530bf441e51efa44e) (ReplayFast.packedGroup 6 0x4cba9cfcc2b19e62f4255fcad3157d0ed61da888ea65f4cbc60d45c38eea170a997d05526d64e7c99784111b964dcc1fa87550f061db424680150c821b2c35d8697183e30849b88a492702227a997c4111b964dcc3aa840b27461d5499793af258a0054008907d2062464424688b3273a1e1c1b99044a75b22cc51353a38c824ebc977c01525dd4e7e206936aa73b219c60e536b9b964dcc9cd93a3273e4ed49b5939d150213cc9d686410b0a4edc42593c18eaa4efe7c393bd987230d49ddc8b7181d4ee65da8c352526303a9dbc83d085a223a9dacdcb26e64ed29cfcdcb26e61d549db936b273a2a0432086bb275e1e0c3c4939ea76f372c9dacc592767191c540c01500222a0424753b1893a4a729d7c6bb26b14eb6447842f0e214eae02f93a990ca2eda9d1d3a318354e5661b939526a94e36060938ca73f4d0c9cf53a792f621229d2c75526654e8e17182f1273620f29d0c0c316164e340a6539f90a24e229cad39518694e76246849100322a029cdc4ef0a9e12429c8c54f10794d0626f845f091941569a0905523e64e429a0d05523e6004c174808926821c8c0ff5399986a30dc9cac8b318714d069ba934101220bb417481ff002e0b8c9828171031e062c037885d044209bc224539383c201d29a0d05500364d049c98723272a4e64009816d0392190c746851d053a12243db87690ef620829ccc2ed272f0a5c0ff5395884610940095393a68241546e5864103924e462068012a71f4e3c61c43b5876a191a9a1d343186d4e3e5b08c1718322e5c8af8ddf19654d0638f9340a70b4d2444f537585e20ba43db53418036123c6e5807126824dce0e481c10c854d0600b9372a0ab4d049ba932d270a13cc26f84ef090a024c04a842b002e1d5482a8171271a062c42a885d109e02b49c886cb0d764e3a9c8c0170be21c249c7d36126ae4e3c11d83871e7204641b1538f90362eba9c6c18d02e14e1638f9384a71730dc9a1938980be2ed29bbd357187a4ddc61f538799c2457a9c2c0932682006c00b848b00e205c482a4e1597ee30ac70a8bd0a70730849c0c8b51811360e1888d82a6eb1c7c9ba41938292052c0c980e8a6ff1c4c39d537d8b5a2fa45f98b91224a2dda9bdcbdf0b5a2fc29bccba90b5a2e9a9bbc8b918294cde99b8bd8a6eb4d040498dcb002e006c247807126e705c4323536b9b96191a9a0c71f2682213c9b5537193ee4dbe60c8beb182e2f1424e8d58a6d74d049b584110d7621549b6c75526b14d5e9b6935718754db645988b718254dae99f905502ce190428a857f0ae64da68558074a6cf3d244335033a06630ba9b2cc190fd2305a9a0d33f00364d043c1877909194d0638f933f00361d542478dcb091a01cc3b78787012a191c32083b90d761b449a081ff04424d8e42b9359a6c24d6461d8e7b18254d8660a8c3d1de230fa9afcdef18314d764328c26a6b7219461e5359a6aa22cc9abc8b518214d564328c1ca6a7302c73d8c26a6a308ac6f7534f987e2fd434f8c12a69b4ce45f5534b98161a7c5f6534998722fc434f8c0ea68f30e46128def18593dee7bd8c24a68b30643898c16a68730e445a8c0ea683102c129533f8e3e306a99ecbf30d3e304299dc65f181d4ce634f8c08a66f197c604533590ae4cce9948f86a66334f4607532f9b961902996c6d10c824cae2bf88a6a653491c61b532790aa4c9638f848ea647153c2444fc586d20dbc1b1919081e703cc49484011f894c861188350a63f1554232531d80ea1474571531b8f6e1f2c79683e11fc14c660e281bf07854c5e0df80c302350fe6038807307e50fde1fb83f918994c5610b839306854c4e1bd8cf4a62308a43f6873aa58b004c962530f8a9e1554388530d85fe4c2e2098446a6130c2c3b8827aa60f31c41f7867f0ce628e4205816d088211141c481e48bbb27244b085dca60b41547468646a6071ff43ff8a40a60338a42e285af17cd4bfe23a84fd25fb151c23252fb8416480a6ccc5a31b310c7e18f8928a5ab08f496a52f98e921d4c3b5824ca5ef084c1a152f58ed61d2a7b3c1531ecd4bce36b86d5010d4bc60e183c31e660ae4150516384960d9c8b185ef15d54b861ae87529977358c45588a725c2109c214880119764bbe008801ca5db0f2c72b9099075d4bae08692e987120d92973c80911514b962fe911ca5c708fc1b352e1884e10a400a52df8ee2007296ec2ff04e5498640a9260a5b704241b252d9896e00fa969c0150039458e8b1836723fa4a84969803aa2c710a48b14ead89723ab420e841f01514b5e7e8874ea5ab1dac3a74cd5822a3352960c4b9082a104c96052d3896e1d4a968c40b07794b3e12183870ee24b22966c9151fe20d9a965ccf1111d4b267fd8eb6a58f0b8c41e52c58022005451252c3882a02241c0841314820d8a960c01325694afe401880514814af649888e6a5771b5c08a87470bf14ae640088aca56f149491e52b5896e12e4008803e99770924009881519754ace00a8011002628c2958c01100260072957c8071fa1144e28985870a9e1192956c3eb03c90e0e1c191caa557348477252a986fa219a953c74b04961a0a952c2bd06194a8e2ba84baa543205440b8a40a53f2adc0a552218d7e48826aec39b03c6051a377cd5d0ddd4a762d68e8aa5370b841865087873a11042218305032e01d254ac7f11529))) (q (q (ReplayFast.packedGroup 6 0x1e1c60e8c2110ca1c440f188b316d62c7e58f8b4ca7870da443352e39522508c9b686b926d61a5c1da875509161234038854f25c650d43b8934518424d54185883d0fce4f0c5e78c2917ea50ac4628ddf114550d635d86bf0eaa1e44a1a943700264eb2a1bc805283950d660e886710ba3d22a19cc3d16da2e8ca18c37310d54b8e35d8e8d0d7e50c43c88647224e4b8ca0654318c8e449ca06942f84960d9a9b6ca9126d950b63aa9354a8572ee41fd8ba0a8532e5c1fd8baea8472a44a10878728464daca135423a846473aa13c4f309de1c1aa12cbb9185230c45d087e918a9508e3aa93ab90ba4eaaa10d06909164ece2aa864095230ed454893f110aa22ac9738dcb0da61b449d953f18cf236d2548ca9109e613bc9f883b50eaa22ac82a941f90125076181883ca0ab1b443699054a81b00440b853f18d7a1c1c9b5c66f1b6944b60438a4106cd2a461da8d2320d2122c246879100e2153c2aa923f18b22a440b8801110120c0441e43b58e3e0ed2219cc250fd230b21dac3b50ba610cca0693f11d22117c230801b26d60ed42aa875509224e6c3c187890ee61044347912d00de212c34a840d002a4e3e35d8586a25b0fd4638807502ce19d40ce912d26864e3a74fc30f1d3d506e2aa85d3091d4dae38f936aa8330ba417182c8a25b107489653f188c21eec9ba8c49077219240e493f0a6d70ed49b584330eaa50643398411277d5066219936b0eaa1044a0bd3991f0d4dae9b585d307694ebe5cb836f16f94daea06846108660ed49b58c71275e505614a87baa75f4dac21983b518e20f9c2aa84910f0e4e6ca06845f08c2006c748840d2156005442b8585043a19241dc93aea6d70ed42aa849108664e6c3c384f30eaa4dac8e7840b24623074a09cea110d54ebe16492c71056161c00a536b88665034230845f2736504c0e48755275e4dac00a54138846109400a86d1100e161aa06c3b50ba65032a08c77d0f0e122a748c1c91d214f3600993cca81f2fd45c38ba10e0a2d32a06c3b528171c7c6da5409838a2902a03c3a3089110ce38f8432a80b2edc7368b849f1f0dcc7c7540396da2e246eb8b4ea80319d403a53ff97c616b45fa53d1a7324f429fecbe1176e30bc5f98c27170a16b471487130622425a9fdcb891bb22db29e0c09327814fde5c18e6d17694fd65a488c117054fce5f08bf3173e2e148838b4aa7e3161400a506d9bf6219c5db8b69184e41b45cf4433876a174c21952c785e24b1a9d5d37727554f0604a842aa0ab41f4747801527e93a4604981c11d1a1922219c3b51b964e6c6da801908664154324884b1d2207243398c7127e200542c290ab27814fc6339875505e20b8c41e93bd26a943a64328be11c522fca82ac3b50aaa12446da939b1b961d5482a90e903924dac00a93af26e71e0c60d536b85c60bc49b550e9876a372c6da80190866192282ac01908661924748c1c90da2106400a4433832207040b843b58e3e4fec42a8e9127f647cc219937327e24f9c1da90550eaa4fcc23b90e927d54fce83493f69d234fec8f9843326e64fc49f383b520aa229436886bd18921ed4834885527e63a4483e5373a7f647cc21983b520aa4704642928b0c820a54834885527fa1edc512808d011e41f43aa93731bda40c29fed055076a10cc642928b052a470488f87b6a7f710cc1da8dcb27ef1eec1dc8646a6e71e0c3b9882088671c7c2194ca199420042219c3b520aa4dcc42a93f120aa0ed49b991f327ee217442785d1015a10cc9fd8adf002110ce21586410a4602244f28011148241f4962903106c622cc1c3843310354fee9f89055076a4dcc8f993f70eaa4fe423b808f109e4eb44329030a7f341a4323817100de48f29fbd3f120aa0ed49b991f318b602240088a4110ba213c05690311f8a396a9facef1217d4fce8748a269d23005474890bea7e34dd41da53ed972e0dd45a153739b964dcc9f693ef15be19029f7cdcb27654fb617887b4876b1c7c1da53eb944e4eb443253e99bbe457a995cc85265619029f3c0110afa46ca518ca25145e28c45108a1f27b6280a9f2cc3d27aa219a9f1cc31174230a46598b6a9d3f0dac74f52ed86224bb29f0c5f90be2182c58553df86de2e729eec8b318622f8c5fa8c29179e4f6e2d69290a75b4ddc35d92c5002a00449d6907ca7b3207c05453d38a92118424453d196d642745c35359976e2e1418883aea60b30f46178bcd17e6309c8af849d1bbe35627abc7131eae457a469d0a917050ed682a8755076a47cc469930502de21549958641081a104442793590d76005450053cf8fd2228a995ce8d08c2023a469c3b510aa306c1da884f11a534be6978b7e91a747cc99593d108560bc446993cf05c620f4277854f0916006437e875527a54f5e6188ba1170e2fd46148b4d0fd21c1471688a2a7ab2e8c1b78b88a7a747cc21582e3260a05c40c7844906d24e7461093c310d630ea9e8d3cf23e6415420993d10d764eda9e8c3b5279e467c8348640a79f4cac1da884f26d94f36365801500222b4a9e5c14f1b054f265208113096600fa9e3c4df278d234e04a88d2a78f117c25d53c5818604629e1c8b318394e8e61887e918514cae82a930503824cac36888a50d7a4cbc9d193b7802a4ed60088a00a7470b8c9b5c83d18354cbe277854f0b494cae320932b1d190ed66e5936b076a) (ReplayFast.packedGroup 6 0x1cc11094830d764ddc2df88650d39521e5138a1b011a27c41bc886710aa4eb2a42c5810b0a1d4aa41d397048e004aa3fc29103fd502e40c8a2ca7df0c3c5ce53a59e464ca29b9c08d011e022c9ec536b852201d29b1c29d0785316642e940b18b213cc38f848c98b3214462c53418cbe2f7262cc71f091a215c62c876f274a1c7c62c848f00e6029c1da937323664d041ec83bb26c60234150536387b20eeca428ee903f64fbc9cb5341814e4dcc246876f28fd316638f875526824d8c1da80a726e61d5442b91b32682520c62c936b00260a5c8895483944e28ac7788a28a903215c9d253418e3e123c03980a7091a0ed49a087872902086c0fd9112a9031d5405383b526e6215c8d9871f091e4d04246939b28fa520403890cd07b2078ca1383bb01ce1aec1a1843d107a0bac4115481a1e2289c5158ded14494d060539373290a1c7c9a0939b23661e34a40801d21e2082c347938f290552160b686bf0c85520e9cb82392561520635e8640a8ff46cc878801ca72f4e5c009547d8d7a1c1aa3dc7fb263951e63da928110414dce38f8dca814f029c4279372a8ef092c1af5373814e1c7c9b9848ca8eb0f2c6eb5473909e1232a38c4ef17b551be9068bf4a8db2f7c99dd33b186d13be2778c28814f1c7c05349cb98222f3461e8bf3267a272c6b2546b8be2124c6ac546982122902a12c6b90c81377e9f18ddf2849519e07b82d6a8a32eec6198c2b16da2e8c7fa831704561c4ca2888f6a8cb20d422354638fd21c4c6ac8acb113600dc16c856d036a23a44f189830d6a10144628b57003e2dca9aed35d10ca30bca30cbcd17c22fcca2fc7e90e2646d2518c013002228c2a2ecc3d16da2f445c4945b86f2365aa2cc08714820d92a2bc36f170551569cc88d2a8a7030c01d545199123852938c1c724e14cf699e8c3ca4e306fc3214ff59fea2f92665c7ff24e246440098a55258a41f48228a2706e6332aa27c30508892a862918aa0a89b0bec164544b807600f46814a858a462a12a24cbad0d3e2ea29f9c2bf07e54fc629193ef8d7619029efc6450c8e1b4474653c7835a056a9e1cbed1c662d129dcc71520410a2e1d883af05aa0a2a9c4cba9241a39b29b6c54320114dae36983b511553cee0c78f3aa64f2e346f48b98a48309141b3523f917241f28c3c199230d489e7b28b10a41b2fa432f8bd2a3cb1104222839b1d992a466fd897695030c5c5cf428f81522bac53a40a7851e4fc40538093201a3a3428e932689bf16b471940a7814e0a3c42a84de817f02fc01d44dfa7e2372c8f28640814f0a3c9f8887509be0ed43aa936d15221af435d86b91d1a191c42a848d27362a04279878d10ae44b47c391ef0e22078c05390c3a88e21aa540c8750eaa123c246939b150201c42798777224e215ca17871103c6488c053cbb7014e4fcc61e4a91851e4fc49b684df076a1d54548878b0f1a13d442a848f1b9601c432393bf02e2215434b88750da21b34a068857225a49047c391ef111e22a41e282ff05de09cc1b4839b10d6029c5f98be110322d2a548c28f10aa2a4414784df091a1ddc42b938918724ee49134a91851e4fc49b686d11d1a191c42a9195150113be32f8c0a851f4fbc9b5828f0d7e508432284f309de430a147c4df15224fbc14783b50eaa512435d923f0f161e3427a92b1186a4e649408dcb10ba4f0c3db82ef10ce0da41af93df24194f0e17382df14664f0c13952818f6a0bac3dd523f95224fbc14794490d721aec9e384df27324a0491f944b0022004c854885d1435512e40787b705ce1d4aa24d3ef26d6509ca10544786de0dec59a428fa6d61af462d94210c82191427984ef0a3a1c240db818b281a0a3c03a5445948e1b72a21cb9d0dba2ed28f2cdb5091e372c038807323c951065ce8b8306de0cd2a1fcbf517c62e1c4a08b4c851f204c14787b682d705ac04553ef89be4e9291fc77718de4a04834848b28421ed491f8071101e070ca06528198de36d42478dcb00e61eec806928124792a4626f83b5152144b69f7912ca8771d547c34a9195224fe63aa94169523506c3aa8a910ba14fbe11f835f06ce0e349e245d19162174432053eb85fe11029d5cdcb0c822a4635e93328ba315fc74644df8ba24fc426f8855091e372c03886410c8e40343da927115851746a0d8a9109be1d542e8900d0a3a372c834941109e64eac9c9c1dd2199174654884df0eaa17443ff92710ffa004c962907d13ca289c9f793f9116621743c3805f27d6509a2e8ca9109be1d543da851d1b9641a4a0885d110ba13bca1d9393287b4ddc02f543b976e2d545dc8b71177650e61bc8caaa86b0f2c1d85393a19a42ac9c95423a5021eda8f2c6471586005c91e429382c205ac03a829301153a5674a91e4a5c70d841af803b048a290226fca91076a1d5497193f126da508c27984ef0f0e21542478dcb00e2191c89384df0d721c4444781e310ae10e41b0943324462edc5cf93f387f64fca8a2c3fb171d137e97193f126da508c2798855091e372c32380710ede2a449a2878709be1a5c1da8755228a50cca1a885724462e1454b8ae1164a2edc5b48b9f184e2fcc5f08e9506d60fec4e35435a24e17d28a2d3f110aa372c323848f00e22b0c00b81c3224e17d437080952289508e971885509194db632088551b954b8e548875526da4dac97184f309de)) (q (ReplayFast.packedGroup 6 0x52992c26f0aaa118438f848f014e473c33a8dcb0c92006424884f327364c94997c171036e1c3a992c71f0eaa4e54137855508c21c7c05391cf0cea01d41da875524f60c24914c44106d221ac60e42fd85fa093a884c6750e0242bc03a50e98e0611127c3cb5904562e3a776c30924f6111422081e30745388e40388ac9c2700fc01d85f695430c2493d82c8950b1d9c3b9849089171de43c1849088f72d9c6128b9d04564d1a17cd27b077d04de723849d1c45029e38f8c1b014e09bc2aa87790f06524a053c13704de11ec339867f18e2029c2aa83b50916214c17c93bd0df31b44369927d00290be63c68c35277630e436886d3002a0be4678844522121102245c13728750bf617393da826f0ed4137847b18e2029c245949105fa19cc33f846108be155438f849109e633c422284411c2604dc2fa448b891609bc23d867318e215541da8cf10612111462c8eec891709bc23d867318e2029c36886d3265e0054404922888f71d5437c826f0aaa118423d8695033a065c1da848b0d9a4ddc38f8aa08917118423d848b014e1a5c54286d10da65042542c75526ee4d549bb875508f21d94a45447b8eaa11ec37ccdaf1f0d11ee13785550df2029c35f8461076a1c7c23d928d10bd122e053801b04de18e41da84670eaa31246328a8525021f9c99f9491002a06f4230848b247a0ae415a844489171b4c34b864b052a31c49bb9361113629244df90e888c3174c13740a784de0ed40538555264a18ec862925c84df122c230826f0c81524e4278490a9231b2c3678014a67f1aec35f8014a0ab12745e247238e46006c10e878f08ea4152137c26f267d51ce5ca865f171d4d069a08c0ca8c32f7c5f88b9d26e320645a4532b87b20e5c937c3bb05be1102391c72308fa415693d926f00e92b0e181844484df122c230905504de1e0c3bc801928e612440388ac30c8d4156137884b04de1de42458461201a5184610826f0ef241549959381183d4156995826f0eda1e0c3bc848b08c22374a39900d28c230849cd864702ce1a5c1da875526e21b2c00a830320aa20f41dd87e7078a307ca47c89b148e3484a43d33711054dc6610869726e229249b2889aa8e7213c13754618da23a7400a532b8916118435f86bb002a4a0435c826f0eda1e0c3bc87552656213c37e8697060620f43f3934528c2211c5e28beb1cea305aa30d345289b2f145ec8beb2762305a995c779109e4e6c436871084df122c230826f0c81462e1858387087d09be2458461003209bc9958647201a462c44753dda7ba30bca308c26a6574cac6d7826f0916118400c83b50c8e4034561918b28e6062c23d9376a7bf2f842d68bf2a6570ed4245826f08c21c7c32380191586062c806918b1543110c3aa932a88f71aec2228303002909be13783df111e09be245846111ba191c0b3900d00360ed49ef8daf28e64ddc9d6830304de50dc2a786fd24f61112137d48728e64ddc35c801b0d2e09bc23d847518424f7460e447b9b5e4eb41818aa1076a49ec1dd426fa90e006ca3993ad1b5e0c0c1da847708f61e4403a927b289a09bc2205487a8e6006c391847d289a01d2a39cdaf0da21af4a08544da75a49ec9375411802a4cbca0f53e781ee2cba9edc2e105914e461ed926f851a51328d9cc17178a2fac9ed8bd8a23316b46f4505585be2a8262cc5770b0a20f2550c28d05d64e4403a4a1b94921c4c4fb88c491bb40345509281002917465c18bf117be51b45ce90ed1691122e99f848b0ef21e0ca39448b814e0ed424585d111ba286c62c4dafa7321af49944c59911e4e949cc48dd876a029c24585d111ba286e4f3854924f5237676a888f11ba32145138a2b116613d451248dd9daa36bc8d9900d144e28ac04688b9275a1af451445d18916029c1da85d11436237450d83b5014e122c2e88fcd290e0ed40538daf0ba1286e50d83b5014e122c62c85d09f9b43c431f936298b3279c2a489e70c7e0f0c14a83dd00e9286e24580a718b20ed43aa8ed51f9a50442a491b3144e286ca1088669f9b122c0538c59076a1d547e6854924c923764f3854913ce18fc9b183c3052a0a6c03a8199003a23749f34fcda36640349378a271f42286a4f3c647076e1eea46ec1c70189174624580a725160a541da85d089eb1fec458448b814e523405391191f9a191c0b3900d0d2e4f7c99f848b09ea41540f3871f18b20ed4233875526ee1aec35c8013052e0c0c1dd83db00ea153c41e87e71fa2279c12b8787184230744598a9b15ca30a45fa8bcf170e30c49488e47093a16e42db89fb1186269446e84d726260112a44cb630fd22d929efc71f285944660539055076a44629d5c5ad1ee94466a4482910ba30f6c1dd44f589ea029c9ef816d20aa0ed42e886d125ce004a2e8c3b50ba113d605393df02da415438f848b076a1d543c6878b09ea17443688013052e44649ef816d0ba21b4400982390d7a059c99493ab090201d410482f904e64cae1b4939ca0ab029c62c83b50eaa4cac7e691b3201a289c50d808d28424154433948d27594156053932b1f9a46cc04687550d7a4154a46c3df111d522e9ae9360a9131904322854902ce01d2a43d1b30039508601d803d06d20dbc1b28a2ca0d305b41e1448b8e3e4cfc3b7848d10aa1c7c053933f0ede5084834900d0eaa31643b8848d23660ed469194870916) (ReplayFast.packedGroup 6 0x2edc51a801f270d290e3258a430e3e30f45b68bd127aa365a38fce951bbe3d2438f88b313fa30a45b58ba128563d7a6efce95184e30bc5b48b85173e2edc1b58cb304560fec7404a43a7ca377c9b38c27185e2e145cf8bb70fd20f2c52144f38e3a13ca992d27b25a10aee1ed82bb07754ba6404830305e54aa63688c92a46b2f3c24e8bf4a453201c41e44f390a613ca8fbc3c305e605b400951d98a4a11943da858328f1459e878829d03fe148c3db82ef104132fe65f889ca2b312a423251478c8a19040b3851900e944869cc8e649f1f05bc64290c5077a192492e906f033a152c34a4e2382da174e86285d29c2b41bc27b44f389e64fe24e5c3db1dd251fa2e9c00b077913de38684f70e1513ce3aa84f300523c4c2e992c5187a38540148f13258a05b42078a7d0c8a0ef4862819d2639174e2798f1300521dec2e989cb184e2f3481886bf0d9e4ddc6088bf318761a5c42c8f3317c20f1432f85ad11063c046f449cb8ba613cc3be875510b6272c70ac6bf1c45272e0148f13002a004c0088af7275a3e844f845d389e61dec3be912110b600a4789903102da309c70a8bf31f1e2164322864917c214742d689cb26ee41bc20785d2939700a4789903102da192428e91470016488493283f51395451e14a8aa09f1f05b452b87bb228e14748ac928a9c2b00a4789903102da192446888591f1e382c70a515994ae451c03a819d0781451e16183c0a0630044818512190b644263bd877d1cca22cc8f78b6b28b62f3a87ad06f251542469ba8ef4a0df19c4a004fa98c0a48c27c7c0291e2626940b6864911a217c42fc810b0c4d3c4e9ba8a849ddb47dc10c4e8791a217e270aca85134a05b453e9235218a4c72542c7ff1285269600a8a4122cd13ce3bd877d0eaa13cc34b89a5185630cc61e8b6d0e262a149bb86bb0d721afc96283031c2a21647fa4e1598562f445fb849d1bd23a1c4e687e71346322441e8e1510d6162412e84d8950b26945424edf88164ba2552c40d158526964d284f30d2e1dec3aa885927ba4d7250dc3d120dd26963aa877d0ef613cc34b86b926ee216c42c8865152e2b845928c2717c22da45e68c3b185e2e14608865f0fd237bc44d82251492291c52689bf13ee34844f7901304de2a9478f8fa9092e1f0c63044f390b213ca33cca1b148913ce3bd875509e626949bb935b26ee4d4c43286789d3f1fa472a49a590b613cc9bb8755134a4d6a476c2030626089447649a589e64ddc3bd877d0eaa18a474f8a9715c22c946138be116d22f3461d8c2f170a304438987e90cbe3b7c5cf840b1dda27d44fd8c891a4228244d289ef14963c7c926888322be226c7ef87c10f8606d44c0806305aa26c47c587ad22422d2c8ac850e9ddb30bc613826f1596124c11185f125d6189a76fc36b061e08ac6598def13ea27f435186a51a4225a478f924d06a21f043e18f129d3f1d542798e23a6ee2192485c51f00291c8603991d88cf32f845e68c2f17e64cf4a2f44f38ef61df43aa84f30cf2242c51b85a10c8a059c3908074921719e4279877b0efa0e943aa94251c46141446885f901da216c8f7890b185630f45e89313169d242e4858a9715c2309c5f08b69179a30ec6178b4b0fd21c4c1bb804301a604a4486891119ce282464487a70f5a09bc565906b10ee1f0c14484972026231c4a4490b916630a45e7931316991c7e45993e28cf313cc3bd877d0eaa1c7c51b85a10c8a059c33c80748e3f13cc3bd877d0eaa388c42d942511a2191437286290bf203b4585890b0e3e30f2485c34510ca2c946138be116d22f346178b8516960ddc02180d3025224444858c8919c2518c8af4e238c0a4252542c75526b51c8e3e18c6a8e3f2db49548b4e89e71dec3be87550ce219d403a871f09e61c8642d85d307ea102ca1993dd11261c845c288b3170d1c8639088b31e9230a46188b6b179e2e845fa8713061e43d2390cc2716d22f346178bf3173e1c4c24e8e9e8e3f19c433a80750ef61df43aa84f30cf3216c2e983f508164d9c98245d3861249ec7768445228e077486283bb278a0a4415b82fd06cd13ce42d86710cea01d43bd877d09e617c446883b50e422a82279c6710cea01d4184927b22121c04302840b280d11865168a03144e3e3c4f843e79dbe220a1dac64902de0a44146803f0966122a137cc271ab230ba053c26f0aaa0f9c05385d31509029e1da80a711561182245c01502da1922230c26f264a19e433983e70aaa1d5438f84910ede4efa1f3c48b1096029c1da88ab08c21c7c6e5826f0aaa123c053848b0c9219fc6388019076a0f9c0b881b709e61e34678944e89e7118438f8dcb04de155424780a70916192400c867f07ce05c40db8091012631c41da84f31892319441582b9088913ce9cd882321550f9e38f826f091631c41f383b50eaa0eec15a92288917118438f80a7076a122c79191ce8917122c230826f0aaa1c7c248848f003213cc9cd8dcb014e473c3248675265d122e230826f0aaa1c7c2488e230f12122c247939b1b96424405383b5239e192433a816d00ea50543478587002a4cac3914e2388c21c7c1378555091e006424884f32736372c05391cf0c9219d499783b504de1554230871f091e029c8e793250cea01d46e58649092213cc9cd875502da388c3c6927b24620c14220839327ea3072711ce231b46))))) (q (q (q (ReplayFast.packedGroup 6 0xef237dc0c90df6307258fc311125128c618187ff241120be4b083508df71bec42a86fb260e22cc064875526ee30a45188791179e2c7c6ea86970d721aec35f8bf520fa20bc61893a31c8e04dc64480ed14962c8c43588a306962e82417c6bf0d7641f45e7830b0cde4d4c3ff928d24122e1c9898b4d0c220e6c3888447105e4dd26ead30711664ddc37d8a31179e19bc614885d170e4c4c5a68dc18c22425258fd30711664ddc06486fb14621e4418593dd169a2f3c614885d292928c633787550f0e168c3068b6b163e1c4237dd307116e032437d8c0893cf1f24014945f111e191c80689e725020fc4a0646fba916385434b947f01924c1c3aa88570d721aec35f91ef278a3754678888b0b42029c2ad85190df61e44518830b258e20f47e88dc12456078c861522b861642dc223839b0c491bee35c85a1014e156c28c8acf0d7e1aec34b87550f0e1bec9158dd916b148ae85b86190b42029c2ad85190eaa4a0c41e9497088e3f4491593faa5070f14181842d086e00440098a1125665164a0546fb8df6078c9414dd5a8fe522c3aa888f106237546a453fb8f0e18641d153c5a6a6517270ac0c9260e22dc604948b28fe191432094991c2a4fec468888f07be33c41f891270b4217e451b4e15a932191442b87550f0e168c27b8e150e0e078c0ee87db0c02223c9e28439085e0d84911549b8b5a2e3aa4cc7dd07de223a9fdc82f27f63522a4bc5a1014e156c41e92c70a2a208aa4ad313170d2c7e0f18b1ea17f005485f5493a4f61034222547f81924c1c45b947f2917032498388b3183d51fe3398c08a8f3005c07354638726084c139545f8a3a51763e492caa8b70e1ca27cde7155e512aa19cbad06222deaa16c0a1013a1bcaa0ec85d170950465e28cf3182d501e2059264a8030c2c1c9928d08814d4e2d093529c1b17342e280d51c194fee837870d031619129fac02927cb4f9400952b780364ada9f2c7ff28454f761cd93db83c611229dfce13020e17ca9dcc1dd1b194eb628e90f0a4333e3c90c8010a72b14940148f1309154e1e3f38c9ca6db059c324536784260b22983c0c9285931c66388309260d4d860b78f8f1a5a0f0c367829b00214d768788ed50a3a49ea9adc7f309421ce29aac52522b1499693d9264a08b00448224ef5a4f63bd29a9c7cb014e4d4a70ac07503c238529a9c7cb0a3a19c42ad432187a60c826f8c2b71be14d1e42b8b6a8bb326a44cb44578ada176422b84a2a65f0e041af532b83c63662942c5a30c021c1a8cfc66f233d448620583baa2132d8471a8b96a1c7044c839c4a9007d41b69618360a073168403a4ec197621fa45d94ccb941a292a064c853019113ce324819121c9032627980c918692676082803a8d6b2e741b98b668a7717e427485f289e70324890426f96e60dbc5c6425996ea0dbc5c740c98192216c3be8c3d0eaa4fea064c85b09e609bc3e380290ef61df455b87552212309c61d8b69179a2e145db83cb287a0c4483686b5019214ec5f9849d133a255c4be89f7265e0ddc5a581e304b2224c2ef85ad11e109661b4849d1d821cfc07682592072050a4cecb85176e0c44014897714924d641d6814f04fe1edc3f388290ffe228c8188697082a07740e58cfd0e1e0424312453b970a2edc1888bcd16d21ae48a6932b1696254c4ad885900860ddc4b98d4717c24d64069814f025219240768e8681932e145db8c3b07962da43e3802907ea225c44a80c917e614ec1b483771696078c223844306060c241f99031031e1afc942453b893a0c441e58b2515c22a5c83989bb12a6267419a885917c23f54066929d0a764ee2064c3f5170a0c445b48b2515c22a5c3e380290d7245349958b4b12b2256c0218377134632246a3906b01921cfc11184d90b1233541b39031260650724f1c8cf1372135a064c4930936125c2fc8f0b01da032446146b5976e50f43728b85062230ec1e58b69184e2b8454b80290c522e7c11583fb06d63cfc4b089651bf635444ba8c89149232b419a9359075a080c057827f18ca1edc3f38ccb0e7e228c0d0849d0936125c35a88c913c541b65c28bb706220f2c5b48c270f26007c348895713ee41b49958bf3093a4cbc1b4837716964d1c3f387b721c60d7c6ff937520614d1e5c28bb706220f2c5928a97113a1cfc52382591a4225d419c94051e9a22040c3936ca65f12744d08957137e0c441e58b2515c22a5c19a885917c23f542d6853b019a4ee4495532ba29a2d2c982cdd711e141b65b48b9f06d641b2348c97714920eb444e827f0d2106a60d981a8a1c707f4899505b87960c441d64f5f8e2e438a740c37906fa2cca2c8c22920b506a60d4812a89af135c26c85390b21377e111835e94871acc451426f90b609ba38fcb5506e62e2a137c75509e61df43bd8a4326ee09bc9fd8c3c84df1c7c1378c3b16d637645c3426f90b209ba521cf5f1d02290c4328c27185e2da45c28bb7003e50f41e5930522be1ae4523864512ea053c9ac4a439486377c9bb866f28ba09bc61d8b6b179e516c5c3426f9166309c6178b69179a2e145db8be10fd20f2c188932b121a27d41378e4709262fcc35c914d0bf22d2c076804301a60ddc094532b9aa2288c6eb85ad169645345f94ddf9bbe3d7e61e8b6d1f422e226efcddf1d0330ec5b58fa1170d377e3258865184e30bca028b69170a) (q (ReplayFast.packedGroup 6 0x3ed2a76d4eb29da1a52a75c55929d553b60ce8197089153ae2a88840a9d3307c5d794e780be539645a8c20a1fb2ec487e8c28a9c73aec0a154e1978a176e3ad8b608107020c42585daa293044c8a454dfa12e17122edc083109a176aa6ec713203f407c46245db8bb6306aa6cca35110952c6322864111a24f82a3ad4b1169951962ac87e4a8a32f945fb89bd169d27ce18684468e7327cc39c45db8bb6020c3bc8c16a8530ddc86950fd9856302c45a805e8bb7020c3bc85db14de30840418779183e020c42790fca28b0c44a3a50fd81061e0c8a28d4d0ef21e145e28bd9175e2d845f5885116fa0c441e590fd16864dbe9b793a4a1fb43f46eb53a58f061e1455b839f03c6186c0a5870f234e0714a32536f87161e0c3c28ab703c6186c0a5814d0e16041433a80e8a5c707e401e5093a1262d6a8d7d2c325c52ef65de85f2a28b020c3bc85db14de1e145d78c09116a017c42880828bb7020c3bc8c1f01061de42ed93a50f0a30845d78c09116a214402f4a4b8032045a2edd3a501061e143bc87830eaa3534525884f17d6305c2ed8bc507164d1424e9145118a27ec4a88bd90b5a3da42f15145893a4d14a5a85ad1ed2377e6ef90de8bb7176ca1494509f0f45145d34a4b8eaa020c3c187790f0a4e946a6884f26de292c5f54d4d8c0635345dec5f111a24922525c3f51496176c60b4a4b882610549db45db8bae4d14a2894d90bb62d5c5e48bbd174a2e342d691af1965176e46289f513fa32244b48a4b1146176c2d689cf172e0c5c5d745db974e2e3c7c3831706b2176c47b54d9a96a533476087e90b5a12745b294d917354dbe041877926de2fac3018d4d0be215ec92454db97ee1fa45f7536fa74a020c42787790f061d542eb934518422f645d7936f0b5a27d47ad8530a9a734bc5c454cd97921fa45e854b7a6ca3082a5acbdd0fd22f92a18c6710a2a19029d2c083114e202495488ab0ef213da041c6fb0106488e53788a71156204c40894b4a1630af416184449b1752dc9d2478b915a369485891c70026004400a8a29117240c2041c0830f16362ca66478b8f163dee3c3878118351e2e0418d8b10a61e2a6c5c6fb1b1622ac6d2841b192640c26c5c6fb1b3e1beca6980831b4a362c64988ab083646426c5c75510ae362c8f7479197ea22e45f441b7974222e45ca40838df6534c04181b71b3e3dec3aa8791244622e4a6d8b5f28622e52a6dd32b2825488e5d0943116d51e4637d80831b3e3dec3c8875510b6488aa4ecda521625272a63cbb911722eb2a54cc0b117230a2a4fc8b918113dee0db86fb0efa4aa4a4f453b8b4219c451b43a78b424a320dbc08329a61bec3aa9329036e531c6cf8f7b185a2ed41d38b9d28622d9a1d3cc250eaa14ec5ce886b06d20dd45a4861903c60e9a7bdd4c5216114ee3898bf1173a528c9bd8f7b139227d42f194a910d5020e6178c35010614eaa11c36b170914eea6b8b690df614ec5f98c270e262f842d68c1d0df614ec5f98c27176e1dec5e6849d2552508c5cf94d9862e407c91c54d78efa3072a63d4c7114d06de0db88590f15492632092490c91535607b837106a90b2610a82c89357404c4d554d39cca529461a50c781f2033486354d18832106c81851df8cbe477a7ebcfd717e5533e2bf8528a99b214c3c654cb831e01d2a64cb8f16de374459a54c799fa462469f54c58126024440e524ba1ca1ebc33a924aa84f41bc32052b7a0de4884320524b82c2190a67ec583249513ce3908525238213cc95b45d58a46297227bc41b276d06de3378cfd284e13dc0db85d4a9875164084826ca98306ec0e2814aa97f0e4c1058342a9474deca518b9ca97b106445854bb838222c28e3c419238d52e6182843ea96f1064a5ac41b271b005495845d58cde33f4306938d0ba952ce2ac8640a9632f8c5fa8dd3170d508ea1188ab085240c2a11c42711554eee2128f8f01154d4e3fd87c726a64eec3db94232156507c14f540d836e062ca06549da96228dc32085a10b365272a58d06f0cea19c43ec83091a6a3872a57c54b0c9152b642d8b86a9530d3439e54a59cca1beca5486fb1cca106c20c94a4a9573cb401454a991564b9c74754a78852109ca52d2a92061528e18b89cea93f22ac743c8a70836527a29dc6cd0a763a1aa50d4a1178914ee983853b255222ac4049408a943305c5ec911917d5527e40493b780264eda70ed40d002a3872a4ec90b0a513a1e3669307255222ac4048e87134952664049497884e22a2743c6cd038a0704324853b1d0d525635e867529170784386547b8736111a9ddca6f0da216929a9c07100e651ea46ec52511b94ba620c92e8a60f1b3445350b188361b4c4565083820e00ea37dc6fb18720326983935301921bec3c5878d186a4eec8418b4910ae42c45c148e191c2264a7a0c6b91e8151fe96e8b82a8bf2dc41bd8b36a8bb0a548de540b85ce07f412a4f739eb63dca9fdc16f011d420e1cd804b0ce6078c30c8d9d09ee420c35d86bf234e4c3452053f9908e171a9e2c5150a3212fa96ec05d1691278611c92dc8cdb018c4f0866c9c070dbc70153538df64fe2941c6710b3a1c1a37dc0c90df63082915c0b301b14826447844903be352218fcfab063e22fa861c7cb275942561ff88a29fc31a5c35c81e117e611142d683f523fd3f4e0e48fd29c2b3f840b38dd585d2) (ReplayFast.packedGroup 6 0x3fe2118c0e717c22edc1888bf30b5a273c4e4884912f624a44a98a35137624ac1e58c1d0f16309c04188bd0f8e29bc61e8a4f04623f8c5a5932b179a317c88c4fe381a625040428338846329bc61e87c700522f845db83110b5a273c4e488f7191224a44dd8b25152e192c8378dd306122d2c41c932b0fce1ffc5e69031093a12640d087411c52404c6ff846b04622e7a527ca49176e0f2c1888ae1164a2a5c19186291102501419091610d22199c7b58f0b07fe0ac41558919204522f63c580e717c22edc1888bf30b5a273c4e4892b1492282c424897b1252254c51a89bb183a309c5708b25152e30bc45e8c3d0fd2293c7f193211696078c995870d179a14ec2cd849d223212642f188970d66360c82d814f016a0a1c142864311e614a422588c6a6430f2c18880d31ba6375c19c88770cce19a43d482a9050e44d27f1c78b01ce2f845f980830646192c33a906f1ba61f841848b4b1dfe20e40f1882327fa0bc4233844505861cb2527c3cb11020c848af91610f861f047b548bd8f16039c5f08bb706222fcc2d688f7191224a44a98a3513760f2c60e86e5184e2b8454b832311224c845cf8e5d16963f8c995864b179a4ff4a4e8883093a11ac3f388bd0e82404c527822f11853f8e0f19321173e2fcc7f1870d179a52742bc882d093a5344223923907362da2a8bca0d11ed542630c81db0e15529e2418074a8fb246c4a4904705154c86a5388aa9fc7168c30c947c8f17039c5f08bb7184e2fcc0418fe3186a30744298c1d0e2630bc01487c718222b845928a970c5230ec2c593770ff61e2a2c5c65f07961c5c38a83110b5a220c6b58a3b146a28fc4df897d12e627bc05c95192026119c45f88c711861cb448f898d12360804a8485391eb211c42f189030b16411c1fb8d829fc7039c5f08bb701064c845f98c351fc6545a6b8c59f1ae1546606a86610b8d545e60883110b5a30ec9bb83cb0cbe369449494df1b3e26ec51a895308ce2e7c6e9888516961efca8b8cad04021cb460e551786d20dac5b4830b1dfe40c4a68951583b2111a9c2c0d50b8d4c866088bf30b5a542c7da4e19916a3862472c7f111c94bc6448938487330e0c1cc4fc594823f1263bc30f18ed452600b9148a2c7109c8b152938dca4a4a947c1c925e1468e2d7928e87c70f8c8d14d6390164c1c8b88d63114e1b5c99054c39016229c35e86c711520724990c0890ea602a417487bd26ea153491b4f6586a603ec07c93209c333d9470c51999eca4662472c8b511c9485645a9214a6a700a49a9521982de48627acc0371eb10e661cc94c29f8b021c7e24fc990ae3f22546c8b51519007e448801e93bb12844ee51af870246ba9d2d3a509ad49be206926ea74306fc9d05163902e458a978c09125e131b63d88c6c9f1b1b547c6524b8d7e492a550c07315414c46389931095df22d457751e18c9a4782731c3111cc5544e364911aa8c70c14a3148ed8e2e23b2a88c7dd215550d61889434a61b0e1c9864fa58c0a3e927f7c24b1fdd48be04a922e80cb0b1c032550fa5525436a6888aaaa170c4432f90ef1cd93fe61cd8ff8aa1316b46e886e90de61a840e955078d3e3b5aa82c42913c900a63e38028aa074d144e752058be648142fc53c3a7862e62871c6070be6438c2f85451a8a22e22a80c8411dfe1692073c84b01cd53fe19a8b1f12a5039e42680e6a9fb2f5c45a8be49c5b38b416b54fb97961d6c5b354f9850e3802707cfd104f516e62dc8e0e9607124c5815471a8e22d146b5ce6d1ad6374a63bc0d306da31da9e5cbe517ae2dd45c78f87167622d46648e2d0e094a0630d908f874221ca269c9571342134c19c4903893a16b44ab897d12560ce488c85e30e2a1c5c06681b3120535369408b130f75039e60f80e71835135e30d839f10e50e5e249858909f1039e07384d706d22f641c591e9072e0e7c6a68e95175e2e5c5f58b7d16862f1407b83cb098d3a1e40489e489af2ebc073808310e6186c30b804f0dca3a1c26b88510a623c1c60b83cb06222a1c5688b1517b236dc5a18bc518422d8424e875b06ee375c4de89530c9625cc8478c5f8c8a225c9e544d781ce020c4398e870c36185c02786e510a23c1c60b853107960c445438ad117b236dc5a18bc518422d842d6849d0eb6010c6eb942906ee27744ac895308d6131c4d1892901e2135c38b8c5e9e0f0c2c13d827d03f2496c10f8449058a3c1a791c8511d293a1e79192a91d0d53de4a98e3681cf306c07388a7101229bca79d2a91156106c8aec011002a476ca6780710a9645729c5c397073a4e2aa78ce9517062e745a493f707960db4069905881cf039c60d54e98c3a012c8e791d10a054e9e9d38eb481cf2144073839d29d10636585864481cf3024a79818d01cd44b63f38a44831b020c43986070c8a1904a5888d10bf20454893807100de3cec2098a410a4615fc2b987e3106d039e04194f310a22184322864101ce4cdc7da40e790c2039c7da8ecd1842053c45a8baf0a6253c418883cb1cda0c2c51a844712e60fd41d740e78a6221847da8c21175e22d40a7805f06220f2c736830b146a281c4b983af1d6a0fd45cb8dff22590306060818d01cd53ce4288861010653cc1ce94ef981253bca7ac05f175d53bea778c20a9e753b418594f2a9d353a460454f3975e53c6604885100be308443094ef916a))) (q (q (ReplayFast.packedGroup 6 0x9f413c82e104a903f605a8530819327d491c40b5816a134c5f08c27176e162c35f86bb0d7a40c461e80c901fa1c4c60e8c2f186a08ce18187c70ffe20e207ec6bd187a03241888bf30b5a309c34b8f5b1fae27245058a3b22322f3407e8c350d7a30f435f86bb20620c0c2d18ebf10821f9c6a4888b1fc103f635e8c3d0d7e1aec8188697187630d41e585ad1eb6272488c8bcd062224a44a98a4713ea0b2c5708b25152e0c0c2d18ebf10821f9c3ff87bf114630bc44287a907f60ffc333866905020a1c47588e71ed624e448284a126b603f43a0833904b608ca2c5c4d3176e309c5f98be1016a18a43bf8713183a30bc5188c3d0192214c3898c2f183a30445708b25152e30ec9ab8c350f8e162a518cc1d182216b45db8a970d2e0c8c3698e8f10a630ec32f8a31265250148289027147528c640983030f8e3ffc9a9477f89a62edc5f08bf30b5a02d43bf8c3d1f5a304461d93572a151dfe3688e8f29a24b9c61a44d3816a134c3bf84f10d761afc34b884b1b0e30a41e58c2514aa2fb45ed8697064638fc1818b4510322e641c5884d08264d1451884469b0f212c4228f09211e415c1918e3f109a013c1918c1f17d62f145a183cb223227246a88dd71b0e2d82847c3231e0e415a762c39d1d891dfe3bf884d182d377e3c2908e8eff02d426986bb0d7e1a5c3bf8ba713ca4de45d4832321fa2e9424e929d1d2a0e2c209836106be03b411f8ddf0eb62d5287ec3231e0e2ed23bfc84b062202d426986bb0d7e1a5c1918f090efe2fd42d6892d12a244645e78c371e0f38fc3c18f068eff1afc35d86971e120c4487e8bf10b5a24b44a8911917960f2c30b93210efe306a990c4d710e60e2ca3050fd86463c241888e3f26421de43c190fd17d54c861888f0721fa45864268beaa1fb16b44968951109a5282783c6170b4645cc780c04d219d38fe26b81e3073e186c8118785156e469c0a6814b020a290407483030826461a6c3c78518f30e747839172949f1e0c2d18d8689a702d4269884b149e2fb45ed8c0b1762210c34b832309de30a471f8c2b21fa22d4a3890511cda240c51d8bc7137e25f405c84c30bbd293e42584f122c2293c5f89161149e0c8c9a1805f17be1a5c63c89031e01293e191884b149e4e243c19023256e4c8402f8bf717d222d45fa538990961a5c780c84d183e308499b8c0929420f2c45a8f0111054c864258c79909a31e295bc39d06163c1437081c91e0531e660f8c21266e30245a188b51ad5293e4258c79149d458636886d322c21c4c9c6919d883222a44098c2ca2c31b4c36891931da1409e4df897d1eb2177a724c83f1c9220e2768c011002a004c4268a0089a702d434b84d315aa302c5ed8a8b17da2ec42d683111c7e30ac7ad892b125a27ac5238a3b19de546442584ef1c3230a271fc6d10da629548c98c2489a702d42699056944f10648ce44d389e20c8c42586970622289c63c8ed1204638fc18884d327622f3a269c5ad0622134c745849d17a222d45e15023873e187480d4ed198f20e7c34b86d10da6464c0088a41002a4acc00980390b5a064c745861d093a1e2a63cc39f10962f8c63c94fd00be0c2c3c28f050dc20724a8a4c798da21b4c8c98690944f0c8c4258697144e293c63c8e3f97ee2fa45fa946f116a4e24828805f146a1624185878519c238fc41f4c79909a30244268c1f0b5a0c4432f950b125222d44dd8c639ba62d3a62fcb4f1c662e8a527cbd317c64f2ca7e805f06161e14782920f0dc1289e34b86d10da6464c9598a110d22289c8c8838b082e5162513c5ad11ad1a4600880150d21240e30e804b0f123bbc37081c7037a3b423c5c011002a004c50f4691802628ba29dc7c726e913c64268bae89a70c442d6950b18f23a2a118c5b7093e3a2a05ac0e70106309c3c58231186a30743898853187630bc38b871517e62f842d68bb715c22c9454b87c714de30f426980b512a6256c67784f126562f3448182f7029e318c32244f192e60f2c5f98b4b1ba6192c322814f068e240c75a8d83179a2e7c1fa85a306c21c3421e8840816b30bc60e87c7176e214c61d83cb06222fcc5f085ad15c22c9454b84f126562f3429d849d0d2202d48e086450912053c3968201204e0ce406688c7120626ec17b88e7054e01d495b816527ea289a481c97300b6360c44b9118816b30bc60e87c7005218a44298c3b07960c442d68ae1164a2a5c325906f110a0a9c18488390ffe40c46ff8b9f016a26ec17b8c62816b25cc02d8eb50bc602d44638a1328fa01843e246918b5a28ec51a89bf12fa25cc17b911918c6317a278cb4b01a6375c19a833916d20da4100830b0e5a09f442084f1009d134e60e8713185e29bc61e87c7176e214c61d83cb06222f845708b25152e2fcc19184d312a6255c6708a3b0d224584a02832107ea0fec00f8f0b0cce2e7c5b48c69070e0c2c15384411ade111c0ca807489a730743898c2f14de30f43e38bb710a630ec1e587170e2a0c445f98be10b5a2b845928a970646293c7f18b4b03c64cac5e6853b093a0bdc4ee8c6323821c3432284890b12053c396820120460ce4a0280cd11863c2c6c1869112ea240c2698a470e623152811c311147628d44b98eb51205318e325906f0b8e404c1538c62949f26ec4df89731476293a118c0e7183a214c0738c3b046230d245ec305042a) (ReplayFast.packedGroup 6 0x49ec1ee83b703ca146407481490c8e17bc98f49438fce0bac1dd83c529ca250a23dc4bd140611ea512cc09183e0ee4009840d06060a5c1dd83db04424e5c69582231c921d54a72935f1841287ea5a8bda940705bc0088dd5081a0c0c1ee83c305d63924436886f0bea111c08381e49287523c610447b944a287c4f88a211456280c5168a29116a1d6c9a843b9a68611ea08bc84b04721cec4d794b10e4221444268221155e005c4a1840f081a094c0ff83b90c92481446881170c1617c24a1caaf00360f8442682390e76212c60f853120ae26bca5885d302ce4f8434a8493097a160c2ba852f0ab2157441b87551812308445a8c1718422e5c4a18a6107a60f442018401157d2a3e5478ad9163a31aa55fca8715a22c546354aaf909626bc39d94b10e420f84557840f081a26941508abf1042242c25993b0957f05bc00591bc955f0f8442682390e76212c60f9057135e52c43908f8f1a02174c410816727c21a5424984b3002a0c0ca75875510de49bc1e28c172706250a530cc21275a30624a1d3451842521c5cb8a3b13ee1cf46ac822b16c9208601f803b0bf10f86425873b135e0f8430389432046208436586cf27d229845578ad2904317cc88e935b161620842e98017081e045a4a1c9af07c2181c425823918ca1b2c3678a6110a221349c6840d0536250c9328fd100e6147411087bb272e155c9aa8abe98cb181c2f885f3095a12a4410829d26322144426938d081a459c4a182bb188b088469548219c2602fc9b0840d24310f8642582390e7626bc426882107c21b2c36793e914c22804557c013081a2a12530c6cf0d964d84206801087c326bca588721155e298400d829d07c23c2411084bd03fe4f84129800b1ba929864d78a610a3a1f2c9d89395007d208642589af17be3194425882094c326bc53094b0847321444d7839d0e76213462286cb0d9e31b476386070f12406c347938d081a0bfc6968fcd052e08e48fb4fcd9da605bc86283c3043e499a696c04b1ff209ec51981f91a593b1e1ce8c1b22e60c2c3c2860b009e09ec13e8089010e0b9c11c8d2da4b60eea636c9af073a3b1c4d78c450d9e1b2c425839d008231948b9830b0f0a4fa4305804f04f609f4044936125c5319636786cb0d2e303c9c68c65081a250c7f68fcc988b21344d7884b073a1cec6228d2d2961311642689af10960e7439d86070f12447480d85f329d22c2c2e9840f081a4e32410c84d135e3114636829d21e24d743db8523081a20828ecc0c507ba03aa871cb8717420c3c5c38ba1169a3ffe1b68e3698cb303c9c6840d05364d8400e852518ca1ef47f6c7bf0fce4d0c61b865f1ca230e2696cc1b06161e14a764d01812602440b6808b09160a842a582f8988b26bc8e7873b29623ffc8ec801d155f4d840b7840f081a34b44d24a618d2a059c32492050a4a00ea39dc40b135e0e2c6b4811506be3e2439d86cb28b20b8417383c31d9a111a39dc84b109a307c9c18a610816212c426838b135e3e246b481151a02307c1af8aaf268a174c76682231836111c2218303078a49ec04394870a2a165451d89f7182e31142f685870fce538439d4c4590e617c43aa8c449a03181c871911d1fda004a557d26500e61474945855921e244ca530c9af071635a408a840b155e0d7c68091cb1bce021ca25851f09661924320816710961a542a885550ab2161c530868f06161e144205161821a0e448b0430186024fbe11f827aa2c345847c44dd59baa0f029f4c52529221ffc89753cd822a2902769cad3022e3b4a9d8d3e10c9134061c791cb27620e3c8e58d00a77717c42f9935b095a4eea9a9c5f10be623449a953cb85ce0bb41dd536d8a0213fc2a785a888f74db423d53bb9616478e32491e30c89340636586cf0bd6021c680535fa6be305a9d8c6cb0d9e4f328e5c41d23954eb69f48d58a71308543964d5b8de2356c76b536da9f630929adc5f10be6118c9a9cb0b0c91459e8b3909126430b0c1104c6d9ffe1914320816d0a4631b44d2531d8be223443205303858e325a687c10d1a1d45860448362a12f111c220819503c926be4d791609c6338c444e5059a0b2220a7afd0971ba126be42889ae94fb22d499049afa0ae213443080fd135e464c9549239276d26be4268c1720ae212c42689af17b23d7c60449af909a2f644268c0910c203f4205838b06c203b453e884d217a3064610869f116a26ba53ec84d17b221346049057109a212c53e8c171ebf14c460f865f150e2b445cb8c211ebe0c3c34f88b506161e147b1912d24293d7e32f85ad150e2b4458a8b7d172e30845b0830f0d3e22d41b589dd1ec643b45228eb116861fd44799023294251344e889691ebd29f643080fd08160e2c1af836124ca01c403987cb275a4c7489993030f0a4adc53e53218cbe1a7c44f8c731c494c6e3f391a0935f26bc76b50c38e6a29121f0c29d26424c6c3fe801302da0f0486183e087af16b41eb53218ffe0a6c98d4c978fca519464b526785ce09d2470d0c50541012602488e108e148e6369842511554726187892a8cc319840e886eca1bf00dc019803521bd43f6212816d26c6024436993bb211f14942455027a7de24aa7ffc72128c93f861b091c906cd3c26291936d295538fe22482e30885361e30d91a681fb03f405a9266946330d43bfd50f25523a3ca6892e68b17)) (q (ReplayFast.packedGroup 6 0x3a8a53ac2e505c21d2a538c2e705d61d2a10ecd0101ce087482b876d1006166c269883f106e0b04a13470597ee2e245d18705169d298625c8e5e8f1f135c30b85011d8a01322e1cbe518c62fda10ecd0101ce08743b685c30f1e006c6e1801302da478a3c7c0e71a0208742e1876d1ce63a8c70a8c650ce249ec184878f002a103c6d38eca8f1f1db4048828d1c460eea2e1c7f921ea169e14a87cd0f6d11ee00d80170122103c40f878e843b087400d8d0108f6039c428884d23c605b400994830b4e1dd44378221058649ba2d3c01b23c605b40098247052e520c426885114c2388c4d282e507760b0c26b8221073a09ec43984eb009d0876680884b08f6039c2d387670fbe1dd44288e73043a4dcc632807327220f6c9ec816d264a39cc9b987750ece214410e884b0fbe1924322846320de170c1469419077d169e23d8d011096039c53088511ce600fc70a84630ce241bc24580911c4621343ef939124f6421c10e447b9a02039c23d85a70ee6212c53890f510da49540dd801329060b148824a718e76272a2d3c47b1a02212c07390f51e0e1cec54282c5290511ee0738fed0ee61d9c680884b1e0243d42d3847b14e23214a2e801100ca4412538ca71101e4b4a538ca750a4a29c223dd0f500de2144425809108f63b1c0459219037603ac30d870e9fdb340442580e71e0243d47f6840f1d8d3fb67118f8f150a3a8c3e98525002a203c5384e7382de39cc6424d0181ce415c3b68d0120d2005c00d8dc31fda024c4018ccd07721a0c3a4823d049207f49518ab70236214441f8435086210b443983c129c618828b3c747107541a607390570eda3fb440184d30e92192425a93fa9fdb415c68080e70eda3c1a784c523101a3292739d4af1ce53c1e2078e238ba6022464c874a9c1f066c6ea921899971e9c665889c9a03415c4258f8f01ce1db468088030772134c3a484b50aea023c774927b296620da680c0e70eda388c4258f8f01ce1db47078ea31c2a1c8468085d3002a12ac18188051c91388e6e18e2300253a8e01e803f0e9d3856320864502da174c231803e9c1f3e3c54287f91e5a29d40b38cfe98a312d46284d87a69e2fd45d08b4d10322e1a696c01500262082485c0950126242c3204ca396fa0c3c5cb4a859f1e1cec8828015002600fc1474a618e9e1d24177881e93973a8c4078012851f4b5c14745c3903e170a4d2c74b048e07f4834925e8f1f1d4c14781fd20d11a3e5ec8beb18424d3482445d38e9e3f443a442718eea12ec651827089a715fc2bd874887731d2c2c1874e876b4f4c3dd4271897600f43a740e781ce0f8435e83b881cf0f84430853104e2134c35c80e684e32134428884b07c209c435c86031cbe17cc2e983b5223a47a49418a41081a1a3a1dac6b90be6174c98e88d10ce241bc93d83b50776102c2069353134a078c2ba870e8ba705b40e285d284e3214429883e104e2272c34b86bb0d7e1e3c30b8f0717be2e749c68e151da621bc93783c524f619c438881e31fd91e3e426878f081a4eda3c7c84d10a214c43c78c79276e2a146c3478f97be2e749c6878f17e22d2440c83c50776298414d8d8693970f844268d2d23d2306a347d27b0ba63e3c8de83bb02da059c34787df139534b6138884d10a20f848b38ab720ae34b46c38f0921ea1f348de8f13081e383a6c3cbd90bb630849b28d86a37b3c04932516787c221348b0c851212f31e460d427187c2102c1c58d6906be458413886bb0d7e5162138c38b08160f8484b827103c61864941927b0885458617382e10786111c0f1834684e30e2c20583e1109a21442e990971d76135c0f1861b26de09c40a65147a99a2f1a84bc5d3068e0d82847c78525013c06039867125153b4e30b8ec509ae3c0270ac59d0dfa49ec5578e1500e9272e519807513964e4400e8ed327193fb69b88bf09f9b1c4c3d44ed38b2e129c485938e9d8f1afc39d4e0f9c1e1a4272ec59b0d7620fc184843520de1c32707ca1125661e2c52a8af72322411407b80d306da010c187822b1531176e2ed8bc49b0f4d145e28beb0b5a2fac60b8b7d172e0c3c80f4d2da74a1afc5144c798f0a31e4940804e8bb7176c60b4d2b913e29cc4404c6d868e0f0a635c2c5043d31968379146988b2f945fb8ba3171220645a74b1d990a0a5c146914701192abe17d94928f1f135c1cf81e30c36469c138c78f04e2111a530c39d27d528a61cf81e31b0d289614a90e50f75280e1a38644935f526c5c84943861e397239dc47b02da3e3c9b1808a88f70244049908e87c326bc08b86cd077343cc0734117935e218408b80e70d961b3c428884d0772181c1f0917329dd0f86428884b0d2e4e2c5ef938d07c230e460793432886291c6908c370cbe4fda1f0d16108260d7c170909687732134428884b135e045c07386cf0d96218482b83b929ea0f845dd8c1529ce30fa1f0d3811f690ee61ce917306161e143058e49009e383a11cc0d30671045e4d7873b0472045c30383b90d961b3c428884d1836408c3c1804d07c23b4c0098297081a0c0c1dd927b07b631142a943e18d9e1b2c00c816f002240d46ea85ef23b10ee64d781170c0e0f8439d93bb04a3408c82b411787c2212c11c873b135e2adc08b86970d961b3c1dc8851109a307c6048a2504a211ec00c9491081a0c0c4a182f31c9221b4437926f088e) (ReplayFast.packedGroup 6 0x1b345f8841925ce26e27f5c441088e49ec94682c71b0f06541f949b9a32a0a4c16586971b0e130433d907716422b746078c2d28da30dc612886518361d645b39137139227ac7ec90490dda1ba443484a1034a04844678df713723faa89bc5ad19ce34845118e251106031c1e2832b262a2e0a70ec41907be0eec17588a89b0f46548344ca198161d5c5e14c5b9b86305a33dc29317bd12463bb913688c342cc61242938922427c14986bd233d0a4e84f8e1d0ff60a4c9249265114d0a4e84f8e1d0ff612444279241052619ec92e8f2d24cd0a4e42e8e1d18b6213c9248d87213e1fec149885520fa004c322814f0922490492f8ca123822bdc8a188ad07ea104423089e523421efc9765267861220e2932c6d30da221544278e52a4a338543bf515da30a111270ecd87213e492492888a7100e457433d8677223638728aed09f100e191445581c122b915ee2bd8648a4b701745a152519b0e43ca924d09f1b0e3692920c76f294948fe9368866a1ef109c9204d878da61b446c390f6a4730e340258300a433215499452058096433a104c209060a09da8fbcbf5169a2e1c5d0837b27cd4766049852323b52516a2389451665475e35e90f29bb7085413a457b8af6118c8f145198736376a0b8c0710a32022c0b84d019a022ec2765c53f0a721ba26bcc04d09f912467658d7914de12426c5c419102622b2248c491109e30d2248cd791d9629bc24888551d96213c994866f18b6362a149d1c10c82191428e81611e5a0a4a248c8591ce6124460b51bda382191425e81bf19b908c638a8230a1ef21649db5087a78e0ec2765cd79109e43dc61a8d791d9619bc6e0849110ba30945e58b4926262e0a765c84f210e2154994877f1af243cc8de8d79210e215442793291b4a3b2a8dec84f1af2421c42a90f30922020c994867b24ba19dc18495010fc2466ea4f8c1ea10f213c5188d79210e43de6d290f321eb53cc45350b38eae2f2a843c49120d32f2c7f6ccf318493c26a6294ba9df30c1477c4f07860e084c13e4e2b8b1238aa765cd790c8a22ac0e088a7100e4572739c8651b871d5c5e24d7990aa1af436986d1109e35e47298d87a326427a6bcd09f0d7a1b4c3688491109e52946e1909f0922213ca5286bd0da61b446c38d789ca73a3c70ad23f217d370e8188d8790120c0c7244d7994aa33cc3c54d0196fe0f2c6144c9788864fcc223449190b2306c2488801260d319625c874898c72c2c2fc449190b2318c24888a698c7200460d4c518832475a248c8590da21b4c248919513964ed2622c6d10da602a2575cc5100291a360ec868c95a7090497a4aaba49214a48f18071224d2a1631f801c93e7109c93e49cb8da21b4c00a49a58022005401c49038da21b4c9c6486f8f7e4b1a40fc6d11ac118fe3b6863e90331b4c88d480f901e466a1c7c243071e4b223b3c80f0f7917a610e92390bd11be621285aa8bd3087407385e90eda3a74954863f9002497a2f4c21d01ce1044879927d0df21b4495844918036004c25d881715d50ad6211927c848f092c3a6421d843a0ad435f80e7048e1db436792b7039205b4048920f09221fe49b190b28923039c12382b50122087435f86cf02da07243b692b7241e12444288ec710961a5c2d589a51e660f0c3f38531109a0f140fe874f0976408c622863b0bd2523a31dcd8717c517a6a7e88b517d22e5440c8b408b57024447044918eda006c126874b0ff2238215ac0e7043a091c3b68ec7056a11ee6e18012856b039c123876d043a3b1c2e982b50dc2213425b8e2318ca3b2c50042b59d8e0ad40098a84856b20141818db30aa61bf4a494247843a091c0e4816d01ce06f404882b50eea431443789f2856b213410e82470d9e0ad442586bf01261a5c23d85ab092612ec231900d0e4251943da87e7092116ae10e82470d7e11ec0e4816d056a4d8c073884b26861a5c3a487e70b56022c6bc8f330f660f14806864b186e138461c45ab8a4a1194246900c88f7087412386cf039205b415a936301ce212c62b86bf2686071c34b847b011603147999265218a031c0cc83c50a3a325c075900d0f6a240c3258db50aa21f9c92884930b5613845f283d717ed16ae5f183d717e91386729889a89234d0c61c8e73113512362aa849088f70ad4292821d048e039c0e4900d095611942aa9264856b087412381c902da1b3c04880e711c20244049881f003611ec87b89a484e30ad41504247848e212c10e80e704e212343b38e1509c23c2400944e181ce0874123884b04e212343b38e1525de212c3b38e150eea52142be858518de175412687bd1556325c205838b076e1102246cec71c46174c37084b70bd24d84569884d1c2a004a138c0e710961aec13887671c2a4eda138c6bb1c46174c4e586bb18c62a12123c84b01ce091c3b38c1a848f039c10e8ec71c464f645388d7914ea174c4288d010036520c12383c30776213431d863f24f61f7c990839d04f61384138848d0d7216ac2ad4d0181ce08747638e2327b229c46bc85d31a024b641dd80e714e235e410e84d715761a5c1e28531285e5182780cb91135e177a765ca711af13b1e2c085850e9139ce524897d17e24dec2ef4e15a20a203c14d87bd0c7e4c0c6ea4d018dc24b642e94c658dc24ad42e948e191c20f0a631c80f05361ef46bc8525007d2a1635f933f0022)))) (q (q (q (ReplayFast.packedGroup 6 0x240c01586bd1462020c31f8c450526229c4558691103a0fd42d6951313ca021c0098a5523220c5c4d28a2312c233741b4837319813376640886b14221d5c995878a998333e48224c4580561af46cf4bbdaa264aca518c02b0c7e1af445388011443544c9c64691aa261a424f3c85b172d05c601586bd02e126e69548c2c9207475c01546e78f821f0c47346d3884222aa368c0150022004c5104171802a004c0b846cd99820d4235ac419088118fe01586bd0c73106445544f390d230d2015c29309e600ac07391711016229c8f58c44805718fc279802b0c724ca43688a6e8c7313cc91189030f92279c3fd86390f6918fe51384f389e61b3445388ab05e215ec27b841119f913ce149863f01ce207c8ca881909e518fe31f802b26521b4c35a949925524942369c02b0c7e26e41498bbd0da21b4c04180fd0dce216c8cd46e7a95206dca638a652652337451888b90b5a30c45c3871306de2c7c4dd886b0eb21d5c5b58bcf0616368470a91c719c62d34a3a86e711ad338e0ec947a99bb2f5c6098c0d16f616b438983cb06de2c7c43589530eb23284656894316be08045a0830b1ff11b4e87986d180561b443698e52977b00ac31f9193265129963c88bf294632f8445c8be2937300ac9949195103e33dc3bf86d31c291ad63698e968c7f18fc35a90771b4a43d235ac8530da21b4c83b9193276d18fe42990f30da21b4c70e93b680572064015438f88c612ea172c775071d00ae015829301ce0b944dc8d6109e718fc9c641718022478c8ed801102e214a2107c9510bc500ae015877f186a00ae4dc802b041e13cc33dccfd114d13ce107802b137213cc8a588070b0633740868c1b10b651fa279c4f3041e00ac2088ecf100e216c93345d58eca1d22279c20f0056104476788071835083e01582e5137213dc74b89b90056175417284f714ca43f435a8a3109e6106c27a867b041e341c0df864510b6192c696420f805626e417284f70baa299487e86b51462106c27a8ecf09e62ef433d808310b62ed4107864b19c513766148e6d16fd083e2548e830c8a403401f81bf02c214743d785f300ea1374107872c89e743f4149810b0e7633748de84f3097934b65da8ce3a9e230da5dec2930c4e2ef2532c853146326e451885d48e77042c88546b58056358c2eac9b900560b9427b88ab0af707140e0857b19b913de0088d2c805726e414986b50e7600ac4e180fc805726e435a873b0056204453285230baa1ef491d801723b100ae1498ce30e761ad417289b909ee3a3420b84f517e22f7c61b8c0f176a00ac42d865f170635ac7528b48805700aca2c4ea587123a92746c2e50d6a338c27b8e8d1f1e106c85f9191224a216c8fa4f8f8d6a338c27b8e8d137213d46078b9d09ea4452746c9b9238e13d461b44f785ca13dc4dc86b509ea306a6d1c1fd04991cee2088ce313723e3c35a873b05ca299445880150026447a671c8530d6a26e4518ca6f18351ad651889b91b3e4a0467182e513724ac404186b517d22fd45c88bf1224a2ddc42d92b517d91ad694089b92562020c671829305ca1ad483e90f72592368c6068b9b224a3a326d1c5ad10d221946d187130eae4b645ca8b8b10b6542c5b752d990b60dd41b783691e9209bc599830b11424b4e7fc81f904a9368e6058b99224a368a964cc17256b21a4432836924da0c2c6e18b971b420dd49db8b430836545287bcba110d20dbc87b507d85262f6442d829304b221a235acbdf176a16b461b8c25173a306c99d8c2d0e260c5c933886923ba537c3df907d0d694ac64dc90f2a50326e46cf89b919ee4a04945c85b18354a0e5c8836f16ed4a064dc8cf724cf21a4927d4571739474645f88c711c6246c14083c72313056c1d850f7a95a307a83ec467042e1cb2746c85b1701368e42d8b7e99c70b944dc885321e643d460d4ccf856e0a82542c24325e9003601b8033001a2b12172c29305ca333c07342e585ca28c24e5c0191b450b964dc8d8b137236944dc809520fa338c542924f01223144a5e808323123f4417292eb23fa476c74689cb012a2aac87b808c93970a4c8e889cb0be2189c27e8b1b00990b9683e8a8513723144a5e82e5012a02447e88083181e30dc6128b9d183644945c18ce516ce49763ac8864a49f36945f8511590b644945c14da38952493a671c9b90526175c6678ce301fa108c6d18c3499c726e46d289b91b160a4c4dc8a85199e41f4041911524ba30942d68091012a52f47e882e5186e303c5da8c2d0e262194434950b0eb20da45c18ce316cd49766d28bdea22b26e46d28c1aa0fb26e42118da3199e306c4328c250eb22d9c42d8b8310d20dbc1b491cb17393a3e10a80748d431a8488a4ccf93723142542c9b91b4a41da4e5c46323b526e614986d10da626e44e580110026333c54280e6999f1b4c36889b90026272c00890bf1d1e499c667907d24ba46448d7841715ee508469e525d94aa004c0088087003a52949db886510d21d641b7904515ee0c2c6724ccf93721b443698e8f1482021c66786d10da649748c852679372272c36986d10022004c00e9265900202a292ec8571bea2bda924c033120d49063ba880ea3d70a4c07388130da61b4436682ed05d2388c59387bd0ee647aa8cfc36f10b62e0a4dcca27137144de0d2890693730a4c4dc919501cd26e6518841925ce) (ReplayFast.packedGroup 6 0x166413d8ff90a0207e4253803c82671d543c39329181e21945f08c0317e632d4518869921f1040e42b80830096367408184e51ddd040e041851903b2012c1cd814901ba3674061811b20e6012c041851903b23674081411b8416278400941038bea030e36d802b0dc1020e42b80830216041c42e811b0f121e1c3c080c30736012c09981030fbe1bec1cc93292732162c361939b2461040e041810b020e040c08d878907ca030c3458173021a0e6c0258a2112c60bfc176827328c6082c03a803b08ea146c8ac4963948210ac25683d907820a5414e8075007611d44b14a21883245bc52046fb82361e243c3943a8733030c3458083021a2174081811b0f120f943c0804b003612a41cc84fb08ea4a3403a821328c6506412a468b87360384295c1df1e710e669cd84650a8e15cc29541338106042c08380c30736012c1cc858b095213ec97e80c3073604cc79c81df153904ce1cd80e1025e04ca2c5c03b0416278452084ad09f615dc88e439982361e243c387550732078c999448ba8c601d21ccc08302361e2408587870eaa030c1cd804b1e7203840998475017e082c4f08a4122de505a041c39b0106042424580e1025e215c2c583990b2e1674520841302650e66061811b0106215c2c587890f0e1d54a0b9231082e1b1c1cc458b823613963c48d2c89172174081811b0f120f943c38755018603b41cd848b1e71020e42e810302361e241f287870eaa030c076839b0096020c8d3848b839a078c42b93291dc6303c994886518062fcc65a86991ce244021f2c02b0df5020e08d8789262e1e1c08180c30736012c0498091038a07640e38f3901c2162c27284bf08c62884918808309160f94345408381061a2c1f684429443071c3aa87092669162e0e281330f121e1c3aa80ed0b1602fc23a84fb0b1216742a8854724e2215c9948a208b17071409981c70f121e043c3801b0b165202510cc0f10ca2882518c9a519ba171a510cbe118062fcc8808e6923c126962d785ad17cd162e2ce84fb1b6a1c2208dc1030186012c08d80930216076442d8dc90b16006c827458b81860e6c08d81d91e72040c084804b02730d042c5411b8206030c1cd804b02362ef442d8139148212b42538a21002e041412a827b10430c2c60d413981862ef4081839b00960bfc7fc827b041608fc4d28107095217bc410411b8206030c1cd804b01ca0374070812f146202fc09c84ff094e12a4520811b19830bfc9f74a318036082c42d8d4b002628842569034827302fc23a928d00ea0c14660410381860e6c02587771b22040c52084af177a140406e85791ace357c08d41038eee0e6c02592fb0186040c0e281d901163ce425580e10a0213fc2a78133a51a52e403a40c38736012c518877725f6030c0498d731b164a32061c04b073628c43bb8d91026604e452084af01864a3470e8d63068538769468448818728c43bb804b018633f26c5c103011612ac97f4d73826628c43bb839b00964bec09c8343188a290408181c5011610fc2558d6384d61d3a67ec4af105f164c27e40c3826628c442d8d630eee0e6c02592fb0272182430986190c3a11d42aa803b105e0414061885719fa0d0c6228a411ae60ee267ecdcb0eee0f141ec8cfd04f60904215844699fb03b4185864719f9358e51887770c12184c09986190c3a03b41cd802b1ac60d0c7fc83c507da0c2c67ed32919f9358e30e860914621ddc1cd804b25f604e430986191b160f141f6928d1c3a0bfc1358d629c3b1ddc13d82411c3a106c2234cfd986e33f451d897d1802303c8808bf09c3b00ac52092a1095e164c27e84670aae20ec9948c3714fe33f45ef8a3b137e4c026c5ca310eee0e6c02592fb027231146b18d7384d611226b1d2611482040c8cb808a9a5b1d543c3933299fb29fc4414a3190b6306c09c839b00960c2c3c388a11ff207e4660928d0416085c67e803b08ea306c02587870b3e28c427e4cfd842e0e6c025810518361e1c2cf8a310416085c27e855718360c2c41d827b05de095266eca7f0c9a3012660cc4504f610fc1ae8254988b025404882ff04f6022421f4bbd8736012c79c850109fe077c2a78a9da51a4bdc03a4a318736012c5188107095a12a4085803b1ae62902518c39b009628c413d8ff903f226946ff8105047e29042538a20934b095404a8091134928c6185928a944300ec08d820b047609e24dcc5571082306a4d2c4bf0032046a481c1c5085520be08181d91dd5207e75c82431ff520662bc85850e1d1dfe19185308da316bc60344f78be6042c27b46bd9716395c5b7457b8b6a448a239cbb71cc62e12149c3f503c651ea0b8cecb08e500ae2bd802b0d7a0a4c073881f18a2530c2f4881902e115ee2bd802b0d7a469401586bd0af629bc01586bd1b162882348c7cd153a20e233dca23105d15ee2bd877f186a15ee01586bd120615ec33d8691137215ea348c57b0d224aa45f84691920600ac35e857b103e020c34888071cba22b2348c02b0d7a367c481857b103e020ca188293184a2ed49bd8b9d0e26528c18b896113921a441b7837306ea2e0c5b38b49251a4f74996830520dd1a4601586bd1b3e2e744358c1b0eb242cc5b38597292a01d418282151ff22d2431fc0f706aa1cdc2f1457b8c7e00ac35e86911a7e15ec27b46918c7e00ac34895130da11a4631f802b177a)) (q (ReplayFast.packedGroup 6 0x1d949ec40a99456295400a8013002202a43fc801c815328ac0544cf99d961712516c04313c528ae7689031007241143ac8011002a004c5168db1145528b651692c50072411476890310eb237b2676c7c70f6d2bde1b9822b110d29062058366945f18348684a2d8072411476890310eb221ac043c039208a3b448188a41002a004c043801106d20dcc7098a2c93e3119c8c040a98152295201cc78b217e3b448188039258a22dc4f8878b217e3b4481880391a164b12508cfdf130f37dc37640398f1642fc7689031002600540088039010e00ac4c38e5d0eaa4e34185827b04ee0da41c9839b04022bdc5088e8519da28bc42a8e1519f133b632685af19d93976520808722f246443c58ed1206221ac432836f15ee215c70a4df38b461e1c280478b9da240c400a8013002200e40438e5d0f1639c452a938d0eae0c2c7418df304f53a0e9c68015002600443be8a009ce3004c00a8011007e021c96f874e9cbb004c00a8011007e00e4043938d0616168c3c382770a0213f4420860d0e563972734c30b0f0e3afa72ec557091d394e54486a91ef938764df90d69c27105c1b24dc98c9a1a648764cfb8f0a33ea6d9c6170f06434267cc86913e321943aa8369002a004c0088039010e36cc52a8759271a33e44f84db386d2005400980110072021c6d989f1261200726d9c015002600447a3837315ee46bc51645b78b6e1c644e74d458c0235126cec19d0d25153e2a785550e19362e5f2865f187d041e085810708f600ea6b9c5ef038e174a6b1c60709621dcc2f88ec70ba6071c2fa4d4ba4861d3a6a0cc8928d534b66ba900b02164afa66ecc41096e090c3b583b9150a47f47518eb323ce4f32669c5af0c9a21a48db85c6996b160c2804bbd8c2e3b12485c5771215285e0158b9318022ffc3fd9142897f2c340158b2c830b348467385af227621fc2e282b3030a150447188cd00c623fc4c98a17177a32d406b832b097e13944e74cb5800e11c25decce70b5e17142a089b308d61f1425f80d7016202bc4e7879b234512fe67385c50a82404c25f88be94eb1a7c34c8ba300562e4a2bdc57b1685294e14283ac94432fa42d68bd693c31a7c52949b98d5241224b1cff50056208641089a517a520be89c8c1e9043269475e47df94ea36ca37dc6c51a811b8689c806780ce04b236dc17d24d51a2e100833a8937125c24d8c4e8b1732d45f044ff94fe3014609864d17c513a67ca836306c21b14360808889cb1c643e244bf86261f141ccc71b139d0bfe231817589a614a209ec1c7018504e6467899b0b5a3f642ef8907000e1292099c8bd294d045e6b38c41082a3262081c4ab08f213f207ecbe1196a26942e340e580960e6c6c8830b26123fe404381d901ca0b0c22440e58096020c185839b26123fe411e80e503b201d46718449038a06640a140e580e201cc2cf821f09061f848b384fc81070e6c0258083073203943bb8d9125f603f403a928b06164c247fc8117010e07640a180dd020612ac97141178b3e33f44018557107503f6072877709c9039642b803d81ca187430483990c261864041839b0096045c063885b153a3bac0e681d9007a34b4945830b114204e409e9377018a307c07e81751ad24f2c08d40fd8b3e00640b780fd02661a5c8e784fd097e4f142c194b3107504ce4328c0917d6305c61093370dda27b44f4897d19c2430c347403d81ca187430c8d2d01060e6c08b80c71dd607641cc8a9d009604cc105803d04f60c2c17f826b011e4e32135c47509d2005201ec0830736045c0638eeb03b20e6454e804b007a11d4135808909d3129c417426b8736045c063813304d604e4220413d81ca182430c80831ada046c04a82ef05da030c4584139822e031c099826b01060e6c7758399153a216c2178d1102360bbc2a98c1a8267020c1cd8eeb068610ec7fc411781ca182430986190106045c24984e909c6216c60d830b026635b474d811a82672fac5ec8c090b5a1a3c4e48ce70b8e197c60f411790b6039427f813d073204e408b80950266208408d8ff9067a384227fc3990272045c1cd804b10b62a7409988210b2626e427e439981060e6c07081df1dd504e642d808300960e6c0ec8143012204cc4108ff902360cf420a868c82370e6c02592d304f5045e1cd804b022e0374008885b153a0bfc099827b1fa2306c2cf883b0aae13f208bcf7b00960e6c08d928b02070e6c0258f0700ea0e6c025830b0b3e228427e847500790396041839b009605246ce868b0a3203740ec81030732046c2c581170272045c1cc80830a320764025839b029203943bb885b1b22005481a41399ef6433c27f936d0a9e3c1c03a41338f0e306a08bc08300960e6c0a480dd020614640ec83990236162c42b81cd01ca031c3458d9d007e12ac231811702721e24099413981061464025839b029203741cc81d9023600fc2558015164604e208bc02b022e0f9432091d3219d162e2fb84a91c250e66081808319a6162c081804b0736020c0a480e50d1636741cc802b022e0f9436d830500ea164c28a93b30a051b6e2c58083009636741cd814901ca00ac08b83e501ba1a2c13d8ff903f200f410984a725fe01d22c5c68b00961ddc25785010b2601d4272c213060a3fe21ccc3230a62215c0418519039a012c1cd814901ba03940638d9d02664a2c1cd804b0616) (ReplayFast.packedGroup 6 0x4b441dd816702da295c8498ff5226e51dc81e830905220044822942115d6029c485883aa26f219443083e516c649b43ab872d16ae11e41af8ee9011540f6a3b835f04920a82638ca6316be00ac5b68f4916a2017c5aa840b06d20dec5988f8906de0f141ef8b6b207a31c2849c7e116c131c65ad869f15e22ab45ac90930cbe220c51d8a35226e28fa33bca6316be00ac5b68f4916a2017c5aa840b06d20dec5988f8916b61a7c5b3836f15e22ab43258c7116d648941e2927b110619dc51d8a35147e2d648499137937e25f4670856f13de404c7ec82dd226e1bb2912ca630056017c5aa8f4908160aec5b38c7116da2d7c43083bb14ae48942aa86771cf61d54396885ea44b3d24531802b00be2d54968816716ce31c481e86948577156403282ba9feb3b5446e94209cff49444544a6396a20dec1b78f4906d248945314c8ba5360d7a531cb671662078c9588a631916184434283090892111c03284150022166c62c870e99172cc40f18a6307de2dac32592b116b23fd4008859b1cfe03b40868b5b191601cc03783090d261124223802b078a01941fa8b6d253e42aa645c3ef16d641bc5ae8c8b08860f140ce913b07e628ec4be8a891fb22db434b88072295322e1fa841719162db21f7c3ef1d5139fe59881e325623fd4008859b14c6192c5a88b6b1cfe110c22483f5082e102c1848b6d16aa41bc7368b5d146a33848aa889f16b61a5c7d44e7f96d62cc40f192b11fea00442cd8a630c960f140328e7f07ea105c2168b6d256720f494fc7e715f539fe0ce8b3103c639fc2234ff59662298c0f1841502124acc2218447033a39fe15f929e94c7078c9588b511fea298c00884150212110c22382bf1cfe186455b814303324a7e94c83f29cff078c866929e94c72dac0f18a6315e2166c93387110e1a2d5c30286110d2e1aec3638b5b21262d645ae8b6d0caa39fc4eb8a3b149218cc318888310fe455416e8537035a260273fc9bf12fa171473f89b89feb078c95892b30022166c3868585257e3fd43ed8e6524394afe95a87d516c148965a8837b16623d241b492a916da22cc7d343ef87de489295ac88f085a3162959c1e3082a3fd434385a124161c32958c30326154aa60f18417088e2d9c181928ba486367a944cb5f116e2db45b38d9f2503105c938d143100e04f41b0526783c61864388473d8e2e273c0f8873c9a97352c3a44979876625e431a51b987da223a749d1b923863a4c0084f5196ee3d4434f802b171149960e480c2a4c3136c99152438d8e490a928c5850185356e34d8d5a861b110c22482e30619490e364801092f3262c4bc523b8b02071c008420f841e24b2911c38d25b547f63fe87ff002147ae910900ca137426c43f51e78caa3002865c31721963cfa8ecc7b70afe1eea8ebc7b70f7a153429351d38392004265bc3871ad11b6e2d789ed13d626fc69089b3183e32dc17b8e67227618cc58a86daa39f1c4c60650eb96f62fa48758b40a38f1b5c008512997062e746128c2d061e44a28dec8b50d36394215dc3bd0576064403a4fff861e3ffa642d1c1190a022a851d0a31fb139f673e907ea27b16bc89c85c505ee0344065913ca36f0a741e051af8fea0ff444e51a58c9e426c7724f918e2a3e42515c41b083228aa8ccc4b7232f17c436091918bea35cc2f84ea59d8e174a593c80b1d4a2c9a8bccbc30d362f428b3cc2118121a6c5fd4e17a272195470b5159838e469a891d23b05d2447e2078010a1ef2d3c1ba8ba29c1717e42f984b10c4d36160e48e0a811f4fb4434408d8ee20c2c13a408b8116023c046801083af075c3e38c2083af1dc4185911503ae430c5d187f921ee30f441d87490aea16940728d85169d44563fc87cb1076151c3da4a9195220eb2885c6850e2143e63e585a1106d075e18587710ff220e42a9883f0b362cac00881d70f9a1fe43de90f91f81075e3b887f9107e166c41c8f2d165600443e685530e96075c11e9114a1ef43dc9cc87f90ee2442c3a55115812243f414f510ba1ee4e649bb87f90ee2468479687cd0616154c41f859b048200446438748a1fb49ec2078444990f43e464f8b1724f6103c64350f9a44248da87bcc3921eb1fe43b887c9234143460f186190a31430e12187711c9d41f61cf860b10e53e76305810d0bea3e742f94c7b92c62fdc2e18c7b18bd41ce5f28655180d413e5f08655180541164028803002140c6386870b0b461892521cf0b148631327faccf108853e3e40189c31b5a15f4a429289193d3df62578ada9ef730ec2708c3c9e9f110c2238f3b27e53cf61c28f889dc71a6c78b82dd23313b3e400900a9d970c6418d88c70a1a3d3a6f9c619009637ca553c0f719022a9c5444ebd8b5e4772645d155198a2a2257bccb319162bda752cb170f793a8e5428cdd0486310464c81c506c53a7e32788431a4226cc7338e978f3618c2746c6d70daa28aa742c6a91e793a0e0198035165e2ad216ec89b05ba227a738c65507ea06b42218633078a262c51f913a9cbb1db43ba90a89c2b0e6c6864947928e230c0ab828a9b6316d480f4a55aa26289c00886c7234928062d786a91ce925fe3548e9e851f2e8c8c68b90815310a4008401d944e46e400ac97f1da100460098011002a007401f92c51456499452a403f802600540088891015228045158a5500260054008803f051e))) (q (q (ReplayFast.packedGroup 6 0x2c2c302931d0be21c2427393a10736234a25dc5f30bf2180425e4245848a1c9c0ff42998f9e1f1c015884d273212ec14c85230f5e1c74009885b15a6234a38ec2990fa6488214cc4bb002e1f4c8378c85284a0a6438e87bd162e1d9c04986bb23b51d9e00d927e8e3b12ec406924b00250a6614c8766897721643e9906f0976022c8e0933f0a4a1d9c38e8a7089771f3c3e3802b109a4e643e9906f190a43943df801902ca19149f886470d2e1ae435f87af0022216c38e85d32402124c25d8b85170e30ec6c8cdf517412e169528e0f170a21a4824836927aa3d244e4897d1b223484524804b0d7a1b74a2f4b85970a30f45db8fcf173d383e5d38b7517ca3e1c70752a596ee2fdc5c88ba91f9f0fec707c3cb1a553216426802b0f8e30e46428fcf21ca059c3e9906f0c8e00ac3e787c727321a5c7078c369f9f1f1c61a87c710b62e0c3e387d119fe4cc41b794071739383e3df87b107860f041fa83c51a5533fe3e78fce990b43940b38c85236e06743224c85a1ca059c67f87d30f9e3214952808b00ca383a952cc850a4619240c8816f00ea38ec04552198b5a15ba082c6190c12303c0828bf0a33f078c30c8708a2930044406868299bf180466f4fed86be0b849454bcb8ab2110c2208197058201d2593c5d70dca1a64971934894bb29745934189a5aa4be209cd2950d0504160c4861317be415c61a86e50bae047461b813900563004969869913923f6443480ed06d22f2c5ce8d6d1ad204145c141398dca0624309946d186e175c9bd8bdf0982415c61a811d16422b7461c934910ca21a41b48bcb173a04e44dd8a3513d2171c44186ed018e0cbc1e281cd170638441a1844301060b8c952413999c2016c2b78a45113e0b74824900303621cd409c4bcba0ae30d41b9836f16ce020c5c14189a0ae1b942eb861f03122f2c82b8c3516ce1d74372921910c9062682b86e50bae187c61a8fed2292467c5ce8eb710ca1d5408b8c1a830306040c486eca33f415c61a8869233e306a8a4d0570dca175c90c861e9fdb2f2c82b86e52432415c7f68c3483272adc8a48851032513a608684e8819312742da871314460322971c02b180146f632791bc820b04145da52df873e105c1af88ab115237fc2c28fd0a5b7029421088ab11521b243638fd098c318cc318817b089e31824c0c8b50d3e197c05c89bb19ce26fc67089eb1476227c16e858d110610244c049878d3e22d44dd8ce7137e33842b789eb1bca3ac416e8986a5b3104422152d397be300461b8c0f0c9e2c8456e8a9319ce06145184d779aee0cca964c3eb087d4b160e48e22a57f1dd443952b78e5e213c07350019816400460a52a9805630e210fcc6b043e01cca804a75972a29d45c84aeb909e087694d80e70eea41f410e43a195d6357a10ec84b2536306c073877509ae0e84015821d061653b495b86410c8a2cac503940d0022070470a529b81ce1dd4425802b10a2306c1ce830b16564a6c3108bbd256e53b432286411d9a281c22381c1002118868b98c790c414a6e0738b2b05ca0c2c1ce91730eea180c3038ccd29da013c0088e4919f61b3c3a393e10c892aae015821d10e22aac2f95289896e1d22628c8ab1ac23144212801085db0f141df425385da094a93acdd1168549560dd9254a4e31b546495103a2063032912c81110260042881d10317b946462be87b4a26f1a6c76b5103968e2ffc86b8b80a203142c93a50dd893a43746f44abb86c20d7c55d8017049d42e63438cf09d4f3a9c008509397f616bc5ec4f879f0e2f92821d1fd107940f6049809110450316062808aa023490c4554ff58022030c6d24f8d883611127b4c1910779043e5dd8311171100ee087803a8da31b445f24e1387f64f3a6d8d0b917f531c617782e110712bae30387730962410c531c5852321242e455867788360042148c36905222cc475083750cee2d7c94488b716da2d9c6cf9193082e3e3233bc0a70cee0a447508b6710c752649454291814e0a4433bcb6d11664d1a148c0a705222d7c431836925522d4c5b381e30db2490c485841b0022166c403870d0cee20f403284488cef10b433b490b83c61b649218d9916ae00ac5ae8443088e13d445692b907b22d943f3882d16c62d543899231062e36c43028b5a8db30c0c20c84468cef078c22184a78832106c8818010852322e49a340a786d22d447a4837b1662298c5af80a7251222dc0868b6d16ce384c6cf919325e5029e5318b5106f62cc47a4836916ce029c5aa805f082e404420b85d724e2367a082c5b50d32193c8208e6d147628d44be89892202354c31940a7814e2d745318b5f16a20dec5988f4906d2102c7c48b5b0d3216d4082911716d6193c14889c91ed24402148cd211366220c31983c5029e0efa082cf4908160da45a8837b16622d9c082829128ee37fc1af8011208a0924a1084b51cca1d22148c3691e922d441bd8b31081604147c48b5b014e2d745b1867705220a740fe84a685233d2420580a716ce298c5a8837b16620da414894208cef0b9c14d84a786ca02945b280ed16da1fa4729429196c62d747c48b5b049e0d9405280ed02122db436c8cf300222d5c2cc84a71ca61f9c3f485870a422d92053ca6316a20dec5988f4906d200ac02f8b550816029c082c10506c1029e531802b1e922d4402f8b5508160da45b3867718e2) (ReplayFast.packedGroup 6 0x27945dd400b8e3e002c3aa872a8e3f1c7c42b8b7109e22edc0058bb50f0e2d541bc8e5a8e3f002c2788bb71772531c5da88b30ede13a65dd871f1761002e2788bb713e62ec400584e91776431ca638bb50e3f544c38f88a9114e1b1c515471f900e3a1a274c00b09e247ac5db4039911600e2005d19721c62ebc274871f166e2ed443a832317762ea42788bb710b22e9c6af8a35001621a434b932b28bd357e4f98bb10e3e2cdc2788bb706462eec434886528be1864925400b99c213c45db889f1bea002a59bd2e323ce2ed2395c4f127511c7e2788bb70e561c7c43444e989d21cac38f8baf09e22edc5d688531a7a2ee2274c4e90e3e27cc5d88d5f17762ebc4298bb909e22edc300885b16e20d1474a88b3166e3484655924b89e22edc4598759176a2d542d1830b10821efc3f0887f03c2192c8664b378e3e18046af8bbb09e22edc689886700ba0fd43ac8b37176a2d54746c1e31c2913a630084f1176e13a41b4924b21ce517a274cb8b175e18044f98bb11abe2eec2788bb710b6214c5b88bb9116613c45db886700ba1d6459b8b55071a13a26afcbb524e2464c5158e8d1155298e6af84b114c6314a7e7c4b11f9d27ce2788bb725d62eec4f991eb9166438a4f9c9f323d61c7e1a284f1176e0dbc1ba871f16e2020c59b52eb82722ed24f2d19513c904e68ca880102714b8e2788bb7175e216c6fa8b7093e727cc87152d5882651da4f9cb8b0e5627cc75b8f4716a94b4e2d187df208a1a0a7a3c4f1176e3d1c8cb49f389e22edc45989f317753ade1218eb7070e3fea964c38b10e54abe69191fb19ed4ab60e28118a54b07e410c4efb89623bea93fc9bb0b8d492e5c584e90e5548860f18389088d27969218d612a2627924f9c9f324863584a8288aa9e9f2e9467a8bb0931f11c44c7858e9adb0c2c20b8d6d1ce2363c0dc92ac9ce3105c6a2c387088100e618585a30f0e39a442087c90faa1f746a48dbd291607842c28fd3088a0bc401c4c878d8a042c6a2478b86ea34ea005c4f1176e16b43958b8b07ea002c2ae86b113ba226c5d887e70fde21a44328bb517660da43aa86911f8243e41af947700ea321c4f2400b80162bf455c922100b1002e2788bb70b5a1acc43490e706d206841fa8bb90e562e2c5b8945f06f2078c5aa8e710886111c7a7930d0f162eac15f86bb001548861fa84f1176e1cac16e86970d522eac8f58369175e216ca2f81e30886111c7a782bf0015483e124803aa3d713c44348bb6a3cf1cac5c59499248622ac4538429100e27928edc38b2516105ca4b82ef06bd1cae39591c389e22eda8e0cd9f082e22a490792508e571cac5d38859175d46fe01681d2a1cb00b43764fc58d4a46fa395d0e310ea531c5c590e50e56439c02e8b708e57465c59b85bf10c221d4191872b10bd3abe3b591c08e5721a443287551bfe47045d88bb50eae0c2c5d28ff92472012c393872b1f8a166475784fca383045c75b481f903e2ec2872cb5521ca0de48cbcb7121cf216c5d750e5a1c621d4a638868830b339c0c29138a1c72ee4863c853175d42cea4c9143070e105c6cf880706c2071c01c4b1ba28637fc9578b1a927324e411a5099835e06d49ac4a539cae426482d43f7862e231c46188f307ee294a7e7c601232d3e1e3028f949e13130c2e2406780ce171a630c02318c128c62df8a308f63175c3d8497f8e2625fa768c861003d3a8e0e18f0898830c3c8634af798824ca252ec80b14b916ae3ac8af682df05a42d541638ff22b8a045c163011505760ae808a82d305a404541138226022a06dc0db0115037e06f808a81bb037404540e982de022a055c0ab0115006600c80e882e700640b94017802e05ca08cc0170231383e21480889b232cec59f913b16993216106827304ea1e040274c4787264b22620d399186f470c9454c138096311a5f1c6ab01f63f625c2cb7717ce2cf40698e7c920f438c5f14195832a062c8db48d3818e44e2406c6551c5d1f4e14d82f28f9f289c45388ab1022106c76847b1a7864c9c2f08de901ee2ce23d7c8ab1152204c9214767a3ce2f7a38ecd8b18290ee642d8859077112ee32f8dd0877312ec3e38b830056004c3e787c710c21c749a187d30fa20ee461f8c1317c64f448738d911882359c407858300721d9c02e8b4c8ecf31042498243071a3a8c5fa89e107ea488a1dcc02b00261f3c3e3871d268632141dc8bad1a7a21947a3836906de1d545aa876717150ee63e7802b0026218438e83b928791d9e08b8eb887731f443e987cf21ce00ac00987c72686303c02e912516922e7408b82430772203c91180388e3b00ac3e787c700264d0c64290e50f7e12ec42c8add164230dc61c8c0f184a2ed45c18bdf28da234c72b91251de228ec51a8a3f00ba2e7485989bf12fa33844f78b4903be04140259013235e3c547ef8caf120e1c268018bf089771f1c4268c34853350aca07401390b2004a122d06f23d5004e009884d00560a643e787c72732321487287bf048a30dc61a8c25176a2fc49bd885b11a62e0c72b837b062228ec5a4897d1256078443287332166178c30c80ed0a310916426802b0f9e1f1c9cc84f280271f4c83790e5284a1ae400986450a4a05960b2808a8027213414c87d320de321487287cf0f8e509435c93f124421ec432280130316091435c8645003600ac9cc885b0976)) (q (ReplayFast.packedGroup 6 0x2004957461597b216b499b8c0918361db458a8a8715a208745fd8185139227ac82486e909263c243a48987100230820c9cc1b0eda21ca058c861183602c40c991730c29064e96f94b718420e4442780e717f62f640588c17268a306c8b990230bb62f140c98a0117d5185660e839f0cf5064e42780b1183604346ef819283e3213c5ec40b1982e4d1460c87c10f862c54568861b0c16185430e8c09266e2fac5ec80e7178a319c2d6849d17f63fdc8f583d7139227340588ce71366322405c863118c21e5c0f887409b2b1e5c318467b90ea307442780e72126305c9a28b61010e30645cb822b1b2a308433d861b0c1618745878beb178a176c86e467b90a221cc6518755144619ec4fa83f51c8644226cacc17172e307442780e721264d145b08c1b26ca408c2ed8e3513ea214465189ce843b00ac42885e9043a341e02f84f098cf1a7c58789ad805630823c5c8750f7e306c2f6858d183a168c5e291a1010e365c5b0474d9aa20f2c18885b718ce0cd22f6d04522b624922c6c58d18361efc42884d7109e2df45a18bd90bda2f145de91e922ee168c2b7884109e210dc79945ed97b2306c4288b7d01a62fac43a84c118f2021c5b080430ade13c46fa85e918422fec6d88655214638bc0768b97071635a22b7cb6110ea021c5f585ad18321f043e18b15150e2b4471383cb06222fec6eb89bd0056254c4ab88770cd23084634856f1e1642822c6cc1b10ea1efc49b89ad097212dc49281dd0f16042c0e285ed16861c3c38585a10b1a30744288873109e2df481683691556034c5fd86931b3a3d747b484f08b1b306c3df89ad0972249449b878b0b1a042c3a6478b90ea306c52d8c210be61bec30285fb183a2d0c3c592c11a22217a52dc41b25711e2e3c58b96935b1efc60d89371cbe30742fc85f10c0a1d3408a8e1f134341149448112926f1b0436289248e9b2d0c60d87bf0e9a071c36089248e9b306c3df874d1006456a3a6cb9718361efc3a68925a08a004418188388e9b0dd460d81c5257216e669d8c208b1b12dc25c811508f6044a1ccc3190731082e105808c83a70e340e944d58bea17c40858ea487ab15442d243a798361dc45a18107096e2c545438ad110ea0da40e98b97074e30749d780dd03b203140a381c102d6070c0b485ff0c0a2fec27f92b9175e2f649bb81851842459ca2243a78c1645ca196cb2b0021041e25b84b9020d07de5a18755183607dc085904525121d3411e908283ef2d0c3aa8c1b0f7e0cb460e81f7184220048d0432d8c1617d20fbcb4306d21d5460d87bf11664ebc18581f727b60a0e1d3884083ef3bdc60d830b1c122d0c6ca933718122f6458a8a8715a2306c3df8a47149a06144f78bfb0dd2341c2c490451075074e0868d1c82e313046e18c170eba2d8460c87c10f862c545438ad1181222d499c8121008a199444f889b11c60fd454a8eb11d722e5a022cc091166292454381210cca4ce452689ef244e306437388df0f8625f482f865f02e2130443a88651b86305c5688755148e28244d08dfb0c9e150c69d808704ae0da460d87bf061607dc08e804503a60684822883b0b121bc426a81a7034a124c2f0874d108e088c1218359172d074e3e188cd124a018c4d888e320be2a540e986f114b613247ce85df108616e41418e0083ef013c6e2808e824334ec4599339181207dc5248a47149a25f469089ef10ca220c913858d0dd21bb42648a87056606042f288cd024226b20fbc8751a76021c45993391812306c3df889b0fce07dc374858910ca1d5411bc30b107507de60488b32672226c873889f05ba21d469d8087098227b44f589ef137e25f469088651106370c60c8ad1150e2c543cc879503ee41c478f910d175e2df442e804083ef1f041598875010e095c7ce86e711c63dac1ea84030b9e24dc2dc832d064a08dc0fb50e78fde30627cecc190eff1f0c55f4087983e2d843bf8c1d06e62e5c8738f9d2586306c0438dff06d251dc00890451a220d7c124899d096a1d2497790ff18414bbe3aa8deca5871efc60d8f9d010e439c60f8b610efe30741b98b971bfe41149618e87178a1d7497740879f3a307c5b0877f183a0dcc5cb90e724da021c79e92ef882e4b8a043d0e716c21dfc60e8373172e0da46ff8c1b25de105c97a92b1232e021a97ac41703c64bce45492511b3d4bbe60f877f183a4bae93692e39bda3082925c6192199173e35985ce8eff1dfc7ce51eb904224b44a88ff69f3b2d848738c1b0f7e2df41b58379172e30747ce876d1bfe411441b92010e9215d40084f9da1ce306c5b08b7d06f230741b58b97109e408c5e28ab71f3a176c0738bfb104230645f58c17093a25fc96f8c209fef2c3ca504f9da1123fdc96f8f9ca3cf104c20a8010a32f201c45450e796862d841bb837d0a623072863d28d088611040f08ffb861201d27c6d24311593d1e40088370aee33da743c76f0b3220da6fac80119d1357e6af81bf002d357ea2981bf02e52d560ee8f8c8e3f48c4a0f924289d33fec1af400ba18e13c45db8bb90016531c5da88b30e3e13a2005d0e70016357a40fc76b07c9002e2788bb700162e944328f4710d21d543ab8b5506d2207a6afcb7109e22edc6fa8b8a8e3f13c438f8bb68fe71fcc66c4b378ff622a445387b50afa28aa4f9c7f913cb393c3488b168e571dc48d0471f9166) (ReplayFast.packedGroup 6 0x1b2452d41218506306c3df88751172468427340458506306c3df90450bda30240228bfb0c9e176c610823700221b345f58121145d1b3611b801118360a0c6664237983641143df82830bda302443a85db184208dc0228bfb0d36193c8cd8247172e0c0c41d858915de21a41b4808706ea0dbc1208b4316fa228442e8bc50db62f622edcf47124908de43a8247172e0c5c3df8c1b050617b4604804517f6466c822869b07f61b745248a4d1bf627bc3668c0918361efc43a8087061620ec2c48aee808b1efc60d82830bda091c0158237175e01145f589a1005630845e285db18362c76822874909720cb24d0c2470f7e306c14185ed005608dc5d7804517d64114805456f8b320042022c8751842466c6048b9719922684022886916fa2f14043837501062d0a11bc02b0f7e306c14185ed208a091c5cb8237081a00442ae8ccd17d615bc517ce87178908de0158247046e2df44d0cb9706de16e211bc02b0f7e306c14185ed208a091c5cb83d918ae0eec0b389a117d628bc04a855d0ade2f149318599046e46a22b7c87518424ce48cd8c0902420114332856e945f00440618303051a2c7441d855100e92686822928901d2333423d4955810e21aa2b7cd291e2e2682141cc1b10ea1dc40438e5a848f306c43a8247050628bc610916b16c2021c4aa838b25aa0a0c60d87bf0eda20dc3a485750ade0042694c7c11831318632a83d695b7213c2f44a2f8506450a0f8c85109e207c45be49b98d821b1400845db90ea176a4d0c2dd1f3925564aa8c1c8bb72d8404389548507306c82282830adf213c2ed4283983620046109045048e0a0c60e424798362f1412382e390063df2123cbc515b60b8c60d876f048e12ac3a485d3100215bc42889a118c213c420f8d28934336cc4dc804c8adf21d460d84ab0ede1d244008c21183a22cc17184e7810e21a2123cc1b178a1dbc273856f208a091c008456f85c636d40268b431342306c3b78e5316fa397c7528c1d1d6228bc5ec856f175d3ac643a919b00b93a9660d8db309e207c46044e5f98361dbc70f841f02dd394e1c08adb20d9139e5e284e71b6b0e2456d8d1da3ce0d824dcc3912039139e2498bc510ea0b8c0438b431a3a139c4d08beb181221445be884f03e213c460d8bd90bd216b425d8bfb1376016c4dc8df518413476171804d18361efc2d18d1d1b6a30745278617109e004486c81bd261e123a6dacc1b0b461dbc3df8db49a3b306c2d182e3009a1dbc3df8d1d183a36d641b887505c6021c60d88010b7134762d18617109e43646da870695b72b6c25584af01da26845f5887505c6021c60d876f0f7e479c68e8c1d1cbe17b42d181dd038e20dc386884125721f9c1848c2120de22cc7298bfa9cbf306c604813d2572308445a88689a3b479c1c58925241e0d7a56dc0ed13422fac43a82e3010e306c3b787bf1c3e2b6c08481b9038a071c01d804d0e921d3c3f3880106b6308472f8c09116a347272fc76f1b66168c517918108ea110c8188841218e0afc93d81009a3b394c4348bfb183a213c10e4adb9836411456d49a198361dbc2588e1f1a3a04544d04d1d90ea0b8c25880870bea180430384e7981234f460e42e398361efc1c3824324c61dbc75c8d1d038a004482282e306021244273883a850722cc43a84c110d2021c12182831c871054911428390ea021c1b48c1b009e4c220b8c75d16c222cc60d87bf10d20da49d7817106160a0c9dc4e358d9e1b2c0084e09a68a21d437281f1183a466c60d87bf0cbe449402e950b1cda36745cb8b430b5a16bc51f8beb17f627bc185810d07ca21945918ddf1076162437486971b52316a6efc02b1046160c36585f898cf20e477f882283e3306c633876d109e2f640738bfb1836319c3b6887503e2021c71380b11685319e43a81f1010e0c8c3728c67168638240158ddf17f5319e43a808718c2306c83e8beb0f7e00ac5fd8c671e8e249440092949c1307c419186e518c107c67048c2103e22fac45a8c1b0f0a1efc185907d1082213c2c48bd92536197c5fd869b20a1382660d878506221efc0158bfb0c9e0c2c8d08eff2326213c400801117b24d1420d85af1ebe338c5a141f18dca22d499c8e090cbe07c2704cc1b0f0a0f2c3df931b09c1377e71381f09b3b21d4043919b247d319e604864f16fa0f2c1888c1b18ce2f14811884f168626f45ec4c67862216d460c8c1722d2288c4e44c61a9ce30222edc09118361db44288b7d17b2064c1c584151d6e37fc1b0835f168604541a382490ade238427841938bb62d0c1cf81928bb716346048bd9172e176c5e28c1b10a2328c630933716fa30643e18a8715a2034c1b68dd1137627146738ce112ba27ac19a8879079613c46fa85e918423b8c5fd4c619812424c01594e50439176e2c6933717b2306c4288b7d1812408c6b18b4317d6319c876458d98361efc2ed876d0b1a17b22edd34501622d0c4278bd901ce2fec849885116fa034c2ed8ca3125226ec89c45db90a2213c60d838b18c245dc63c85da98c32f6443a80e717f6195484980b11686305c9a286e518360e2c8bb8bc523b63084a5b8a011b6e21448b98b7d010e2d840698e270086171c27889c51ad224547f849878eaa463c93646158086019a0c9cb97183602c43b6811d109e064c30d860b0c3a30245f58bc518ce185445a8c210cf7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176c92188a5102620241759345007a16340c08a3b0b1d0606448900512c624ac18884f10302409a2edc8ab094e306a2ecc09324a910a61d384292486202460d458f8ece22122c6c3c507960eec2784429874e05c4762802b109e212c45595131b7e0bc4008859710321c1c91881e1009a1a4c2aa84fa88470bc4a0443a79152229c20c92428707423c82b418583ba00420c0c42125b61b4c4548d3f07221b2492186c705d60e0a0b8c851030205c40c284270852073e9218d61002106160c081cf02e2186c3078603109a14c44368b97030a2d0c1b68e9507ea22444b180f71902259c4a88e330bc61a5c2498d610836174a0c0c6e5030205c420b884d0c06073c27888910c1e258c30b861b178a305c5cb8b43093a0c5c70289c914aa540a0e8c0d31689073e0b884250846004492188a7100e15e421083f50c36183c3018bf117be2d245ce910723e105c6301860f0c2e186c3d7818503a205c445481cf1156531492186c705d60e0c42888ab0d2e22444b187b112a244a21c1cc6d24ad0ad65ed8e27168907de32a913c83a3415c3d781d1109a30620e8cd2309e2185c30d860f0c0600ac0e88bfd0a622d145ed884b18520c8c713837716c6213431041f1967e034c5ea41d1830a180c307861b0c2e476c389889112c63c8c397892d12a23c843d841cf9d3a40420ded27d202106163728181909a36da0b8cc51056a490a0a4c8b51476292478b88e4827b193c2da91a50f42477207accb5104503462da86ab01ea1782058c655030901163628fae807b00f460e884f007a30744288bd9007a307402280e717f616bc32a81f7268a306c5be80b118420344604812509e239b418890ee824b3a7492190f281a300f460e80b118422df45ec804501ce2fec2d7865501a2306c2ed93450dca38242788ce91d3a10448798807002a3fd45f5813d03863f845cb90ed061e2d0c745902320a902c65be8bd9007a307402280e717f616bc32a80d103ee176c60c80b11dae31cc93a40d1807a307402280d1184205240738bfb0d3604920a4c03d02e1034601e8c1d01a204962c68c0881a300f460e869721e607c201ec1f70bb600f473940879c021764251403d808a0e9c9368875010e30240fb80d1007a34f206fc0df0291034602283a724da1d540c08beb03ee306c1c388690db6496c5be80d123ce41b41c193cc81a32df45a185db074e30643e18b1518360114936830b0eb21d540c08beb037a30842608087181207dc5438d290f7e024c04a855d0b3220ec2c2857f25ca2f6499b887d039e0744068858f137e243c89c93f90b9a2fec7ed80491bbe03b4092458f83ee176c60d8a3b1492521c8af83c507ea36220e7c0870bb64cdc5ec8c190f862c5456881bd1842130460481f7150e34a437388e31322163c09181cf11de268451d8a49130d26864df93f90b9a3f6c238458f898234a454385db18321f0c58a8c69136e163c4718087266e06f402294b715a2308460481f70dde1bcc35289eb13d223bc6908ce1130f521c8d7926a90fb0734766918503ca190c0bb8bfb18d246ec6ad46db8c12012c91c8caf03b23e547778010830307dc432808710ea06f46109339181213040fb85db008a2a1c6948c1b24da0c2c60c8b150f863b5c69d8a4d06d227bc01e86db078a21f40c091830dda31a40e689b7087e163c2ae91e68db721d402281f7010e49b42ed81bd1842302469d933918323b5c01e8a471a42306c18587550bae1efc441864b0c9e2fec36d883b207a49444c38c951045261e91c8a0316451b6e2ed8c19010e30240de8c21267207dc76b804524da34ec52689ef06d21d5460d87bf0b121bc40e686da807b023c01e93ae8db70c2c8d08c6705e2111a0dec087181207dc2ed804518361efc0158bfb0c9e06f45f5869910ca21a4936898706d20c2c2c485990dd228ac4f58e6f088106f660d81bd24e2176c51588aa837b021c604802b17f6193c60d81f70bb601143df86db0b1215dc51581bd17d62554181880910721e1c6ce41bd8d2e175c06186e9037a27ac690886911060da483d46db983607dc02287bf0db5255636a91c6924b0c2c3c5408783ee011443a8925010e48fa492cc1b0bb61efc185878b1b860e9a3c5c5a324591b6e4c388648d9b196c78e45db808a305a1d3c1f710c9091e3428dc083ef21d40fb8c1d008a091c9368954848f21d40fb8c1d116630840158bfb233601149a28c1b0f7e0c2c1238419283e36942d086970d861bf4a498beb261a38545d785b5172e235c5a142478f7e306c43a81f7183a466c4598c21061634d4022801103ba106c2238369048e168c141cc5b10d5091e43a8c1b061607dc60e919b0f7e22cc6108d350022077420d844706d201144c3886a83ef213c02280b103ee2d0a00ad19324e200520fbcbd9008a039c5fd85af10f221dc60d858d181222d4610885116fa38246e884f1137627146748e9d082243cc4c4895d0b0a3c8431989430022053c5cb81c71fc1064e1878d31128505c64278c1c808b091c0228c1d109e064a090d243114d011643a8c1b0242200461088b3008a024c1418247172e21a40b8808706ea2f140728b4282e321d460d81211002308445980450506091c5cb886910ca4ebc0b88369010e0dd45f581f7074e1d1c10544e783ba20b42d090fc82430a0c60d87bf024230243c58836846f) (q (ReplayFast.packedGroup 6 0x106482d8d83036e42fc0aa815706de157477f8cad0f7e1f1c0f58885158e3e4c1fb4d8790ea34c455992470e4630246a88c111b0e00ac69083cb06220c8c7798335191e1efc4428ee390b213fa647c30b0efa468477f8ee3101242fc5eb8ce3191d3bce1b790b3036d361e1e5887506460e941008e8906f20dbc1bd80a7036e2d041858215082e39c46c38e149d0f1df48d047239a420f2c698802b15663ac4327888511722a5c5709247129625d41888e87185e1f04779855d232e0fd482d8d83050a054c0aa87229d232fcc7488c269de753444558d23184e22a44048ef31d222fca743cd21079634c40158ab31d62193c44287bf11723a1c9234ee38efa0c2c3968eff1082121c24285a49d731df4185838704f93ac660188b917f12ace0158d21079621d444184ff10b22aca74ec9751f261e7474e4ea58c5a16ec0f594349d0f1fec45489750ff634c4a6892711d0d3a767b383b09d2316d451141ed85624af40f64e879d0e229a698c84f001d007694a91910185003e007884d1a62308469083cb10ea05c427f8885007a00741e5800f109a34c4610887502e213fc69088850f7e00f44ba905714de1fec743c8a907ea072482d80c304fe15f43dc4e7381a62d0a698c00f1a6139be76392c4801f213c0074e2d86da38b436e400f9a42003c816901913cb197c45a8e6c91a71fe44f287b6801f40b446980e71aa239bc4268f6d109a0f2c18884d710e62d0c30b86ab0472375c0278b970402003c5b04e6f87960c441b4839f066a034c7ee4e5f89ae346e3b6905691a7412c8168d21079644ec45a905707960c444268c091aa2339c1918d1b172e0e2c8bb8c7916c22adc6eb8b430c36234c85a4d1b92862d0c1cf9023211e2adc5b0806b06d6346a4a5c05700a601e403d805500ee252c55f4e539e8a2912551d51323fa289c090494b929621645824739893a1fa439c4a599172336a509c37906de0dec5788af915da0c2c20b9220929734841e583111296221473687bf1c662c9445988b9165a12fc5888b210b5e394c58a85af139e2c84551807b00f201dc02b8a5900a6015467387651b9e3e44511871720261f144638a129ca701ec03c807700ae014c02a95130bda373c59b8a23151d252e4a58e41964a38ce03d807900ee015c0298055109a2afa4a5c655097e2c3432f8b111aa20f2c18888b300ba2bb44a585ad0b822c2419a914d06de2be24a5c94b15e20c441e58655097e22cc6908e570f7e21845868d5119ce38cc066833904022c5440f8fbf0e5938ce18889cf1a4212fc4598e5700f201dc02989751c66246c4a4815b004250d2719c311139e2bc45518a5900aa35441e5893103da3a241b78af91c82231c38b8e329c831c54719cb151d5e2c624a5cd210caa12fc4598e5710c201e403b805312ea35441e5831106f2007c19a905b1b0603342e0815b139e24744a5802088a311447f24e098a8214fc44249958606078c9ed844700ca4b1a252c07300de1a4a229c4530c624124299856708e226542524ddf9a122db26dac3431b3b216c10d4d3180561d12183c84d005630e4698906f1b6a377c6ce87d9060e3bfc420838723ce1c0c2234d3190a600ac61e8d31182a00ac69e8c3e9b6b00ac6988db49bbf00ac7b88dde9b3b00ac3c58ddf1b3a418a6efc02b0e8a0f926dfd0b10e5936760158c3900561e2c4268c3d10ea30ac6988d9d26ee41bc18487d91082168c6d9ccf517a1367669888688f17216c3c54d5b809e3be23c5c02b1ab62e8c61c802b109a30f442c8853187e2e241878d310c9632bc6ce906f1b660c243ec884116da20e43c585ed0dfe0854273872d177600bc1e5919928a1367642688531b39356e0158d311ab61d146dacb6d187a214c9548caf1b3a36ce0158d3120de0c243ec88410b4636c66cb8bd09ab700ac4298c39109a1dac1cd8d310056075c1858d9d20de078c10a87d9088e1cb47488d5a9b3b00ac61f8c3d1a7a3052075c0eb003226741b04d3190a6216c015884d187a2e2469492a906160da442c881f27aa0dec5a78dff1a6253b46adc30b20de376c8d08eff1fa134c6015885b1712213461e837b169e34a49ea881f10b2214c1b483b900ca15646198d3120de1f6461c4d3197ca30fc4308c1526ee30e434a830b032e10fc205811710ca2eec61587570e262f44a8586db12c534a63a28b6d06f230f265acba306e62db2657c76507c932563b883e499173484190431d863a24a2639c933040d31b6121827498af2334473891d118e113c0364c51a8ee51a41b04a5b8586066403a461d8c3a0e5a517cdb116862e5c26f8bea940729cc83f49b78b3a120c28143979c52119c3748397209126868758bd6930f13c41e59058921f1efc44248a582161bea43ec1dd21f9205e3b986170b46408c426878f009a4b4c255850328364e4a20ec3bb083e1074008445f8c2e140c280845f109a213c247445588aa18c2409d0491392339c7144545915247ec453446988d215123d7c9bb00b62a223b3cd69068e4b42355c3cb128518863fc87b68c1f1ffc3db45db9c823e5c2c085d9a3ce3e222c7c6c100210afe20b838903c6488422182bf191510a66ba860909623ddc3b4810b0be2161496b41bd80be17a427841818cb6239a0b8c84d08520e9c0b881811002205c40a81bd248617640084181874e00ac4278531217a) (ReplayFast.packedGroup 6 0x354469083cb10ea0c4419183a5169609145f080d31bae1aac19a8b69173e0da4185827d04ea210402782430f7e3b8c442835d209e337c05a42459a620084188859b0402307408286bb0b0a1b0441b8ec71b0d04162cd87271dfe1cb418484870d0a522c03a4021956634c46a883cb10ea0c4419183a51d120ce41b4810500424ddc1228c3d1e8e12145a5836d01a60ddc5cf8be116d20c2c3be881f1dfe3c142cd87278fb21f84342948a890b3d1c5598d3106220f2c6a88e890672031c0828021048a30f4570887526ee008c1b4894b1366348467381e30e4e2da466d836b173e3e94958810917e600fc2ae848517c216b44e7890f195e1d94601904f184e313c3548631110a1c5438b853713561442487cbf317c216b44e7859b15c23484673896d06123c745e682f7121e28dc325906f110a300c3df8e9d106e1ff4617490f8b361aec2c2904f121d3c762cd932b24ce1614325890f921e20da242c59b0c2242d49188ab70b0212143bd84f88e4f21d45598d3100424ddc0f18f4706220f2c6a88e890672031c0828245187a008c1b4894b12ea0c2c3be8e1512da0fd482d8d8302f602bc0fa803f01120bc413a87271071357601186670b823c7447341f584fe078c70a8ae11a42339c0d081c9038a4cac6ae8bcd0c2218145f08bf30b5a273c17b81f51e9a231c38a85b7184e30bc676c7f919d93d3648d88e702b60aac32a88849e8f2acc69883cb1aa23a240828021048a307266dc143028e186455b496d83c602cc9ed49198c5a19aa40fc30b23ce111c77181dd124a00fc0278300848b21d49bb836906460de41bd88b3014e4f545a7830b030f3db40f193db23ce02cc3be8c208167166c77f883f1e0a01948b640219aa20c441e5833900463a244a589751a42395c4418543030e02cc12288cd2012247447f802106f6273c3ce83ad076206b4057881f02b500864a58d210796220c72b85431aa20c4419c8023030e091480480b3156634c44ba8c3d00422e7c4e783fb123100861888d310796354419c802112da2d2c06988f092db04741a28ab31a6230f469083cb1106395c2a18d5106220ce4011818712960914634896d201202cc744837f12df348472b8d3112ea0c444e7801f12331e7482d42459aa20c441e583391a42220c0c38e571d122acc698897505563d341d881ad015e336c32a823902b6246c4b78245187a0fec7a342459aa20c441e583391a42220c0c389751cae0aac1d880af1e9a06b466d865502b6246411c865f0b7e0fd43e182a7016600840828e891566252c43a832306f2029c3be8f211ee22d3c5a08b471b2200a41198245007d3dc61fa8f6d0cbe16fc1fa8875182a303456690c31e1613bc92c89dd24193c861918379014e0dbc7be4cdb9aa20c441e5833912ea348472b82ab076202bc7a681ad07ea00844418187020a3a2443a83231e420de41b7837b014e036447d891702b618a466d8f711efb2e5474694469ee3216459d84ff1edb0c2c9104f219a623c845f04f47803e0dfa790c859004123f601d8010816700846a8831107960ce46908883030e395c7448d31129625d42e080b31e8e0aac7a683b1035a18b40ad891b11fa3c827a3c0b30b82061c2a18023119a23fc790c0d906f623c2010cd5106220f2c19c8d211106061c0118e891a6200842e080b31e8e3c8406c4f479a420f2c4418e570a862acc4a58975062223ec47f8917119a0aac7a68c2107620ffc316815a804335441e58e891a620084790c37b1839008618889cf1a42395c01e87931aa20f2c19c8883030e150c08280231d122acc698894b12ea0c8c60e8ad1184240241bc93af05563d3405390c30762305c05787170e2a2324465891d11fe2534010881fa2760362082cc1b079635447448d31186a0dec5a4836f173a0c4419c8d21156621d49cc888306465154063836910b251b479081e3103e041475b9068820b041479c4ea58dca19aa010c3fd07fe00848c44c2d9a420f2c441865b1cae150c4a5897506223a946164f21980244ec5ef4c2d83da273a559c6371e8e2acc1d3951310220042559cab31e4230b27a3cab31e424672799c19d0af21c32790c3cb1a423c8479988849e8b2b4c7c64f33956600ac60086551e47427c5ef4f2195660f2c5498add00563004188894b0f82306c74e89cf0b5e41e2784c94b1a420f2c72b88830cb63c243734f1da0c2273a779cd211cae1e4c7794f098a86252c4ba83cb06223a7475289ce9def1b649214ef390b200f274ec71b0f863a72771c44107f23faa748cda5100e06148b64e4597b219545fd4d87989e30bc3e38c1c95672acc40388090022106c559863710124042627ce9118052b1e5708a97189d2ace1d386368e4708dc2f646379a6225d41e583111566491c3918637158e30343fd87b704fe39141d64ac79aa20f2c1888d310e4630446c38b5f06f232b41018f85156630245418acd00563ac44a58d21158e22143e08e9d139e16bc42c8bd6958f21d477146378e46361c5af8d511a6230441bc8cad04063e146048a83159a00ac5598eb110ea491c4a589b312ea34841e583110f7e1f1c3f08885158e05dc32c8f9311ce3d9c75283af286a288c4e783f529521e9495c86970c6d361e6988723182230245418acd00562acc7588875248e252c4ba8d511a420f2c188877d0616361c1fa841b082e))) (q (q (ReplayFast.packedGroup 6 0x3854185839b0efa09d44b680890392068448b827d27b621d40fa815b033204fc3148c910e150406570817702a2054c3f088bf18061cb422584890cde47ca05ac6110c0a4f7a03fc02112ea34c461a81e316d238541fa905b1b060804012894b07960c4460e80af02f6031c0f18e1507360c2c3be81f512da022413a403f90ea2acc698818126ee000c5708099004200944a589b312ea35446908ce707960c441028203016a0da41c48335173e3ad41fd817b015e416c01f8bcd03da18443028be117e616b417b88cd11d6238c80a891d129a1d3422890a7020201fc32a815a83db0f2c69089b3129634c401080250132000c0c0887515664ddc1028d51062202d41b48335018e25d41c48b9f1d6a05ec1fd905b007e2f3413f80af183a078c6738245185e23c42df81ed1806413c4428331201107b660e8c350f8e0d743db81ed23f90cc62d782f6848b080c1028ae11a4209144428d5d0d39091657087c10f3a1a747c089ce83db095c55b8145183a080469081c70e16192c44287bf0e5a119c08087c110b20ed4617410184060814570802519ce383434e403f983a078c61a8ae10b464cac30c877b1e3a433442c86970c9622143df884106060c2401f906f0d8a300c41086311b9a14dc80440b59a622acc0108099000630d443a818126ee095c60e81e3129625d46a88d2119ce0f2c18880b5173e3ad41b58335018e05ec0578cdb01da0b5c4b389510202168c99586190ef63c748668995038e00fa080c25719b603b45708025179a2adc0a686110c0a2f845f985ad092a0bdc80a40b59a622acc0108099000630d443a818126ee095c60e8203040a078c5708025129626cc4ba8d2107960c4419183a5256207b45f9810106ba1dec3b28c03156e309c62785b50d5209147c889470aba3c2c05a8d83110a18c429b8f6682030f2c69080991a62000c61a818110ea2acc9bb8257004230740f192b103da00944a5831106460e940808ab7048a166c4b6890f06121844885424583c64ac48f3803f2442110c08483092116050a080c1e310ea186478e90cd23ce48842218309020107b68448ab726561dec78e86c5007d0606698800315c202640108025129625d469083cb1cae220c1588543030207b482d81eb07ca095c804879d004200946908e570796220c2a182b11296238c5598d3110ea0c441918f09139e50f47d58ea483db00840128d211cae0f2c44185430562252c04c8003030223344b888ff1a6204746a8831107f6007c0f6837f066a273c2e0922a830334c44ba8d51079621d41888323074a05dc332817f1e2230441d7836903c60fd464b4003813200841008d3112ea354469083cb06220c8c45988830662000c332865b02fe3c4412283af014e0fd41858f2124422fe464a8ff9090e01f66508864800734844598e570796220c2a18021056200944a5897506222334473891d126201f440d8257000606041f2800503d60eb41d883ff02b50f960108d211cae0ac41e588830a86252c01291348007000c103407d8042009469088b31cae0f2c44185430562252c466891d11c60cc404c897506220c8c37281e3048a07b424289cf014e38541fa905b1b0607ac05e862d0cd6056c03e8faa866334844598e570796220c2a18099004200944a58d5106220c8c56e909d030230041f28c0f1e4616fc190848503da0cc44e79441229a4dea1f2c8b310ea34841e588830dca427ca364099956634c443a809927324b7461a4099813234c443a935707ca34841e588830e4e1ce442c8d3110ea4d5c76147398cbe01745a047279a6221d404c935724b60f966908d3110ea02649ab8e570796220c2a180210f7e00941008ab312960c445a58f29182218a41ae89e51e3e2f841f28b6903da0c2c4e78727173e0e1c13e804f20523072393c021004a348472b83cb1106150c158894b119a2474698897506460e9475a80bd02b6411c84c8e2c890f0e1c63643e58646095ca1e40999a62121c5a583e5013104163ad87130e71026669884871696041404c887506460e945b4881f173e0db4393481f870e207a393c3cb062234c42438d5116960cd4069869c890f041404c86e51aa234841e58875074a22cc4418245090e3c44242448786460da4a23881f014d1216188894b0042009469083cb1106395c2a181ed139e0ac4475894d0dca25d46a883350b8219ac0c0862d00062b04779828a848b008469088b31cae0ac41e588830a8600944a589751aa20c4476883791b060cd4788900912de170448c41058eaa0914a1c88b31a6204145548b310302325459f41818042348472b82b10796220c2a18025129630b40c043e59a62354418883cb1bae1a721aeccaf183902d66988ae1004200944a5897507960c4432d8659016a0ebca1a82a91ed502d632c865b1a6200844a5831102ae02d4a6b8b68816b2b840129015183a1d947c88c268133026405a82459a622d2c6a883cb062230743be930516d102d601080251a62252c69083cb1166395c4418543056202d40828aa9167e3c2432d9008820b1d541bd8caa816b1efc65783e518de00f204cc59b012600841008d311a420f2c1d280b51166395c44187bf0c963bfc41b83090ffa16142bf8583007a522c082872d00ea11f42418a37048a190c04c94530bf1091669088b3079621d402e8d90816b166c01082011a62) (ReplayFast.packedGroup 6 0x8663c802080ef2e4459a8b8f1726034c3548c6080af29d47804055946631ac3db40538eea202c2a240039c8201ec03c807700ae014c02a8abf16420284102807f15e20c2c0ad877d00062cb40c08b190482200411b8293107d060603f8af102b62cb412281811601056e588885302b62ca2001c0a1162a000c10c8b10800740945828307097e2cb458a8b210562000c0928afd00fe2bc4185885319ca2ca457a8e2715da078c1cd8e8d27ba1b640598676860f028458a82059166081216fc5a1252d0b162cd8f050e0d0ac63aa800310d50a4e2cd801085171a0485b42458f0e168c74d92431cd224941858807002207745aa80650e19087e185821e807300e449242218fb633c210fc39b1141022e0458074843322e4102c853165106060018cf482ff078c1c386190f0243440258f39117a04244db80750332066c62280110b2e3bbc8cf415b800634f2050c8690007000c590409d92aa4942001c0031fce2ca2001c15b15ea0dbc57c837b15da05fc58883691172060459680030d3e08645848b05229e197c57e83cb0409000e0bf8b1102b62bd41b78af911720604596809d01421bc40bf8b1111720dbc57c837b15da0da403f8af100f601e403b805700a601544f689eb13d225f40018ce115fa227c44d917b229e10146e78b09130a242443287352075086634b869f20a5081645c809d01424194441418180fe2bc4185809d014222446cf8e71097e1a5c1e2864f20ce220a0bfc36900fe2bc40bf8af906de0dd457a8aed03c62c841858e8d007e0fd41e2928d07da0f642d08b2903022cb445981f50e1a1a5c0e48d2b10de10aa0fac64b0ab24aca0c0c5a10db2106c92180110e1a1564914417f83022bb41bd817e83db1df46b74181964206041b4807f15e2061e1858e8d23ce39944b6418186d2056c57a81e300fe2bc4590830b1d1a4f6c50991e7165a166c4598b2919e21f6c1f792b50e1901fe7198b2500fe0de40bfc15b15e901fe7198b2500ee01e402a807b00a6015c03f8d091b9d04fe0698daa813742c410c407f82b62bd403f8b251fce2ca458a83791642026c6cb8b0081371d9469e8b1110d2168c4598b2d100208dc3ef868280ff01fc4258b2880ff056c57a809b162201fc02a807b00ae01e40298077151e05fc0c081868137015403d805700f2014c03b807f151e05fc09f809b164104fe0c0837715da061c588813f09ad061e817865f1c9650b20c0cb210eda06041b4836b06ee21cc57c8aed0c3643fc58888b516590606590876d01362c4445a867b1659026e3b6809b013a135c4278aed160a034c096890d19ce252c89c8afd0bd22c320bfc07b00f201dc02b8053109a1dfa03fc07f02b7216c58a407f80fe2c820a8cf3b1abd01fe0a8807f00f601e403b805700a6015455f87f90f8e1cb442c8fc11892498441b415184ae295c0ad8221058a05420adc25714ae33b459041518c422c82080c7f90f921edc3da8839106e1a4416f85730a8e00446788075111e064464189f280ff04fc592810110ae2bd41bc8d9700fd0406594813f164a1d5443288b31172040209fc76d1641040659694c3162101fe580876f164100fe1ca93da80430e74185878519f6214413e81f9043d00166a88ab3007e00146948c2100423f542af40219aa20f2c1888ab3007e00146988c3d16da308401082031f722ba4012894b1a42339c03f810111ce16ec4e7813f110a19542af413f9d3a4022080c6291c12196442c8be50da2171203fcd5107960c44559803f000a34c4610832310ea50f461c8021040234846038caf00fe040444286670abd040629783070f7e1f043968c33046600a442c88dd00222f9424486bf2656500a03fcab3007e35446988c3d000a2db461083cb062234a419a80211f722ba44a58d2100fe22142af802511d6285447182031f5603344e784e5202901fe01080251aa22acc698803f187a00145b68fb91296233448e88eb129a238c6108c39180e32bc1918875287a1b941e583111a520cd41018ae912ea19ac7d580cd139e40546ae871518660a2c61583b902b606842f64005827e040412b8ab31a6200fc61e8021004a252c4ba8d21079621d41888c1526ee296472b88830562150c466891d00fe0f9400281eb210d04fe559803f18720c2c6988c3d064604fc1b4837b27aa061c5a7413f956600fc6a883cb06220cd4610813f169e034c2af413f956600fc61c8c210efa0f2c01082011aa20c4419a813f17a2031c185810104ae00944a5897519ce078c1cd8e8d12da09d41fa808920b607140f582a9028e081c308860512662f944b182f711d504fe18587871ff22d3c06989de82032acc01f8c391a6225d46a883cb10ea0c440809377061604fc19a8dfd02f62d3c14983ae827f2acc01f8c391a620404185887526ee30f44ba832306d20dec9ea8b4f1eda0fd48f38d8312da054c64a8c0682032acc01f8c391a6230f44ba8d511a420f2c1888323110641c40bf8f11182a0ebc1bd93d507ea3db45a7407f804225d482d81eb07c900fe010802504022acc698894b12ea348467383cb10ea0c4419183a50132000c61a818126ee078c01f8b6906160e6c70a93db07ea0fe482d8d8303d60aa403f8c1d040e1df4497893312da09d47fc8089039204044758e09027e02f40ab8c0302a22f8433385ca82a319bc6e0413f83c6)) (q (ReplayFast.packedGroup 6 0x36bc43443b58c32078c2d189952199086610c837313cd0ec60f18ef726550d2e30c81e3219a48c44ca84430532490c9e081c90dc508e60f183950e1608e493386c10b3a00449468e3e85bf1b0c38542998b4648c44ca89b8846f2a241a591548433020c42d8b608303078c92540299fa61c3a006c2190019004e6d28010801b2b44006904d15c2004c554805d030100368268ae1001a2ba44598236802700a4556800d15d24134570801315aa0a6445988b715ba2b94566830b27ba33c43ed82de85332b740148aad209a2b844348ad100262b548268ae105320d763b8824322d6045c911904486af12c43008500805341345708ad10052003457488531a762b920f8cdff006741149534029a09a2b841bc8180801b413457081f1155a003455a8373006500360068ac500262b540148abd15a212c47bb8769102a1d3c95d85d28053003456281f1155a0d5c558835d209a2b8420b802886bb07c4556904d1b2e2b821abc1f1155a4134570837900670034562801315aa365c0198abc83e30034562801315aa2b744008ad115a6255445340358eee12c430484d480673b3c56e400d95824134570835d156a07c42eb800d13a225a40098ad5006a00cc1ab83f51a462b721aec01315aa43fc56e42bf90c60afa149c6071d8900de45488a726ea2552009cad1109a004a018c10d006e367a009cae100262b140188ae915ba0a4c1ae836ba32625521aec03111562ba2149cadd00262b140188ae924e228aa102c8631ad900de591895480632b741028ab500622aa41ba8d0b159a00dc556875906b900de1ba8ad1006a00cc01b835d0eae2af41b58ad91a8627f44b4829286d71f1c492435d95a2214c6558ae48063081455a8031159a342c0f8c36f03e22ac2149cb2f030100c61028ab5006a00cc01b829300621d543ac8aad15a20a64198835712ca37ec6448a491a862b643e38853106e4e1c572433187ea3a3214ccab506de0602018c035006600c44b2921115720a641b4836f06e62ac455683d91a090a66019803519562cbc5728857156100c601a8031006e23546448d430e7e2b6456887e70f8e20f441b82f50efa2ab41b98266852708142c485a10b462af43ab8293156a00d4019896524222ae414c88b315ca215c8f7836f1d050a66433836f06e6078c93d8ab11b1a2ab2149c757006200dc4d184d8840b0a4c0098ac5040a0cc414c8acc86631b047c3429985322af4183c7571cf50a4e14c8abd0eae0a4c73d8acc8527004c56282050c0a0114149801085630e346874299840a004c5628609188612b414c8aad23ce496214cc20500262b1468483690bb10a4e56e91e70606488211cc6c52a1108165548205155a085e1be8d08840b2aa40f88ab100ba22cc45b8add15ca2b3401c9313157900a61be837315523cf455a401395a221340098ac90b6a42145708ad115ba00a43e38ad90e26216c1498ab08303216c55840299fd22b940148ad10eb22ab43ab8abd15ba08e457480131592081410b81808527004c5648fe915ca08e457485b5006a00dc4e489cd139e0014644830f15721d0455a87e71cd5085e2eb800d0caa27246738e2908ce1cb410b8ab11ba600145548ab923420c2c208821f100e338c7e8423980262b242da8033006e1aa42f389c919ce34848268ae115a2216c42c8ab1158208e4459865510d244e41978882805300a48268ae081d7000c45a864f1dca220c3188633056614dc0be90088053004c56485b510ca437c3898ad915a200a4075823990a62b92075c8b315d22a8c56e4029959a214c45c8ae4802700ac57492b715c2004c56688b710ca4adc5708013159a00ac57488b7006e00cc34f85e515a200d44e68c891a862b6456e8029040a1d5c3ac8abd155a216442d8ab110d201741b4836f15522ad4025830b043e479c75c923903f200440ec81090d1a3bac0cc80ea8027004c11bcfe915c9004e95b8ae100562ba42eb8035006e22cc56e8cf3157a08645608865001a1d644e68aad15a232246a18ad90026249210cc85915a10816568820515c21de456e420583e22ac43aa886b06f22b44556877d15b907c642d8ad083032164560415b8ede1f7a04ccf5116f501ee14e829502d2057c28d807480ef1e1c8d04055a02603e43d7405380f628bc02040219096056c5de805303024d0c1728021109e214429887450eea3b9c02a87490fce01ec56d807680f713c403f8a49148e37ec698829880ab1dd41ce887302b63b9c4258bbd00a606049a182e50042213c42885310e8a13ac02a87e70e8e09e410080770bd213c403d807f0132291a03bcf430ba101560ad84ab0926213c0108bbd1096014c0c093430eea49048a4809305ca0e744288531109a1d143a5823d00aa09f418281f10f7e51943f2854d0f7a40348918b1710423d0c27f804102d20ef41e2863b00ee2e1454690ea83e31dd43a5823d02b612ac249884f00422ef4425805303024d0c920914901260b9442885310e8a1ed43db850522462c5c56d804102d220847a184ff077a0f1431d888300ee28ec51a90eb137e2624518863103e106060ad839d0eea1fe480d8fc10616138c41f415b90a221343ba90570ff23f041858c79014339242ba883e80ff315453a889a80431dd483e884d10a21dd41d0804f0042415a03dd42b120e347c44e40799cda0f2c51d89570471) (ReplayFast.packedGroup 6 0x482c92848f994ae3bb2479c4eb10c123c604a8091018523be6b0950c91d7270c8b8841129a215f42c08a5c91d34ac400848e7893a25fa472c28505021d32464c8c9181d238e59f8699168106e60dc83608f5f089c3d748dd8126024425e801b04a9233e0318992919b07248fc48cb89b226d2464cb2717e115ee5fd857b172d18e606186390021109e1ad80c48153109c05448c781da0b5a462cccd208a4804008419f81c6067a461d26d10c922fe6178b8106de2e6a450c03d10fd21be19f889e90c31f0c3e08340903f30445f9933d0d3200ac601480b9e922da4a118b9e8fcb27bc1cb433d916a27b419e47af89da138a2a3c54712391e3627583408f0b2114423830f16ee2de45b98b5129a61aa43ad8e748eff49ec220400380062b1a3bcc00320111dd60018f54801b00340018c568163003400180b08ea70034001912a82930034001814887ef003400183f68e9b000c006910080b3003400180588e8f000c4c0473b8006003476547398006003452147278006003480a449b801a000c24d41f7801a000c0fb46e7801a000c51646df800600348e846b7801a000c35b46d780061b9a361c0031ec91ad600192488d3b00347b0431f801a0c7a336c0030cd91a0e001800d11f11a06001800d13c519de00680031ecd19ae0068003152903ce006800301e51996001800d138d196e001926a8cb300340018a1c8c7700340018f9e8c5b00347fe4621801a3eaa2f7c0031f751766001800d2041174600680031e15170600680031f0116ee001800d1ed516a60068df68aef003470c4573801a232a004c00d0011151e00688c88a8b0034461451b800600347bf44fb801a000c7c144ed801a231a275c00d117d139600680031899138e006800311e51366001800d11dd12fe0068003119d1256006800311d1123e00188cc890b000c47540638006018a1dcc00311cd0d2e0018c688683000c471433f801a3d8a186c0031ea50bee001800d11c90ade00680031b990a8e24e83d685331d6c46242399f362d8210dc6191af108661b192ad06bd04d65408bb682631e1c27c412f826a0a8c3048219025e218477d81311cb23f3a09ac395054604bc108885710c204d40159399097e3d02108c1e30c120a64866413584320a8c0978861092a04c642b81e30c12217404183950472129414c9399061a32c42ce928c825f04bc94682a310ae0d2c304821901060e54430885b067e0f9409a8d2d026249b40a68211085e004443392e726ed04d64309329091e396453141318c12167c696926d042200440988303026a17d42f984ed1d321b7a108c86122de1512098c86100221b64271412f8696215c15186090432020c1ca886104220d0c09784b1095a216c10d813b026217cc24782b70dae138a15bc0110db21b7a10dd26d10c20bec10d85f30296076436f801106061ad210dc861021617bc0088da509c504be1ca82110686086c03982a310ba215c30482190106218409785f10bea04c415b84d910b640d43aa830d0ede110c12981ff05d225549bb939c856f11d497e84fa8423086c03980831b3a08440fd81f907720d041a588570546182410c8083072a0f9415b895525d212142f7848f25421d4a247c861265248fa242c86125d24ca46ba923e87cb076408581468773084442b82a30c12086404188610e76314c271926d10c2004c17dd32910cd004e9388012856f1b7ca4284e484370d2c151860909d60bec24283b90436076436f83e51ddd086e24282a30c1217d41dc848505460d2c27582fb10ba1824041839502161b7c7778577026213e41a1821b072a0d0c1a5806f057a0adc6af843f07824f021dcc48507720a8a242c2a309d60bec42b8219010612c424242fb872a123c4aa84190a36077c03a82fb0881146e4aa8419072a110a10dc85b1972086a247c60910ba020c1ca85f10e76272c2f984ad0022216c6d28419091e16a42818135087e0bec88888b089d70a8c304808310c2146c0ec85470ae617c427584ad002515ce0ef8075072a255417d86b48a8f1d5442b821910c215169bb886689d70ee425884ea825f04bc1a1451b854618241ca851b095a13b40a5814d02160384008807505f6112228dc857054618241ca88610a364ddc99485f10db2255228dc7550432219a275c85b0f19121643093770909139643084e3a6ee48fa26cc0dd2106051a25fc2a30962086424ac083090b216c91f43e5826a17d2097c12f0be90ee630485f08697215c10c886100560d2a151c85704320a8c43443b580560e541ec8d1908220ed479d844103b20c240b9801701ba36d21dac3d925b10ec61da8b6a85470e54151885b23360ec460d43b591722d7a1a7c8470d3e35941a785e085470a8c10c885710c20d2e9bb8868867b003416e8de514210a8e42b821910c210141ca83b910ae0f942ce848506960ed4933854b0ab218640f1930f0e1e01cc24a883709f2206491d86e3028e0a8c3fc8acf003648f2151c33d054640f4255874703fe037224ac2191cb512161ca83b510ae0f942ce81e30c321c3c933855904320f64221840f0022161472d883687cb1864946885d0772078c10c8083072a12142d190cd06961a4c42d80e107c912164308405a73221a21dcc86107724cac42b9399043221a21f2c343028e37c498b83c0877308641ca88610d761afc00883b510ae)))) (q (q (q (ReplayFast.packedGroup 6 0x412c2f4914509e105464268b610a622d0c1bb80d3069e2f1402185bf10ea00540b887450dca28ec524832102a2328c5cb845b2096424c7228e7d105e44ec0338e2f1142261c3df89c519ce0f140168beb1b6e424448a81d51a2604a448f840101da136437d855d0021116e4268b610a622d0c1bb80d30b7e039c2f484f11cba398c85487bf11a600f20a8c53101a621342df838b02a2391407385e909e2003c731890d0f7e00f40948c6f01da34720a8c5310b7e39b444184f1078a17a40a843918ff213d21a7c84d002a16fc1a790570f06168c2c991e90f1e1604769434f8b7e005430b8c1b2046168c3c18d391d8a47a402686c521b2117c0088557149d06f61c5840b02a20d841af83db07ba357c1e182e71cc10056428884d002900864c490ac802b306c0de8015004106f64268beb0722415c42681bd069e0084015904b0b5e4064298845b182e45a44e48ca30c6e288c2788dad1831116e8118bc48743233c23843918a620084015904b1fba406486b89bb00b606f4426857b17d50d3e1a780211a46415a1a7c0211a3639bc67b9056837b06f4010834f0722458c4aa4391804206f465d834e86e34b842fc434fa38200820dec021037a4702172d0491a6e3d648f0424d9156482c73f41bd837a2134010802b209616bc80c865f0a623a4c93a9345137624a4188873709e106f601083910c1604347ca8f8906c61b547074021804240643a288b50b7e197c0de84f10bd2412c34d824c85671a6c6708989113e0b746be8633035a0162126c5bf09e217a482585af068a05441e2913b09c228d46708989113e0b743188633035a15ac02c41bd8a62008480c8745116a197c2df800f13ca291c51a81bd131214c4188884d10a21d1402f8f1512520b94281934520961e4c34d86310c66196416e845b02ae35f438b84e3150e13b20dec8510b7e16bc02f8503209501a65b980d316710086426802080a702bc0bd81588043014c0de904b00422e5c80c87450d3616bc45a865f00d2291c69089b31cce228444186310c6614dc3c9817d05660d3a034d0190e8a1a6c2d788b50cbe226c3f3824d137626fc4c48a3b0c62399c03488a0849b406432f8745116a1a6c44d93650f263c5c16e85af178a305c17b8d7d0b8a139423589a913a6144431891a513161f1451f82b31105008680c8745037a412c34d85af00a622d432f872f10a2415c1b88a3b146a33844c486310a0a008401e8b971e2e1b748de889f05ba19642b587a109c624ac6bf873a80431db401087f91f82393c3da87cb1ede1f7c1268ca51a0d0dc63b688b51cce22843df80210ff2393c41b8c710aca09340fe87b8837b214480c8745116a2bac2df81bc869f2a1c3bc425192fa28ba10bc0d30161014e426901900a6085c2df80e7209616bc3a288b50cbe09445cb8b6116860dc4428805f19462df427880d31ba241644dd83c5052733844c48a68842f1dcc1d09057042e21343b9805320321d1445a85bf0cbe2144811805f09e217a4825882105263f0401e88a1170a28ec51a89bf12fa3384a64910311360d3c09e4293892612bc25582930f7e00f48828e4f0ff209340fe91d6852722d45468b8480a7213460d829320321d142df86070bd2412c34d8531064621343c488b510ea197c1859023242a1f9c44d8a4912fa014a303c53120321d1445a85bf09e2003c523861d0c0e1a6c8258d6301cd181e303917328861d1230ed0190a621d144f28a3b137e16fc0078a4713d627241918789116a197c10b86dd135e532430e8b908e6f33a41c586d324e635a42c291c48c730d4c4af81288c1f13b44a44593977a205a2b1ca490fca2932295c1690779140e17280e689eb27cc7e091ed0f790f862b188ca871b0b9c6d1421d83f2093a10bc8c9109e083c10b8891043a3d0a10bc74500561a5c10783e1042e0e321f0c84f0d2e1f3c7a1820f07c217a427888510042017a240c18f1abd109606680d50f19085e10b842488ef1364430442589e214c41888424843b213410e44258f26213c4268cf7104229fc01e934523b90ec62b98938871b30345f7869f0d321d14015904a842f22ac4538425100e18e2107c20f042e1d1445a901886ab22ac45388071455085e34b88ab041e1a5c20c841b0022324c82b420f90ea1a5c40f924714ca4ddc45c802b17f2083c4718cf7042d0286185877101421d2210bc6971b3e06dc015821706de2dec42d8b0e842f1a5c6d2821710d50c5e20d8ce2842f52a43ac8217076228ac008830b19c5085ea54875519421d646d0830b0761083e2da88b910ea083c0db841721e64ae41aa94c72952085c5bd9433163e0dec1e58d0912a60cd419983b104020c2c1c38c091dc6323a10bc11d1ada085c1d8420f823a0dd41078317061e531c5bd8d191bea0f6476694a91b1a34241d8420f81ee0dd46d2820f06aa0fd420d8c810022259c40389510bc621ac24987550e661d246054355a57213d48e794a8841f03dc1ba91ab139e083c1fa896125720d5443587372951062e071839b0a5505160a2818b0189095612a940b0c1d0af625785990a0109ee025838d01be330400842798212304a06fc04b071a120403a8af308ee09e411d899d01bd09e613c82bd04f5120624085930a05243e42d8bfa90fb20f42cd85a110fa00420a8c38b1ad2102c0a892d08fcb26fc4be87e49213) (ReplayFast.packedGroup 6 0xac6018411176e105c09a94d107ea2a5c61a927117e6207c2da843301ae215461d8f2901fa146c1e5941c81fb00ac60185b50822105c09a892a81af00ac6018bf30b6a105c40f8411176e04d45cf94d10aba0fd46088a9717c2162c4e78849125a24ac74594df1392262c28d844d0bc21a840ff8651056e03e406b88fb11fe1364275848f045a0abc47a40d7882e2e7c5f9802b180616d440f8411026a2edc4e789c90bc203e4608892d1316194467780fd07ea2a5c2c5892b0a36235c44883ed01ae29441e588ba88671c4c60e8c2711de1d9473743ed8b162f846018bf30b6a207c6088a97139e24b449588d7139233bc4c5851b0bc203f40ff865101f2123c1e380d6874324ac28d400797c216bc5114001800e00041d043d790f621a20ddc59b0b4250049468d8d03760784044848a87833c14008439f8faa2fea1cec60107390b7e30281e305bd0e160f1838507b2102c221439d89621dbc70f9199022617d21c8c303104e3e321c6c41908360044216806524510d3e4928e8d0c490cae187891281bf037c91c801083ff14243298630837b0e6c7644151870216842cd91e7218d039e21987e71122212c81980e7037a05440f181ff03a20fbc128948906d20caa0a8c15108661f9c448838d069e46821c6c84b20660e34429926c871b212c81988911cf640020dec1510866212c81987e711220fb467883df1a5e15443438ec1107a4004185929281cf224421981bd071a33c4073888e871b10cc425903311221f6c44783ed07be34bc76092932002078c0ff90b6837b10cc42590330fce2244185839b241233c43ed883d0b42400445b81bc869f1df4a5b432b9b2e451a128c5a3243e43320ffc4330fce07fc75486ff2a2107fe219884b20661f9c12887db0b4248748dc883d0eaa34bc18581fe84a31864219884b206633c496587d518b6215c69781d103ff3764a4441d186164f720dec4330dca1f9c448888f07da0f7c760805f1cca46820b8c9d7136626fc4f58cd282a310cc44880e78faa52da035c6630f82399a034c2dd00b100562e5832b1109003e4268015069e458400a806b0c360d3c428884d0b7e05c43a281d1001e06f4436853103fe00f45f580e713ae28ec5248885078a0f2c27885e9209601a435490ad0722053c1c6400f8a62005430d81ff109a05441a785bf02e21d1437286550cd2199c43d904b0bd213c40078311121a27241ce8beb150e2f1460c8b61168650a406980431bae46c41bb846b0252254c078897312521c6c36f41bd8a620054035861b03a207fc426803d0b7e06f482585e904a10e762d68db681cf26fc0738bea837b14c400a806b0c3607440ff884d007a18a40de825197d613c41e58885147626fc073cdd3168501ae0ff884d002a0d3c43a85bf10a2306c073904b04a24d140358b7c84a3039c825865503a200540b88745109a306c0ff803d0eda14c426b92c917d61aa412889d7147629248568885029e0f141e5839109e20e361de83c1081e32641c6874a872300540b887450e92352c3a787e703fa228c1fa858c81cf00540b88745069e213460d81d103fe00f42df80e70bd21db427885312592003c1e589c9073a1d244018d4b003600f42e981dd0d7e478c385863d07210e761e58493071e0e4434b904917d50e463248641029e192c4428a3512e60e0e75a8b9683a321340ff80150b7e180c0e880e70d72116c60d85f10eda12dc555887283a314c48258015069e214430181ff109a21d41c1845b0722306c3b6887309ae4b241b4839d0b5e07421cec875002a0d3c4268c1b0caa16bc4228bc516c22d0c02180d31c4e019c4178ceb09e207344e283c5154a2454008812901da1bea0e8cb43194607421c8c39d257d0e0e4289097268a412c42885bf183601ae035838319460c440de84f0870716bc5a181d19252034c4dd882e80d3269435487b1139227346738c89227201a41c5838303a22dfa1c1c49d07050e2e5c080d3168d0e0e6ac8a230eb61e145a941ff909a21441c18015069e21d42df8c1b07160e44035c61b01ce2adc1cf806b03c6052c25281c708be07fc2c743918a6200540b88745069e0e0c43a8c1b071616fc073904b182e1b945e28b4316c2034c0218377105e389c4dd89c509e2016c48a86f502522fac6db80ed0bea17cc37d88d10d8247f4897801087170e2c1a7801502e21d142df87f90eda393c3a4853110e6124c348861b0c060e3c64f8b170bd2412c32a8beb0d5239cc1eb438f89a60e3a1c5cc1b07160e0c1a780150b7e1fe43b68e4f21f21d241c68391246e327a1c8c7f90eda0e2c727838d0f6e3cb40f087cd0bd241bc1c8887121010e0e4288015069e425a174ca0322a90546428834f0b7e0054426815107062adc82b82e908bd12960a6870b0e1e12940cd9038891b076c084814a88bf186c26b81e3073e052c22f848d2982071c2238835246112361cf81e311d228a222fc61b03c60e7c0a5806b0126166c51492310e2215f42c0848d033611946f0899c85d3005482b834f07062adc0a8884d0b7e229422f84af073e01ac0ff82538022166c3608fa883ff078c086830327b6111c990819904a60ba40ff8019210512be00a8151069e0e0c55b8d9a88bf005472f815088b71b045304383802a0e0c0a8c84d069e005484b8531109a16fc5a18b6101a605444df89572272)) (q (ReplayFast.packedGroup 6 0x2941b386a11d66092c008827984f21b4a350c4210056024c04a841d049e2054763914a8d23029465b8013024a10841b3869101be0bbc478914a8d2310841e1802b052f10740e186d281bf093c40085d50eca452c2c0928f24bd0296210802b014a037c1dd40a5814a1084015829705d639aa14bc8e1054201bc6af40a5884200ac348829701491a4698c841c814b0294369458d801e30d2052c02b0842163405281c712aa0e2408c441d877610741e14689862a109a32dc72d10b623e20c5c18b0f6d19461b38cb7049d18de06d80c48c3b003c7c693288c3720240084617801e2a5c5db8c2f02ae054c21345178a2e1442305c417049b0934455860b06be0bbc4aa4613800a2722305c8a7292e2552303c49d0b6a3a2a301c02b007d17d63d488e50f4d17a63518c7c8b2729240a48a4483f707ec667458fa556291a2c6c1fd01be3ba22c5c9170681003e4258fb1001e40b22bdce8522a915de79580748677008c012833a81b3036419c44278a1a14243c64141821a3e542fc84b71d5a3e241b38eb30282109c0b48fee8ad712b40084537862a13b2298c30b0ee23c1228bd19512a914468ca8d61121500fe5fd803f1f6d140e2d486f289ff1ed42b2883a86d707a410341b58cd63152009c36b2236004a01fd04b007e06d2240c8b72a0d10760c7801684f3070c37c41b598063ac413c41b1836206d47ec439f883a037e24083c2807f00fc600405d8712314201fc05d007e0d7406f8c0486bb209441387db1a9233c434481e1088a1c3417881c90b0a004206fc05d007e209c8258c0306ba22cc6038809100e490c0088e9100ca2d5201fc05d007e2de48258c0301be2f044928b5d06f23ef4602839f0eb22ff44008d3b180d0e7e8258c03007e2de406f8bc1124a0e7a06fc0df17f513d679792ca81bf01748258c0301be1d5c5fe880110a6301c60288b304f1037e06f8fb683db0c2c0f644f18b461dec41b418b80f61ed202ecfbd180a037c02e8bfa81bf062c825886b1805017601f8b791f7a301460084f10b462f0406f904b18061d5c3ae8bfd16ba3a3459f805d11663d1460344f19f7a30140c58c0101be412c60184f110d222cc4358c070eaa0e4441f44f198023ef4602818b01be412c6018837107a1d541818f8d1956301a1cfcdd916b908861108cf10d0e16843ed870d087620f2110c08b044235244198efc8443168490e92cb106a43a2045d21f111e522c6a4407b85360a5403d80110a2e48bc04540dfa096300c01f8b79073e037c1b7837906f630145c98b5d167e479c600830b0b3620f411081d0873f412c60183a7180e0e7c69d8c04873f30048258c03073e396c90e43d7881a447a01fd04b18060f5c27888b3180e13d4600904b18060f5c27888b3180e062c01f8809100e28ac00881dd1b1e13fa01fcc012096300c1eb818b007e0c2c27fcd0916b900fe01f904b18060f5c0c5886a89eb073c5fe44f186ba0f5a203c30b0726110201fc7551802412c601883f0aa63afc9468bc1007e1d7402781bb16b9073e8ca9513039d0f5e42b8c0486bb412c601827990d2062e48780de830f3b348c540dfa096300c5bc837906de0dec5ae8b3f07ae061c5c9835d0c26062c13c80df180109ee309818b04f209ea06fc6130f0e037a13cc1d904f10d765c9840706ba2ff2203d04b18062f047588cf286bb30041ae8bfa87af412c601837b167e0dbc5c9837916ba0f5c0868b23080e135e4dc8f86880f412c6018eb110ca1d540e98bfd0eae300436d8bc087af412c601836f17260de45ae8be7030e2fe475883d717fa45ec5d58005148e21943aa92871ace44b46034187a096300c1bd8b3f06de2e4c1bc8b5d06d23004203904b030e300a203c1e32096300c459930d2516301a1ebc82117ce2f548258c0306de2e4c1bc8b5d10ea2fe475884ff07ae2ffc389840514762924441950718020f14603830b1ce10f5e8258eb117f2300c5f3840712fa10144328bfb0e6630042ef83d7166e3d0a203c7932096300c1b78a3b1492220c19783251c4a26ec49488650e62285c5228c06880b26fc49583271c490f5e3df87c717fe1c4c43f91dd14760c9c4df93f8815322ac64980a8865726b45fd418d90b22f94202818d12c60caa0c6c78b0ed23ddc258874f05de38d40c685f8865718a43a28c3d169e25145c48ba317ee214c61f849506560f5c4b0432b97462d3c5fb80f70e8a30f44a28b890e0a0cac203449593920f5e6738d511ba60f5c4a1440797462d3c3a28c3d01ee317c8bf81b51a7a1ada202c8530ed221645f28b890da21d1461e8b4f128a2e8c18780d3180e135c61f840520e644e47ae8ceb10d226ec4e28bbb078a4ddc02d89150b46101c2588edd199a174c3a78479081e3ba47e1816e880f2e245f28b4f01a61d1461e894517462fdc3828c7b01ee45f4353832b080e12544c144058e8a101461e44d792c2339c89c9062895f0e6c06d8142886308f4106845f086209da252d04524ed123e82290d48917104c222445f841a1dac901445b8ff220ea226c7bf0fc2399c77286bd01c6077c3258fa3172510ce3ab8e468143200405043ed8c6618c4057850d0a121c9a157c85b011d08b64f68a3b14923794374887f110615dc29e865a83e734844d981f281fb1f8485540d7986a035c61788eb184e53444088c1d0f8e1ed42be835481af) (ReplayFast.packedGroup 6 0x1a6c36684270c6226cc4f58a471f8a3f7c034889e8d9b3ecc42386cd07a628d437d89891b29008601089ba84e3102c1dd927324de110477482708cfb19f403a48d399660a5a465c9270d3616bc32691ff12560fd44eb83df012f025c85648bf8cd6227245ec16d077905060a088bb915a201490043d587be1cac94b888f10060f52456c6cf0d960042455c36906ee3e24173459786ee0b9a1e0c0ed021a400c1cf431b8e261fac66c40bb93660e64511831b084e02ea0f9c6550b5e07ca0adc15b17050e3638d871919ce26cc7128e2903fe42b4057802682b747bc668886902b6165c1c68cd106d225143b6830b00961e1c6d08ff911b647d4161844082b7165c3bd838d19a2056c43489450eda0f04185880902350f063bd838d06d21db41858e871b42154c3ea91f51fd5056e2cb877b02b633444008ecf05c647d443483c11159165e1c6815b19a22dcc679886916fe02843b6438d82b6334420b8b831b3e004c691928116fe0da41c38d0916a1056e5c1886319a20e345c184a51156056c5a8824516e61d5c5be8b7f10023d120adccd1071a2e0c25288ab0eba1d645b98b7f0b46056c92192b8894b2514746876c871b33441c6894511562e0c3aa8419248647d420d8cd1003a201c2cd883f106e10d418583090e1a2d446de875d0eb22dcc2528b7e871b106492191f519a2078c2cb8b731706166c386838d03a21db45a8875d1155165e2cb8619246122ae4358cd0878333444788369250225143b6830b062e0f02453c807115d2296191837b0f9e00145a6487b8b5e43bc89d4873873611240cc8146891f02242474871862253fa274c24909d11b8e408801080471a6401146df87023fb205dc8470175062e6f5818a83132b4c0c4469380de2892314c6290dc5191e3148692802f18a400b41738c5205ca293c6290a4d14b6314852c807f191c01f46458c8a00fa0b5c16b007d03a6074803e82cb059401f451f8a3e00fa33fc67f007d18f631e803e82c3058401f416782ce00fa0b6c16d007d19f633e803e8d9f1b3c01f46bf8d7e00fa35dc6bb007d1ae635c803e8ceb19d401f46738ce600fa338c671007d19be337803e8a47148c01f46cb8d9600fa28ac515007d1496292803e8a3b147401f42e5803612dc6a540238c9a0b92006c02300190fb601183ec83eb15440fa45d986221b7a19dc33b0bb112561b6849490db0dcc684485f94422682428d1b30241213e20b92f2909b16d44734079862201e2425c86b1f6507c63b781f0906b0e247534777833a3da2393d1f71f6514e629c898e83ff16bc0ff44258046109210dc21b09f11b6e3c386da83132a140c4469d8d363a7a012c0250e4d04ce3c0813281cb1ddc0724027804e1a72419c413240d01768f3805c857b1dbc15e41398ede04e2413c38120d920860328bca903f1e0445e476987262a72081c7690205045e3b58116902f1e1c91c481580e62aba3a8c39d0ea120463008d3880f70a7403d41d7803a075a405cca1124d1fee941839e8fcb466c09047cfa8be470a0dbc1b708411f36a6391c28f7352a414b47918f220e7a137c26f076d1ec69d7812084b3096476c478fa7aa36ea148c2910c45029e053862280a311e4028478ba08a45aa320c641007d190e321803e8c93192401f441f883e0d823c4ccf316e51e162fc85751b5212f23c1cba128e621fa31bd0830c6d003e007903281af003c06b434f801e0d3a003c00f000d1dce00788be8edb003c4054745801e207a09ac00f02691d0e0078e0a8007003c00140b5801e02d239dc00f21311cde0078af68e0b003c81841d7801e075a37dc00f1ef511ce00784728df3003c7eb46f5801e534236ac00f146d1b4e00793988da3003c9bb46b7801e4d62353c00f28791a8600793bc8d23003ca024651801e4d5a31ac00f2651189e007937c8c4b003c923401f801e007a30fc00f0c3d188e0078b688a77003c31144f3801e30ba1d1c00f074510860078b9e883b003c42f43b7801e2f321cfc00f17e50e3e007862485fb003c31342e7801e2d2a14bc00f184d09e613b839b009d037e59184131a22017a05dc6310c6a06bc05d40b7970e193c5bd40a59e9616d405b900f125a262c3194037871e1d2200ec00f01be00740528c1c803b1f2455187fb114e00dc00e40a5954602943fd80df252a289c4538011233621943aa923324d902960098aa30ff633dc7c780a484db1e1c902424b8f0e012c30c90ce8243003c60e40df81be1fec63a853b0241037e53780130ff61f1c00e40a581860724454402b801e00ac01f8bf30b6a207c61d8f290c6102760528e6b0da6037c04e40a588420d9c1b0836904da092c13c8869014909e600784210da6348c9219328814b003c0528c1c84db10841b3802b04da07f414b83c284db037c210865081bf024404a8421005639ac92b82eb073d02760e392430139029613690c1084202941b382e71dd209e465b80de84f309b48608421014a0d9c77482e7054207ec7928279196e0bf213cc00f04da1084052836721820b9c1b0836904f2004440a861d09e509e621080a506ce09b4774827884db1084052836704da07f417383b711c109b605286a104da10841b387431cd509b6052869108421a8413683c306ce00ac751841d049e025492b46a1814a32dc3488421078602941b386a10d4e3a8c92b46a78842))) (q (q (ReplayFast.packedGroup 6 0x1a6c6dc8fb50f861f0432f83d7034e26fc51d8883078a0ef41dd80e902da295ca4141a78cbe12ec2e285c705ce119c214865b076e079c235842482830b640908891010e3b64493836b137627a449d81a71492291c7ed892b13661c6c3cd82cb02421d9419186231db2249c6e8863105ce0504214876d076e09e4a8c85c52026171c37484cf004a109426682ac834f0dac4f489bb1db2226c44f82dd0fde54641658dd10dda069c2d442d9824222440438ed9124e330c1cf87450b5a0b641b589bb13d20b2c71481eb067e1ba4204889b05ba0f8426187951d150b2e3df82ca86d73384494879511350aae0908891010e045c40d42798f823ed2130ce2705cd045e08b858c8293077c25741178242224404381210102216c668876b207e3b64034892709e6330c08b8149073e1d147da8eb7084216b432f8593067e24ac3ca8a4482930fd4595876b199a3374008842107f6470c0a4823d045f05bc47084b7037e070c2fc41498ed632f43a784b7011a08340b7408d861609e404641118ed61d3c25b8cbd020e0444027820d04ed045e0908b2b10b633443b58ed9124e3ed432f81eb199a05240088421022e090c08a8d0283d7249c661839f0e8a21ba0a4c9270cbe0c2c09087bf10b633443b58cc3199a00440f587e70f2a052441d8f7725121d2c49585a5047a16bc2a8816b115a19120f5c7c304ae330c44e8afb14920f141e583d312ae470c36b840f12621a34173836d1ffe0dac718409f8efa319c41c82f105d60eea040c12110a61efc0908069207e020404f84f31db20a5c448808701fe098442d8cd104ae003c4938fb303d61084205838706c2472c6f38115022622b447080110a3e059c2598641239a11920f5c713198608bc523915f1afa3c5c20084bf09b213944d8886106420f4c06a8a3b147a255c7ed892b141a0ce431681eb1c0108be32f87c10f86330c6738d2114460c8443086d7069618844ea822f22be35f478b840109c908be1178cc3149229344fb89ef1db6350c3b184c9098a173437486f301a61a943ba4261a3861efc0908069207e020404f84f3052e1c4c00788911db2249c04388531f66197c42d8cd10d22542c1e58a3d0b6616c42708afb141a1a94351822587fa080e25f8003136253e204fc4f3052e1c4c00788911db2249c2d7869b0c9a001c7ba91ff13921a84368885b06161df44658cd118ce470c7af83fb05ce10841e08b22810322440908081010f214c368408191ca470c31184f3052e1c4c007903f1db201a40908927013e0d1420580ff0bae454417382610b5e16c41018ed71492291c52689f7141227bc33082251bde350c3ad82ab0102151404342259986089431088611f690aae27982971dae29344f78a47141229244fb8713001e330c3df8d430556158437482cb8c96197ca468fb28557128c4cb899b135212fc7008fc5055617ba101ced90b6216cc1a291c3124e330c35286a3061a080c02c84e322be266452489f71596350c3ad845684073b642d98cc3124e1a8c2d886a5061a1a5c07f915105ce102c1658545040613043ad804305fa2b2c2f889fd0926236442d93ad19a222ac2c8454584fe0b5488b83bb1f660f1432f8afa84070edc34b85af0b6216cc3898cc30406350c4fa8a090f5a380428289b10c9200240b681e7002203a42568f36840716c42d98cc308ae265c42d854519a223b4455820329ed09863898f751256273c34b869b0d4a1a8c5058a4913ea457c02c931105aa1d6c3d68505194e190432594de81ff0e7c3a293aa813f23948e1862309e60a5c389800f207e3b640348121124e108411588e907ea100c200809f1a2e37bc56585af0b6616c42d686a313ea27f427284e300063544504896913522414700827f03d6444c668876d165e3ffc07f409f8842048403488e90802100c3118297045640fc76c84f3124e330c3ad88e71f6a49a432f88eb013e03541e99058813f1f043e188610dae121426c88df129e1a8c6be8047013e3dd452485c1127e0982475c0d30e261f0432f90591ebe0f4c2d985b110c2009426c8e371a3e35f2474c623052e1084115800f1c62239e42d876c91cb048442988910242216c35348e3948e236e00292688cff08aca6a467d8cfe19f2469c0e901891b3607483c28a870c3c8e1809d08410b6629e85430a82460c6c08e2880d301a48e1831124d101a616c903f1db201a408e892722a20e2420587450d9a180c6dd8fad1f661b4432f8361078225f44f68a4921ca0cf2366c12110a6249c81f8ed90c9a01a48a88745073e0d1408e8847108a330c7d9809d1b761b4405889c913d6291c0528fd905ba3f7c2e786b480d301a416cc421061e49a2131c7550eca234a034c12110b63eb47d98121124e01a40fdc65f059d01a60fd8fad19a20c448e1809d0da236ec2058fb3068a0b9c4238121124e13cc03482631ba20b3e42c8ed884c70c448e18845124e330c4dd8ce7137e338464d89eb14763f1444182fb078a226c1dd869704fe1eb4282864083f73eb46688311238602743688dbb08163ecc2c682e7108e048449384f319861efc32588591db212ec4dd89c119ce26fc67088d513d628ec7ef8fc511060c8417d83c5064a0ca4430889d25a20eec26c81911d9a0b2c16c82cf0d2a462c0fd85550c461cb43aa826280d336ec18a831306223ecc3e188471986) (ReplayFast.packedGroup 6 0x1c0c09acaa5002102ee81f8ed90b5e02041d2842100d213cc66187bf007a16343e18655026a36ec0bd8623075e218448b845d02fa07840ee85ed052e08ac05d89f51596350c3ad8493076e168c420821b0612529a0bec4f3084240fc04083a51db216bc01e858d0f86195409a8dbb02f6188c1d78cc310c2245c22e82cb00d21efc18c85ed034205f467389b3073207dc1738227073e1aa4319863102b21e6c89f42278bda21d449b826683ef3b6466184cd03ee0eda0bec0690dca0ebc27987c119861f0c1a589210b1a108481f8081074a3b642d7803d0caa04d46dd817b0c46218448b845d0f7e0b2c18c85ed0342075443a890d127a2724523817d076e089c1cf893704ce0b9c09f9268899f05a40e54267881e3ea430285a10e161ddc32342278b5e1aa44518499080213620bec0690b1a13cc210903f01020e9476c85af007a1f0c32a81351b7605ec31183af1986218448b845d0f7e0b2c18c85ed03421cbc36b89d511be13042d188e70ebe210417a84cd05ce011c643885b2656099c1cf8cd10d2e089c187874d02fa18c2266ced90caa10849348fcf1c5e0e7a18cc4f308420e942d786551b76188c22e8cc3052e0c6411580bb24f627d45528acb1a861d6c1db88e709e2208c2c2881926561804173839f0d52177222eccc30eca098c14b80bb13e90c662d084f3052e1c4c3118dbb0b5e330c4208837060640f400885850b06153c10d83b70eb6280468b8cb3073e0c644fa8fa919ce07dc17344298b4627e21e7c2e71db218541db43af807a05ec81f8ed90caa16bc210885b24d21db418783d306ab035467542cb8b1a01a401e84f319861efc3f3800f0eca17b441c883703420c242d0866b00ea05dc430417b82f60e7c2c6803d0efa020403482cb1656333400883398efa0c2c0ee8d6f21f90b2e2c6803d0efa04d404080690f7e0c2c4928d6f18ce49ec55282cb03c23a3a0bdc58d007a04d46dd903f1db213cc21080690d5205ec19c82970e2649a435486550b5e0c3c71791ff06620b9a19ccdbb0d523b6432a85af0842216c668830f1c5e0b9c0be86310f3606d619891fe82fb3b6432a87c10f8616bc3df89d7136626fc4ab8fdb1256291c38d918d084a21e40be417ba07e3b6432a803d0b5e13cc21087950f2e216c3188cd12392275a09ac58d0102049403440af9ba63342040d03f1db2108403484f319861efc8e181350b1a3eb40908fb3015e180c11886550b5e0a5c3898007125224b44fa8953131602040bd830b10b634d466886f50d563a34173417b9db2180c2d786230456345c3a087550eb6124c1db85a30436119ca6f40818fd61fb43cb8081234502be2798fad1f661f043e18135238640fc76c8421198636ec1fd80af0caa0ebc524835510f20f3c62a86dd0ae221843f886af09b102be6dd8fad1f6604842c68135238640fc210806909e61efc214845d0eca17b405787190e361e543ce87bf0eca17b40d087c10f863b6466188e302f631544bb887910ee26fc4ab817d084a49a20bec7651db2172c233872d24d2080419c40af83420fec6618849125625ec524817b0f3202bc8ff417b87f60ecc1d6817d10f206d443040af92562924424897b125226ec35f87c10f863b646618799050e0a1462a887910ee3ad42669075076e537c2e3846b02f602bc479445d8852470c2108dbb07f613cc7d68fb30f821f0c090858d026a40fc76c80690dca1efc14b800f0e263d5c51191ff125223dc424887910ee27d452389bb12f63ad41d681af0f3e0a1c14284cd0bae1a0c2b687410456188c492885b076e334422e846b084a171a22ec5cb08ba1092266ced919860e7c3588739069605ec2e34477a51a16847d4442980d240fc76c84211b763eb47d981210b1a04d43df84290b5a0e7c35c84770c921914338867500ea118c18485f90be2369c30286ff1496533c85544778b5a0e7c35c842108ee01c40f086750e161904302846318c511de8e183fb08ee49a2214ced923860fec21444bf84c6188a25dc36d05cd10a62d6839f0d723ecc8e1885b24d20fe400289610852067423b864908c612be2f885f90c0a03b4173836d06a5118e231901688ef470c0a791271b0617cc4bb860512ae1aac17344298d721904322818f224e353c2fc846311a212e429444098e3610921d7c5af1fb624ac38d879d0f3619dc4bc435592ee29241d783ad02aa054c3cc82850682228c35684d885cb0a5c24e8e051392216c93c8cd085b30fd4222844103c60e8a165c1d10efa0c2c743804f18ce0bbc13b42318eca1c8a034c0690b1905064938ed90c9a16bc14b8cc3073e1d1437c94df0462275c4948141215a26ec26085c708e205ec46742798c9a16bc7af41418e8a0edc303839e8103054c0aa847680d302046dd84f300d2050413c42ad8c6240ac37642ab924e3b6432685af052e0e7c3a286f929be08c44f68e8b23c21274250853884f3180c09088591db216bc4938fb50c9e1f0493482970e26330c1aa80130d2e0e7ca6f8e8b046224a424e89bb08e254644c886d6828302046dd81210b1a045e3b2867a810349a42c6808102421d942798069207e045c15591c305b2333476c81410b5e069c1eb81e702da1b3c0bac6490c8a152c0ba41e7802211ec53886cc834f0b9445d8db8828304843b282d9199a1efc448808706463b6449381410d2e)) (q (ReplayFast.packedGroup 6 0x7a432592691f6a1d9475b8623073e1efc3e187c10bda37fc21282e706ee3fca0f4c7650bda07746ff870482330e7c0f485ad023107a681f8ed882e707748224119810201a4431811924d104ae38686d5087627e208ccdbb073e0f14067808100d213cc3df8119238649ec1ef81211f6607b4165862302e60b9c05d80d306ee192c33885551ba61aa44e2812b12ba1a2c39641738b4201740f18d99052e1c341db875b140219c208cc323073e0f1404091e7019e01a43df83a506222c7c4dd8953023204840b982e703c60e2491092b1061200441f981091e76072a0b9cfe31bae04de3be8622823316fc1e28cf10b421a1c386870703c60d3c1738dd70c45033e0678120820b479c22240cf90a601a4040886300d23ecc06787550ef61d9414b877d0c4605cc08286b90102104c181922105ce1efc09b82d902a21bdc6688377023104de0408fb3019e1d543bd8765052e1df43118173020a01a435c83b708260c0c91082e700864cbc66883770232192c42c8ed901a616bc2e392cd1389046666882e7017604648e141059b760b2c1db80690102104c181922105ce010c048809509e61c4c34b87bf073e18a414c91b5020a04dc4fa8ed90b1203b433782d901760d948e18381000a33420b9c4f3076e01a492189b91b760e7c0b98011109a1aea0b9c84d0d7d033e7d98069010213cc3df8173052e07dc8f380cf0fce1fa441c8dbb06063e32067c0810f7e01a40fb91e709e63ecc0b982970e261f043e18697198607a400883032442210441c82e70b46054437b86fd10120edc66880bb261a4ac42228dbb2386188c1b483c5000a1d6c4fa8a4726fe0a646ac831b11460e7c24b83ff0b761ae418680cf0b7a21c20fbc59b0b0a20da0f4c4f3052e1b2435f86c5207a36ec1cf8e8709e2188c1db875b109905ce2f68e6f01221afc0e181c71a223acc6688859241623846ff8ed906d209848e1412b8eaa1d943bd812b052d046671382ce817701a404087bf0816048408c8173117a4b441dd816703d201d4184828d10fa00442c280ba83d3102c0b983bb117a16840f480110d7606ce28a864082e7523404e840b24f616840d983c302da05cc1a386b90326190416c8515002105ce2d0836106ce10dc21c82d903ee1c3208cc7bf291a3ecc040809d1b760b2c090806902e6523404e81191d5e1df4185883318cd046693d85a1291a216c6688fb305ce188c1bb811903260b644dc870d0e0e073430085fb076e3b6402180d30dc10b6618182ef1079064e93d85a1081649cc1b38439216e17ac3864119a4f61684a46809d1b7613cc1cf85b50d52046418194371ade0a5c3aa877b02571c4c0c9411990b63344173862306ee49ec2d0948d013a36ec27982d90e1a07340ee8439087604ac08c8d6885b349ec20581f7086e35a455d81c704571d942f641f78b4235bc41e8c590eca208a0d9d27b0b420f6c20581e9054206cc0fe821906ce10e408c81c70e1907a618182eb107906ce1ed82a1137207f4386843924e505ce03480810f7e5234090885b013a36ec20582e709e64b441dd817306120c0c1508ee904e20d9c21e81bf068e00444dc8cd682e73344205844503c2077400b8172832739d41db4173881611041c3862306d211140ee81e1039a04ac0c9883d0b4201d414683bf05e605cc111835b0dfa20e42c487650ef60a5c1db871321b61e141cf4193812a3f441758367077e05cca29412b8c4652347d9840b10fa004440185790b0a3bfc14b824f0e0e1d543bd8367076e03b44268043073e04ac2fd890d1db2339c8a940818242216c040417d8ce219d47fd8192817715fc320408180d2020405d812110a63ecc2c686031b760b2c21084f30f7e3344187826702fa19c433a927b00ea0c240c987550eca1df414b862304560b6464641939dfe21041eb90e882fb1084668830f0176180c6dd8069010204844298fb3059613cc3e1858d074a40fc76c8cc30f7e06cc1fa81e903ee0b9c4a189591912283413182890bda0a5c38981930b5a0e7c35c864502fa2c2c6bd8d4285131df425f426382da1afc32241f783c607bc0fb80110d7e22f438685a124f507de0c083b703c60c0ca4985a1216e35bca1b80b50c0a1d5414b94dd073d07be2cd86bb0e1907a605d86031b7610840d9840308020fd46688069010204844298fb30b1a13cc66187bf078a0f4c43084d90aba07a40f18aa5117a00420f4c1e900220ce40ee83a3088507a6301830308820e8c595809e83671efc0348081024202ec4298fb30b1a099c2108cd1061e180c6dd82cb09e61f0c81f8ed9198607dc0d983c510f20f4c44e8e3110c229246fd89f71fb60d4c07681ef05ce3ffc07781e909d507be3018dbb084213cc0f181d10c4623a413185ed02da1afc0f7426799a210843b6836d0efa0c2c1738eff07ae3a320d9c30f10a63ecc3e087c30c0636ec66187bf03ee250c19a82e701aa078c0c08861076e240411381b30b5a02d41cf86b90e1506ce1878335128624a4424892b23fe26ec4b48a4906a20d4c44e9141036621dc212905d08d638a2113c719081107de3018dbb074a330c4ac8953141a338462e88a306a20d4c34b80ed02fa24a438982970eca17b40b681dd03df103c0e5417d908616cc2d886410a0a1eb414481ef0c1d02ee05d8fb482f70f7c4478ea9061248744208eff09ce) (ReplayFast.packedGroup 6 0x21641b481a50faa1efc3c18a3b12fa1f840ef8ba104b2066479c8eeb0c1203b431387fb14ea17820d2ce87033b087c3c3830b05de046c40180e482a707648224133884225143b6804b06d204cc1858787043e0c5c6d0827d1fa2154c04481f923423fac3ea8c6a8267493c210412b88422e744a2876d094a4cac6f988cd043d04663ed8d4919e206f2082c04b08f2052409940f586460de405340d19a42229443f8b86819f0f5c1de40bb805e1632010c65702a600842e240af8c96443c33940a5a8ee07a2000c0010b95025e0df836681031aa488c406f863a0c7a034c07300de191a02dc765118900be09082cf019e01a404087bf0b7e0464017888f1f66016c38681510b42166c66891e7088a110c184830306d20e2403a801105ce02ec38291c3022a389c033c1610395016e08c87bf00d200bc44781210b7e033c04081dd03c60b9c05d91c30456016c20b841323ce10d4633859b0eaa1df43bd8707071e02bc934405ba4d213cc14b871303c60b9c0f081cd111e3ecc2df80050796243402d870700ce188c09f83b701ea0e7c2d6812a80cf0c641a7405b83c60b9c0f081cd0b4616841db8075027e0c246a28622805f04642df80cf00d2020427987bf0c9600bc3398ea90b5e0c2402d8067039a078c380870305ce022c04b844106d20e1c1c0862319a2034c1e7877b0241025e0ee9045052e1c4c43187e71b760fd42058c9923863f242d7831123fe1aa42f8839e80cf01a40178ea9061219cc2d780810c96046427984451c22112420591e719a20e248e1828d05ce0a5c0698713163e49fa02dc8411dfe1c0c082402f8c9604642df80cf00d202043df81211f66016c1468765046217b48f38dbb03ba462c222844306120da41c4838103260b9c668802f073e1aa46e98e271376470c4c48096805f07743b2839d022a36e4759802f01361cb202dcfb302420464067806901021efc02d83b7014a218c06880671082319c381848a80cf36ec1db82970c960bd418583090c462adc0c9875b2112019c17340d19b76192c3aa877d156e422417380d105ea0c240c98067a4d216bc31183b7008613cc14b87131f66034c1bb80af2386102c89c8067137627040e6892911aa110c1348329034903463be8623076e2adc84482e700861d5414b84f324d2034c1bb80af2386102c22281cd0e0204b46a08910815f188c1bb80d3076e010c7d980050796243417540a589e60a5c389864b073e034405287550efa188c0ce87e710560a644fa8ce7015e102c46d91c2815f488422082e7070202ba0cec8af215636ec42681938ce219d403a40d18b42166c38191e7231611143118309105a1d6c03a88af0cea21346dd40a5852e0e7c24e85ad09e61c4c3258841106e0c2c18187e70c461d6c14c89f513f6339c4a88e290bc6119c076872d043a02944538dbb05b2213433a40a5a3ce0d9a02dc2970242033c034808109e61efc2d1877b09e2210418180f5073e016c431882280b74cac17387e70f7e24942d187131f661f043e1864b1986157445385831b76086c16c846702ee19d4714886106961aa44dd891719c2016c4c488a301a2029485685d102b103d63bd85a310820c0c492932b009a13c4431860101e904662df80cf00d202043df811903260484179819d0b461dec300884108761c3a0cec19d0632188c4318dbb001e0a5c85c8fb3078a0edc55b875b21120b9c021835b07b60fa48e18cd1000a0b2c1bb890d148e0ffc0d488a286b7067418c8ab721120b9c14b8623076e1d6c4318dbb001e42e47d9864b078a13cc03a8671034a216c66883f301a649cc89c8223137632a49bf41a58b5e010c3ad8cc306d20e0466880d3227233ac03389bb138a0c541898ca9122a4c446ac8129034a126a18ccf87070e1df449281ed009e3be403a42f380d2048406780810f7e0e7414691e719ba1d946dc802f0e5a231442d82c3254a33520c9c081023216fc06780690f7e04841798193073a231420a81dd022a33743868d111d6636e42d0809b2119064e1798119019e01a404087bf10c60c640c98f87070e0c2c18dc925009e0c046334319882610b4633419385e6020408c80690f7e064c41b88390b360c0c21b81e9a2ea00420c9c7bf00d2020408c812124d20c8c31188631b76003c14b82f3078a40f40f4830305de48844208d6f03260b9c2d192cb2386034c1bb83b71f660c4419a875b000a254c1658a4712e61cec84a41e98232033c04080690f7e00447c580bb03d10bce0908119078a01a404087550eca1df43bd8623156e0edc84482e70176010c8e192690622034c1bb8dd712b6351c175c13f02520694165c6230622375c4ac8a0d191213cc14b8713076e04ac2d785b30b62004c18d93111b76003c10141e9a3860b9c27982970e26188c1e2859b29161c34217843908760d8441e91270afe190c2d792690257034c1bb8870823316fc06780690f7e04642cd81e9025604820f4c7bf00d2033c08c809303d202044538dbb073e06741468297001e0b64165812085b3166c77f883706160c242c1862300ea19c42aa86a904360edc3ad91b4859716b43aa877d0ef6188c1db8299140227d4338927b251a470c7ad8cd0851b01a42cd87bf100620dc3b2812083d313cc090871304560a5a08cc3c50b7e033c040806909e61efc08c884502421c4c38c871b052e))))) (q (q (q (ReplayFast.packedGroup 6 0x394095843f094a02f41e2819916e2051c1fd8d2b013204f608384d48257077c24781c5038207240a380c7033639f432240e58eda015c06b8089128a0dbc0ad80b517062e2469787d5170e21643f081df02ee03943eb87730fe21fbc1ba813d002206842d480ad04b21db402b836f02b62e24459830b128a0da421f84a5078a2dec30f865f02561a5c726413d81121db402b836f02b602d45c48d2f0fce2b4a05ac0b510b2096206cc7c7249d02d605a808900ae0dbc0ad8b8906d225141fa83fb16e2493c05ec7e103be0f7422140b58eda015c044836f128a0da4927815b17121efc18587d5170e22cc64e8cbf148e197c6908b7b11020f149ed408981ae1efc02b876d06d23344187836d05ce04f43c7858d06161f543ec87e10fae1f1c7d981df02aa1dcc05e865103a20f14032818f01b222140448697048e096432a864481131efc2c687d51f6604f43c783690eda035c6688057061e0db43f087d70f8e0c2c17381df02aa1dcc05e865103a20f1406c88851c2a0f5c8e18005148e25840bb877d1986095c4518e130fce003c3f787f1016a216412c819f20b625dc4958fdb0e361d2c70a822301120d640d081c50392000c89880f9073d067e3f88281050e1e8c9d386550cce0d0448b8935208e08d41ac40b5827a1e3c2c687d506d21db406b8cd100ae0c3c1b687e10fae1f1c7d9830b05ce077c0aa8773017a19440e880650efa02d442c870b10e609646b9819e81b316343ea8fb319a2035c3b6805706da0b9c3f081df06d20c3c09e878f0fae1f1c18581550ee602f470a83d723860014523865103a201941e281770fb2330c51d8a35137e25cc35b905b05020a1c14280d911461fbc3d1892b09f602d442c870b04b21ae40cfc5ad073d03666688005148e272402b836d05ce1db40e8806503020edc66186971126091c38582590c0a02d417b839f09320d2c39c40bd82ee0b9c66187bf04ae067c1eb91c3000a0f2c72b92ed14a6291c6958a3b035e0a041438285113a15c44ab84d909ca1e8c47d892f1256081c31680bd01b1067e0ef8d0c8313042c0abc6090a3104f609e87d50b1904f606b86f50eda0da42c6830b0fae3faa095c1d90d1a042c16394cb0395028e02587810145035e06b924f0b1a035e3df80570eda0da4185877d0faa1f843eb87c702ee1dcc06b812b027a3344493836d12da0b9a09ec76d0616015c1b4894506de25b45bd412b8f1e1dcc3b6877d0616025402b86e50ca204ac4a2836f170e055c666811b027a09ba0abc1df0f1e0254049805706d22ddc0ab8a471a4221fc440924d0c960f1412c819f087e10ac955816682af359466483f516e249ec21f413d99e62dfa095c6e50ca20da46688fb3061e0db417381df0256055409e86cb199a0a5c007915f0e2632fc5238ccb0c960014282864302ce470a0aac3f507f610fc93d91c2827b1b943a2839f113e34ac52383c5065e0f2c6908a7d238621fc76c81670c96067a095c69b237a003c09e8ccd073d035e2ae87bf06d2180c0ad880706de3fac6d0883f19863ecc1fa8411076e16242cd91c3124e035c3278ee514a64bb451e828705020a1430b815702aa139400184690695015e3b6836908422dbc4a2837b0f622e74185877d00ae2e8c301801d0ee60c5c03387bf0faa1f843eb8feb02ee0fd42088419171600442ae8807107e1624095896d172904ae5d086e5036e193c7728a3f14a64bb44f7828502aa140a033c30b23423bfc30d40578eda1ec45ce877d061604ac5358b6f04562e840d486e500ce06f43f3883b0b1215941188b9903120cb42d28091034244542a888590ee6175417d8493147628fc4be89ef00ae2bbc45686408313019c3b687b1173a1df418581bd0fce06220dec067025609bc21081a904562e84459876d0f622e743be830b16de25141b48269037a0fd464e8a47000a33cc5c58b9907ae103c8228189907615d40c44269884225140ec81cd025609bc1158ba111662e743b6828d065a09a2146c067084206a4372822b174222cc3b687b1173a1df418582311732200c666883b0ff629d42c48e52846304ac137842104562e844598cf2837b1b942108ba111661df4185843f046229d40de8ccd04d108c61e286e5084222cc11884e0837b1b942108ba111661a5c53a869b037a09a66798b9884632164a3941bd8efa2cac008810b039617cc2fc816d02c217fc25b83f900ea12249c44067835210841158ba111661db43d88b9d0efa04ac13789450f7e1f840ef8231146a33846798b9904d21fec6668b2b0022042c0de8c9d237a0fd4456806684d310844a287b1173a08ac0d48231146a33845d081bd148908c63df86e508422e84459844d0f0506f61b4876d084225140958b9d0f621df4448822b03521b943f087d70fce0c2c7f581bd1c920f749e041a9884208ac5d088b30eda1ec45ce877d06162dbc4a28369172a3c840f193db03da0fd493d81a91d2a2e2c0028a47113e327434b87e70e16370474386050f7e1f1c4d786bd14a61dcc51d87a3125508ae42987b0843b064c0fcc5230d7619020f4c605233106fe67883f107be352485c85a127824b1c8e984f483530f14210864b07de01945d0883911664a7a0d2c14b22b21c2a099c64b0c8104ae210924f084225143b6830b0f6206943f081bd084225140958b9502661e3c45b876d0f62) (q (ReplayFast.packedGroup 6 0x3640d48087015a00640a9874501d6180c3c7839f0eda035c18580d900ae0edc0df87e703b21fe48fe8297046e12741178a4883b306fc3f38087015a00640a9874501d6180c3c7876d01ae0c2c04480d90ee600bc11982970ee2411411b8a4714121e9c28281d906162104a808e150aa207240e08642846f228c1fa8ce2846703ac301878f0ee602b40df87e7076e021c00c81530e8a249c1cf8cd1198608cc02b41bf815a0edc043801902a61d1449380eb0c061e3c1cf80d719a2330c04480570eda06fc3b9872b052e003c119c49d045e164c164422f92fa27dc11b85e4837f054c0758603015a035c7d686d10f1e022406c8057045e1db2043c0d7011203643b681a901ae1db43d880870efa06fa043c15301d6180c3d88087015a0edc42180190e8a249c3c7839f01ae334466180570fce226c5248a4712fa34846f485e120be0a5c07c87f90ee63ed438d8a1b00d63c7c3c641bf81ae02248d0876c82a703ac3018019015a0e7c06b808901b21db41b481e3124a341474683c5037e3ecc0a9864b032619bc16182b904b2091c71489bf1476221405d87bb27a608ca123c467046729e4090415381ae1db40448233015a035c1b4876d01b234140f180eb0c063a340df8fb319a2054c93d91c3000a291c9e083f50f1e1f9c17888a300221a5c0e08644846f0d343a041538ce20fe40f783d681d702b47da80190eda035c02b80ad0112036408e81530f1e091c8e1829504ce249c43a86d1073e1aa42da8cc3055625f411b8a471a4226cc34e80ea84cf035c056808904ce048214ac0ad048e470c3b680d90112015c668830f01ae00640a9878f073e16d4185811d06d224ac14a82970ee20aac746896d07ad0aae524839f0d5221d449386d10c9e3c5c19e4295815a091c8e1876d01b2022402b8cd1061e035c00c81530e5e1ec4133808710b20aaa123c0ad00320e7c3b680d90112015c66880d702a61e3c3548005148e0fec45187e704673a1c3d8415386160c5c033877d0241006606b8013052a1db406b808901b20da40a9824700321ec20fdc6051d1a341418591fd0ffa108c362840f07ca17dc7d483f914b6237441482748033181474681e303f60c2c3be8e8710b208cc4b691fd084626e41f285f710e6006425e4247815a0da43b680d90112035c14a81531f5a1e3c1858cd100ae1b44123822f845e1df43d842eb8a4a1ed2117c30b045e20ea16fc40f0d19091e7d686d1124e3ecc3f391fd0ffa06940ec810b23860f5c21f83c5048e072c0b6864f0d361bea123c6d1124e3ecc34b86cf0c9e1bea117cfad1f660c2c66885652a0201c42ca822f238606943f38ae2845f0c2c1eb8ae319c647f20fdc30b0ee20b7c0e2cfc1222a3dbc22d41538f1e0a5406b80ad011203643b68369005e07ec16f892702a60f547d981c5045e1f9c8228805237a042c20788ad048d08be3b680d703f6054c3b88c6507ae0cb40488cc7045d07160ec81c482a71db406c808901ae07ec3958153015a0da43b680d90112035c0fd82df0ee20a54185950108923eb41fc42df8ee20c2c74691a112da411421186c5226107ee3c78773015a035c01785d700ae334418780d9052e003c38981fb23860b2443a81a5000a0f2c32888b5148e078c3028e130d2e1c2c32588850c5e28f451a82d9941a25cc3d387a90e7615a41428682859706fc74642c9815a3ed20fdc0ad1f6a1e3c3b680d70616022406c887503f619440f18e8d0c0a0f5c206881910f907ee3c780ad001e0a5c06b802f0ee60a541db808901b2047402b812103f6099c49341fb82420b245238d2103f621fa164d1bd0e263c5c6be889d0692100427284d91352247c0fd887f147a28343d38d211afa27ac4fa937f1a86132424b86f3237e018428742958eda035c04481a901b106960029212831307640c441578c06012c0f186191e72055c0d291a70336191c364859d2461055e30c81e31e720b7c0cd8609009647540ab428d852a50541eb863d05f106f630281bc84df083411e827483d31a5c354839f0c0a07a49df4269860a0f6c14a82c8843b148c349821c848f05b40e54235a20a37ac3da85230a4a14741eb8011046349ec295422ba08a1d220e2c771163904ae34b8640815b02b4927405183c6186402840ad838a015c06c836f0eda04ac1e2830b01121dc4115832d015a1a32115c8031e3620ea0e2d24f00ae0dbc5bf812b078a022406c876d06d20c2c0e287550eae09bc3d8804b033a207c08d8c451076077c2cf8074838b1db402b836f02b62e2409583c506d2036418593db0389081e3da85a70a3a01d20e2ce7b16f506f64dc84f6825704ac42c87b0835f05b48fe818a825704ac92741558ce6223a095c05706de04ac1158b868257096402b836f02aa2dec3b6815b171222dc04480d90cbe220c095826f0353067403b412b8eda015c1b7815b171222dc432875501120364679812b16fd067e44d8e2b0dd104ae185812b23420fd4671904482ab015c1b780ad094904ae4598a3519c2219464e87552635022604487b0823319540f740e58616046206cc057128a12ec66840d7a49e163205ac0fb01f2000a04cc99908b2179a044c08901b20262028c04b1e72146422f80bf0956014204cc0b50eda015c044836f02b62e244a280d70f7e0da45c18d2f06161df43ea87e1170e077c459885904b2) (ReplayFast.packedGroup 6 0xf7c2058a39075e454401c8ecd14660db4552844506120a847748cd5272e005c3bb948d1062333415b40a996e222dc02f4097a0ee01ec04783df081628e41d7827107120d1c7668367154a11140fe83090541023e0909077006a023c20b815b1a4603d415b407b824241dc01a801d0f92023c1ef840b14720ebca468ed500f6064487d816323fa44cc04b408f806a002c02f80e7184101de70e89d680730f7c2058a3904e2059c0b683891a920794a468445061219f201ac85310ae023c83b8035007201dc00c8c21039e0a0c090408fa0ee00d403b8863184100d601a885717d641dc04780350032048405780a905061444691853124c902a683b808f015202bc0ad885501ca30245ec8b971b922d0a072c0e5035102be03b8c20815301dc195408f80ee00d483b830b070e308405484171e06213a03bd077006a22440908077032a00e413c8857011e21541c780af06161dc4595817b036a2224162426787be0a740aa408f90ae00d45f582670d5216d483b8195112201dc13c8e9500322ebc5cb808f1685099e83b889100ee065413c803902420c2c01a88570ce6215400c838f05061dc459582c5002206e635f83e4836b0f7c1fc83d71e6a00420cac12100ee215c1f040e7916e302203bc12120ee00d442a841300ee4b3c0dc8039057206545f68bb10d52215c0da80e708110656090807720ee4b3c0dc803918b6099c07387e910ae0652133c03517d62154090807720ee4b3c01a81b900720ae45ec8c5b268a104c3548a01174a215c0dac329268a099c18881b508110ae6185838703a600e401a8673106600442cd86bb0da906e683b92cf182e41dc03b92cf112252dc090807710aa41dc0dc807720ee104c090803510ae1cbc16541b98e5e00d4209889110ae002c0dc8beb0e5e316c9a28b7d06220ae4510901f17850ae6397869f10a230620dcc833070e0c2c3c38d7118ce33c40728d930892479c7668f05140e192203bd077070e0c2c03b91fd082a06e4223407785721f24185883d00ee159487d4413870e0f7c2058d9285972fac9a28891296e1aa42da8b7d175e302445b8f7284f3078c16581d0811f0fec446403590ae214c42a9077002630842099077011e039420c8121006a09e220cc189035109e662d8e7b1811023e83b8013184241dc00980350826106421184250fba0c2c3c38d7119e209e433e842d0242302445b808e885b0e1c4198449115a3b34322442586161e1c6b88cf100ee319c447903d05e2457213cd0770832108c18587871ae233c40908bd9006a104c83b830b04f20e1c2248d93039a0fd460488b70d36193473b8d1484f34d145be8c091686328c13c442386161e1c6b88cf10f9201dc8c791fd1b4e3f4c6d44419806a10247d64413a0ee104c0f180e5073618141f790b72595104e01a90771f5a00e4204427187be09c20cac1951701102660b8b4316fa4c4c5e243ab87562e0215cc7c906160e1c41981d323fa34cc00841d383ba105422340af98b60ae201ac855015e41dc3b8830b03a600d42588d7119e21024822883f092215ba204cda71fa61d0a0e9c0af024241dc185877103a6145c61083e18032342c60440af90aa2f6428b80af18410b0e3b88849219625741f040af9f5a41dc18587710072074c00c90f5165633344dc801103ba06f41f285af150e2e5c60c8b4319462df45e280d307f2002c1fd83e90b9202bc23584f506ba1d2c11190cb0e360b0c43543f987be0fc61eb84448587034c2d780390ee20fec1f485c9058602bc23784d109ea18e41ae80ef0e9613ac1118341110e0f1c1408a9087d31dc44dd89c518ba257444383e19ffe088c1f043e583ba19cc32284f502c235220e9c38703a6013c6e243e1840202321eac71b0bb101867ef86e90dda0f8403085a88307060c2d443cf86f64292052d1e701490a3614685230d250ef68f38c50875f102c88b4189821a0ebc0c48b230ad50ebe3048c4287570dec5a3439d96760dec5ba436f8c9619121b6ce81014d0d6e5b380f51a1101461cd805086b30c443548ce71aa225d44d98f5b0b6e0b0c7dc81ff0e3618ec1a586770a161e942e883b2869b1e843d1863b078e0eb21a4cd2906f62d3c0f1930d09ad0cf65ba85ad16ed0ca62d78f30863b100478c88a2861b1524293406daa2e1ea2006c5af19ce171c2e29013136601b4236800c80db16bc67389b32026171c2768427123601b2029cce700a6404c2a342fb847221aa17cd119200e009a17acced16562c4a179c65d19f1014e2d78ce700a50bbe3ac8b5e8593088c86a40539366171c02990ac858716bc32b9384856f49b4435429d856e19cc6a4888b02ce375414e86448573006443542b78ce6098a155c6ad0ace18c214ec6bb00210a5635f801085170c4c29b42738a3a06bc01f426797022dcc5bb8b7f0b6a1aa49484259a31a226c34d8be8848f1ba411bc6990d362fda119cd1522aa2fa210cc23b043108be459886b170e0dec5a641d983c6184414541bf849208620cac8c1168d054e66184e300060c344cc906b0e821d6c25140eb908e0eac31940d99db216bc3c980bb198623dc49591ff141a275c1ff87a90bea195c15b40d78b362b9c652829d032a0f742be90c90e19006e00d80951c760a82056c655242e20ba044c27304ea1e1c02740878a3a1eea02bc6551d7900663b680d70112))) (q (q (ReplayFast.packedGroup 6 0x1ea43d38d7d1dae0b5428286970d4a016427286490c820c3c4d4816708723f6c03a852f0a1d09ce18589271f6a197c14b8cc30efa1f1c15c8421061e02c4139839f0e8a07ac19f889b03e70fd43f38268816307cc5248a47137e435c05841f38d36197c44d819f0fce07cc4f542738f8e09541e2927b1aee09cc10085550e5909560bd80cf236e1b2c456825507ae1ffc3e942b98f8e0c2c4938fb50cbe330c3be801b073e1d142d682751492293419f89bf12fa27bc189831501720bcc17c4275868a0e9415c819f066227a2112c30b124e3ed432f829719a2135c3be91c30d220c441e58005189628ec51e905912c227244f58a470402283406680d31e2a35f4173839b1ff209d4111888708420f041b084f3001e1c4c89b915f1fb608921b0c9270f8e067c34b87450bf20d846ff8c9909fd13563c987790a7a150437485c50d2e16bc06743c39e4e00145d3432b8f8e0ae2175cce70caa374c05842b9881605ec13483c30fce1ecc195889a84d305ec9b187b70f6a081c175829b0a460f7415c401b8f8e09a420584d5030e516c8ec801b24f511f626a818728b649ec28f84b308fa11920c3c40b22a2061a067c17b0c92148c06744fb884a21a2277cf1f00d613ba27bc425075e10d476b83e489eb216426b44f18f8e13fa277ca1b068113ae2d3857689bb02543fe887c815b02b404643f187e22b5a26bc1950241135665b8833279913364c48659035a18ca056c4210446221a00bc017015901a600b806881a3005c068422f802e08ba0fdc01703f5055e00b8156897f005c32344bd802e229205bc017016d00ae00b802a813b005c04e44bb802e1872258c0172469129600b884a8937005c38e4497802e1cda248c017120d123e00b86fa8917005c9ff4489802e362a23fc0171a0111b600b8fea88d3005c26e445f802e1f9222ec01728e906de00b81b6889b005c3e6443d802e1ee221dc0170f2110e600b8720886b005c9a7442f802e4e8a216c0170da5109600b86d08847005c9f1441d802e1a9a20dc0172855106600b84ee8827005c9eb4409802e50fa1fcc0170c690fce00b90e087e3005c23f43ef802e2a6a1f2c01718610f8600b8ba087bf005c5a643af802e30a21b3c017187d0d7e00b8bce86bb005c5fa4357802e1a521aac01707e50ade00b87e2832b306c00b8c1f066e007401e82b7268a06543018c1706aa2fac2da892b14760d5c435926d048a370a1abc017183e30243f28ee486ab004c19bc0170b72307a198c64f05650cae34b864885c322b432442cb802e0c441878bb9174230dc04e42c78c960602145c49f05150b0641e887d0b423bd2141d1fd106e20e42cd8282856f005c4348c1f0fca22cc0e78c20852b005c60f40298c1a1dbc2d18295056e1a1416382c1107e41140ee8028827b04f407342c5802e2e84393833106a1099e3df8267007907163df81c500790af63b887bf007a1fe48d042b98a56004215bc76f052a168c81b8684853b078405742958ede18340c09393009a411415e8ebf05070c0c008427982d6072a121cf331039061e0c392d08117022c02782431c861e2a138c65f064e0c946ab93f884cf1fe411a425183c64ac426b422186220c3c8e19151084107f61858e69070e074c044823f1fa226e488e41b9802e0c442a141b587a619a406a9058835f0f4c334835482ab2dd40aa839c832b005c0ad8ca3062202745d7417b82ce3cb40d74163878a02a20aac0f5265637cc10f88cd1d1904663258118820316b494e8b0329bd039e35c85f281cb005c20e40d98d7241d2057c3dd07e1025e185838703a61e2a047c16d04c643140c9408b86161dc46e3401790a6005a01ac75d1181005e42b8855002d00861c4922105c20d7a00bd077002e3eb4045802110d63eb2010cfad006a1d54080926c802f048400b8035004206e404b808f014e21aa047c021011e0caa04bc75524da4b4c11c408f802e008404581b904ce002c3398c19012e05540478d49172e07842d581ef182e004418184451cb6388a04bc017037200d4445886b0eaa49b4822921c811f19cc0aa835d1a9207840f791e7088a08841818294811700d407a8fc8804300d4010808b01ea005c61081cf056d022e0ad8b88804300d45b08021068a006400b803516fa30645ec8097175e022c04782b68117005c1ef834516fa006401a83a3168649bc06982b70152166c1718803178a022c02186970d822fac07b90a281530f5c00881dd0885025e00b803507f616ac60b8097011f0bec30c808e812f005c01a804d168623043aa82390b46441c1ab8bea811f078c0c085a30ede0944754835d206d008601a8b61002e00840f1803516fa2e5c07a838907de06046cb8bc4804b0e241084021806a2d8460c8b43002e023c01a836d009a2a1c5be8bd9175e16bc0698311056e230411c875117d61aa41ac89c91e1e3d2c24980f12302119c2e48021137627144c48b1f12ba07fc38c8025066d023e5a18b97006a102c51c83af16fa023c2d188c10eaa49b43ef817b0ea23c941a38eb2811f00d411c88c0802f215c429801680f701ec27940178242214c83b8017003200d404b808f056e144469188010836030c2c08e5b0e91025e83b8013011f308460480170032342a00bc85710a6005a03dc297001e1c4c06c403981522e2200bd077006a048404b807b011e) (ReplayFast.packedGroup 6 0x2c609b802f09e63b6435c80b1024e0edc173875b01a6010c0d5890d13ea04a46598acb01da10841118a408357034c3898ce71aa228247e687a704fe1414320864b0cea064c2e387e11542211c0fc417d8042000c26b817d185604dc04f8dde834b34ec7e541998b46092a0bec17d1a760eba0a1c40b03c60e2476f92b10286110c12781991bc105f601084d7000604dc04f8d3b02f33e9c3ac84a482a74cac0f181810d761afc0c98815002104de3e3821d07ae09a48fe82630ce20a340c9409f83da1df404f927b0cea1f840be41278d72078c7d486050e1616842cd819324f60f5c857402189ea000c26b802118562e245dd810f17ca36ec1b38cf517a21dec1e580b1046a258c619871310d624a4438875912a6034c5b68cad169e0c2c1008ff8804313d400184d7044a3ed46618cd1052e3b648e18311000a27244fa8a4704aa0edc093839f0b5a127424c81af004213cc017800f0e26350c036892905a60a044dd873905ee0d2a010ced9073e16b47da8cd1000a272426b8255076e0a5c24e85e301da44643598697093227d44b0890d07960c4401088971126054c173838f137a192c38581cd03ba04fc09b807682a73b641db85ad1986054c2108c7f0d86188c38a846b0efa3a34a6f807703820dba0a9c1e3093a3ed41c4812d0c46336c3ad80c70e7e3fcc111811923ce0d92096c77d061604b2010c4d70f8e334476c8255076e3ed40028a47133e258418882970dca054c44e87e70fea3a1c3da86230a461d6c63f86e708420b9c8f380211069054e1fd801f0842188c3be830b070e04b60e98076824f3ed466891c3000a291c4fa896107960c4476c82970dca135c2eb812709e600bc0078713025a228c0a982e701a60cd44ac82d912a5054e35c81e30c0a3e543858421032631fc44382890612188c111839b1bb504b635c8fb507960c4466183fd07f60ffc2108f8705ce034c19a887112b2254c4ab85b10b6628344b98a3b04061ea43d388850a0e0a1c33485d8824f3b640d286b90bae135c66891c304aa0edc7da800513ea258448683cb06220a5c66187930f8e054c0f982e701a60cd44a9895b12ae25cc6778a3b0d6e416c0a7827f0c8a1edc32581930fce33ac2e68885054e210c2d8846f0ef21f140bc8a0f025a049c480831f09a23b6c0d541f389ae1f1c14b86051f2a07ec21041538f8e1ae42eb83b71f6a00144fa83cb06220a5c1fe889507f60ffc2108f8703e60b9c325867501a60c646758623108616c42d9875b0fe6054a0fdcc7f0c461df48d0839b03f5069635c85d709ae33448e182551f6a0f2c18886e5034a10847c382e701a611cc82c87bf005e192c0f941a5800a291c4b0831107f606945368f190ea509567da83cb06220a5c0588235073e13cc01785ad0e261be44388a3b01a6221416382e6844b07ac11284f500061b9426b8d3b07de3f2c1d78f270916438c1888235085e0f943898b1f11ee26ec4a98a0d1faa21ac3ac8fa7124a1efc3f087a90f4e19d4140818108ba14d433642358ef6168c3e380770852077435f830903261c32112c4d7000602c40f54207809e0f7c13b81f9840238da058c6b9250a02c433a87e083e71ae40fc864111a214942fc811527ca044a0f5c8691166079e1d781ad99ea0d7a067c3af19e60d7a058c6b9250a10a41848192815f1d643ab8b56813f0c2c0f6927b013e1f840f081ef015d02b60f791e7088d01de3e382828007033c27d84f51db216bc4938dbb0d363ed43278cd100ee109426b80ad00be470c0da84f3005e079c92691bd255646941898315146a1fbc3f88a470a1a000c4c4889f035a42b2056c4fb09ea3b6406789271b7633446618fb509ae01dc3b28425061602b48bd8421061e079c3e380b083cf16bc34d8fb509e600bc8de805702f71e848d240ad8b5e36ec34d8fb50c9e334439791c30d2200141e58e1b2a1628d44b0848f099a1e5405640cf89f63ed449384f51db2197c6dd8cd109ae01dc3b28425019e017c8e181b503ce00bc1cf8745249a16b45468a3b146a28fc4df897d19c227bc05c8dd30b9e0b747cc8060819f3ed44938ed90cbe334466184d70eca033c017924d147628fc4df8dfb13de02b48bd817b08420e7c18791df151a3d648c140ad861633447da84d70eca470c2398c4b01a608041738ff9090e02b20bdcb2b115a05ea0f3cccd034e0f5c0f380910d9e05ea0dac7650ff233b43e382350f6a295c269872d18920c320bdcccd07ae00440b686490c8a1ddc2a58356819f0c2c3b287f90f8e116c067823505ea1cb426d8df8819f1d943fc84f080ef109426b84f5044a017c27d8cd11b763b644938fb50cbe188c14b807709e600bc0078713249a32fc51d8a3d146a26fc4fb8a0d19c2404c7e68d7d2a0e3b5c16a86a500b2054c1878fda80ef249c7da865f2386330c03b8a49148e29344df8d21191627bc9268883078a0f4426a4077a3861f1c4938fb50cbe0a5c6be827308420c3c78b81b500ee033c1cf81eb03e6291203bc5af0d36226c16e87e70f6a1414156863100ee16a2067c17b019e0f7493d82070a3a1ffc17040cf819e0952139cd7d068a0cac2d7869b0566227c16e89e921ca0162067c0cf060622b2112c4f5084a13ec6dd8ed9124e3ed432f829719a2135c11283a504e613cc017800f0e26493465f91bd147628f451a8a0d19c2)) (q (ReplayFast.packedGroup 6 0x34ec1d781dd0b461dec03d80b10c96028c06cc7c7124a05e2058c1dd0b4601ec1d78181219a1c3406c81c90f8e0d3c0bc407b8d8a18043874025804a470c26b80030042334405883b71f6a00144e4896107960c4414b8dbb09ea3b6432a8081073e04d409e877d00f504f63118ab71ef2422421041359db209847da40b19f6a0f2c18882971b761dec42c8ed90caa01ee03b84f30176003c03d87130c5d009601281e7004a34ec09a404597621d5c5d240258162192c010800309ae168c3bd8859004a01147e580770147438c188836706ba1aa479383af01b20f9430c8713020101160228d3b17110116012800309ae21643bd80b10c96008469d8c2b1776043c5fb8be5079626f45a7886b26561d64314923316d9009600184d710b202c43258021004a30ac5c48bbb17ca16bc1b383cb10b22f943bd807718661c4c4388b1f01a628d45a7888526561efc02289b8804b000c26b80b10c96008469d8fcb21c6216479385af06220ebc3bd85a300ee0f943898a23163e27d44dd80250eb2537c2e38fa708ce034c05183de804b0f941d788c11ab20f7c24980251be6108a088ccf3174902c60588111026b36cc615411183d602c6058800309ae21643bd802100ee060406c81a51711036606c836701fb2eec073cb4f1c4e2f9206cc32901b20c4469d83ef075e0d741ef8f27085e0f9435480d30e264a74438892b23fe12841e483c713ae07fc2dd40d99a76438a058c4d70006023e30085a3219a1c1c0f089b90fc2011618184288043000c26b8021011e04446dd8cd11f6a135c01087650006470c18883cb026a068406c83b70162192c33786751db21f84022839f1fe616b406680d51f6a470c1e583111986027c01784f3110a28ec51a89bf1fb624ac4b982f707a901160c98fb5000a258402286ff206d02c600181350d7e04446dd802101fa0b9c05884f503f102c635f8fb519a2470c002896107960c4426b8765008a17ec76c80d3066a254c04f80b103ba25cc38684211d6a16841fd814f095e0bfc3214045808a039c463842081fb044426b80030042334409a80d91b76135c3b2813d03b6216435f8fb519a2470c002896102fa1b5421085a1110e088c86a88250c8a19040b081c127a636fc03a40d99f6a470c1e5831101b221641cf8ed901fa192c4de818e81fb216406c86bf01fa07e60ee8704826b044466891c309ae00843b2800303f204d433a87e10bd904d6010904502223ed4668800512c236ec26b8765000607ec21092010022135c3b28ccd026907ee164888683f341147da91c3000a25846dd87651eee0e7c953842128ce063e07e82e68223135c0108003011e044209ac6bb006e1902047c135081e023a09ac765208a04d40f0818e826b1d948228135031f1f8441b88390b423fea09ac67507ba07bc09a412783da49ec0e84111824e04445fb836717122eec1e5810f09ae0084001809f1866063c5a781f917a238e45b6808b174603dc263855e83f32fdc1b38005139224341e58a9f0b4621645f2896301a6434c4de81af066a45f4438853f0c96254c38c871b1bc625cc07885d8831f049c26b80030042027c619811117ee0d9c5c48bbb000a25841e5810f153e1d94397885901fa2f944b18bd11b2e2db40458e8d17460fd479f8c41044602341008cad12a625cc58f83ad0e321c6c14283b08223049c1b38b89177600144b083cb021e2a7c26b80210eca1cbc00180d90d72333409e8bd1009e2d3c71c8b6d03da0c2c04581d7165621645d18c3300222f940ee80d31286254c4b981110bf212dc17f818f07ea10c40e083ad1e7e02ac3218285050e0ec432585b119d5063e22281cb031e05ac1aa823d041104463b28ccd16560044076811104462bfa0b3c6670f822212093c1a50006049c010413d8c0a04f2093c6e509ae049c69d83ef06ba438c27a8f2702ce0d7c0fc83df1c723e9c04583e108360fa463b845d08120f241e3846f0cd907e669d84d7024e13d4793816706be122c0ba81f39b2e3e9a0d3ce251c5211bc113417d8712078c0f783bc82eb0d7c871831109ae027c1f2835d07de1d9412b808b03a20f8420d83c5188205d44b089c9058a0b5c24c822301f602341008e8912a625cc58f87190e360fda0bac3111aa225d42db83991d120eb42b982a918e5059e3b285a305c61f7c00881dd0d7e1c3433a81930fc240da07ec5a32656060435f86750326411407e412789ae027c3b280d90d7234ec871835f01620f84093895318ba0b5c4438d9701da088c7d385f921aa07b404684b705fe411410a820d02d6064c321412789ae02c41f080d906be1d9442c8f27199a1ae46cb8fa706162cac00881bd03ba0f7c4a183c5088a36140e084b702e902c63b28ccd0d72025c02d91e7034e077408a8eb304f1027e3b289f319d9008627a817d1db20a5c6dd8cd10042000c26b813709e600bc007809f0e26188c058839f0b5a049c1db8ab7093a0a643ad8e5513ea27ec80f8697141225441878fcd0bc6108413f80ed2242050c1ed927b071e064c2d08706824f3b6431180b1073e16b409b84f30e2600bc26085a30ef6054c173804d024e25844e489f5035610840b384fd092607ca0b3c48308f249ec992912102ce4dac07441f38816178c8b2874083570c3c33f41278b5a1c4c6738a09144625046e987a706260c5429f844f004d) (ReplayFast.packedGroup 6 0x77420a808b071e023c04d8777097e0aec2d085550e1e196c0e38eb28137077485b870503864c92047c08b09ea135c001801500da025c010800b011e0d9c0738b88811f00d469d835f1f4e38e41ef408b89ae000c00a802509ea01b40428415012e01343b285a30206022c0da816f1d6613a41a392d121764c92045c00309ae005404b806d004a13d4010809f011605dc047809186ce03f45c4408f801602440478fb4812301341948d3b07de3f2c1ae8f2707ca3e9c1ef86a906b227247ec8f0f01e2124c4f8832907de3f2c871835d1e4e0f947d383df08120c44a1489bb12520f1c4c487190e36109c31d408b8042135c0018015004a13d403680850126168c04b804d0206027c29687650fc210a418480750906156c396800b0c960804045808f1a762e245fb8be5169e043c71e408f99a20b9c7138ed881173f2c1ae8f2707be0c4471e40858eca411495392010baa0e3c00884b50b024a8c383870f106e065c3f0406d812e078c1c492b100da024c02e406d8eca4114008874b0baa166c12484b5106e26743f080db19b5016e147918d18aa2ea2021c04311663f2c18783e080a70d9c20d804391660d741ef8aa707c100d666881352385009626b80150eca3334010800310b2009404881dd0d8a010c01a8ed905ce3ed466886551c4e034c8e1913907ae0ce44df8db9036a28ec02d80bb0746058c442403589ae000c010801510b20094021807b006a0d9c5c48be517a22d3c71388c117761d7419c8b6c806b069426b802500f621643b28ccd00a60f5c19c80d91a760d7c7d3803507bd016e08a8eb3099d014e26b80250d8a01ec0ee81a110b21d9404f8d3b07de438c1af8f2707ca014c3f0817700860f7c02d841b07c201b401a8fa680db034c2d783110dca0b0c1f487190e36171c2e4886b0c9613448b686390e9603bc11184ed110e248c4b381d51c0d016e36281dd012e105408a8db91d6605740e5405389ae009403d876510b234ec1af8f270b5e438c188809f07ca0fbc397804307be034c0298961148e365c7d3808b0e560c2c20d83e10fce380c1a882c307d2228c07782230e321c6c2e3862b040e0ec44a9828512e60eca029c0d319ce35442e480851c6d010e0488765199a06f2012c765199a4114008805b0ba6388c23d8f7725121d2c3ef8303165631c42d08ab70fc211b48c383a30c0a041c0a2401581460a5c6dd8cd119863ed401283a50042000c26b8043073e1aa42da84f51db2195400383b7093a4464151881313922734069846b136632241738631024e1414311875b109a1cf427980530f8e06848fe87b4800f3ed476c86551b760e7c3548cd10ef6001c17380d31ba602c44dd87c700ee262449281dd215a053c03640078ef6168c1cf85b5052e36ec66881812656078c0938007081e070c03684f30176003c81e8713106e019400a406d881e1dec3e3936301361cb424184790461001e99581810c321dec2d1839f0b6a36ec354829700ee18a427980bb001e07dc2c087130fc2019427c819108ce001c52388a307ea005641083bf071209fc210830f00d9001e7da8ed90caa339c6908015000d01a6501889a8087000c05182971b7633447da802500421b9426b808f076e13d476c865502fa0b9c0699139137627044e28ca9131223544d1891501621f1c78980ab137206840ee8339081e04f4386862300d21d6c021812901da072c0a7815f215a468c03a86ad0a0a153c0c790f1092611940b440b19f6a44e44dd8c9b0b5e0a5c66184f30176003c3898e1712521e9c1e883d306261a22055c9890b5e330c7da87c700ee02c48fe877d0aba13ac06b818b0f6a188c1ee92d10a0a148409f8421234602ac0d1830f01e505f6110817d000e13cc3e38f1304a6103c06c417d93ea258404783b70442454409384210c4631fc3ad8cb307ea13cc06c87c71e26094a0bcc115083d028e01280210006135c0518c2b171205e40be83391bbd05f6615817d1b65063e373804304520b4439f417d97ee16d41b3877b10b201dc5f28c330caa1c4c0be8b4f0b8623044dd875912522db418781ed06162e8c93d840b1a8905f60938dde82f3028c61584d700060084012808f1b6505866738217227104f620781dd0b42139c93d818b08864c941d140d98d8a0774302810b1f521c2c0e585a1032212fa051c0a303d502c68fe801107ae0c0c14e87e10581028e00180250042135c69d83af01b2135c047835d0d520ebc0bc81ed124a049c185927b0fc207842248445070e0fd4209408f80f61dec04780a3027a013410880b124f610dca75413d811e180442c877b0b4614044db84ad097e0044181829c81634cac0f18aa51371028e047860110b207b41858e69097e078440c829c804b028c8e18fb519a200144e482971b760094010800309ae02c41db813d073e0204167413d83ba3ed4002896106220a5c6dd86c510b204d43028fa9021604f438585a1061621cc25f40b183ba470c7da8cd1000a25841e58311052e024c26b885900f63b641cf8655137a0b9c0c0932b033201a40e381c90c463de4210838919b6110c0cd835481470094010800309ae028c615836717122eec08783cb1b660d9c61580930b46216403d8be517ee19544de886b169e1d6430c826d16d9028e05181a480f707742d1807a81470094001802109ae34ec1d781ad10b2)))) (q (q (q (ReplayFast.packedGroup 6 0x258401082e705ca06ac1db82450c45008614b801d09e6180c01783b7019200d43114015873e3ed43018745004220046fa85d52386124c00a40218c063ed4493864f073e16d400e80bb09e606e414b87131256275c51d802b110a14241e888590281000e00680130002056c001802106ba0f840218025075d010e30185b5059600741f28a2312c233d41af8245005e3e9c0d583de8043000c0008021004b20041d3402180060034009800102b6007430184f5004a010c0108bed17b62e645a28b630caa0c3c06980f7118238f412d825f1531008619480470e260124028830f1a1200844968b5901a633bc32a8e2480a32cd48d68b52809334245ad4047968e46b45b240438086129c5b180471b2e2f1a023c1e30b4618640c0871f00ca0e442224043805e02bc435402f83c6168c30c818126561c7c03286c7248628ac561402589ea000c00680130002056c00e8603048a049401a8025005e0ad47a74035894e3a32017ce95005e16d45df9313167900be5118961139221ac3ab8bbf171a18fc59c4003801a004c000815b003a180c26b84f50652000c1ae8f2707c20f947e3830f0c9a1a6487683df005e045c1d7402f86ba1a641f083ef0e26342474586651f4e12c41fa877d06160e6c0d4819d0aa611b2001c00d0002056c30184d7000620046fa85d5092621a421d820f089a00563098f0c8007003427a8013000621ac00a8d3d05dd000e26b80010c0600740178003006a010432a8869117206dc107885e806b21a445c843d087611340db820f16821c4c2da88d6805f34f4606402597662f741c58f5c802b34f460540038efa0c2c1cd831700ce1f840ef86d90236000a009c00102b600743018345013a13d4006832900263ed41cf81b909e602ec8e18ed9000a0f2c32a89c913d626f444282e7147628d46cf8015137e24ac4c48697124e38a438986331e963c3422984c31aa61baa009c00121fe000427a800d02b6135c00983af1a1242cc7d3401390c6004a010cb451a122cc200acd9f0712078c77b4013882e007404e860300061dec434886b117210f4226875917ae2d7c713830b1682338c6d080c31b3d00360098000801312a479b400390d221ac45c880a80030214010802509ea0ca400a84d700020d9c6dd8b8917ee2f945d18655000606345a785c317a203dc24a88c1138a178c48a84cb079d000e0008b890042009427a8329010a2e8c5f28dbb17ee00d41d284d7002a1d943978003024e06d45b68c3300121a5c9958db080132db41b3830f1b7606bc32a8a9f001227247a58f0d1b2e03e42498bd10b46086c2338e2929be26ec38d898908a9002632a830f1366273c74b800c8003021427a8025004200040048fb519a20b9c76c839f101a1082004c869008622cc44b8fcb06ba3c9c1ef83e1061e03dc0698e2f09be428c32989c919ce35442048491045e114412f84d10091000601a83a5010a008401284f506520054397800309ae049c0da80091f6a330c6688ed9073e1084017862309e60c3c32a86a9000206bc02a800d12c227245238a890932417c07d80470e360c7405a40478caa24aca6f89d7147611bc319888502b20f442c5400d8caa34841cc800d07a22212000cfb5061e0e7c35480510caa330c08e83b72656000449e89611392291c02387190e36014c45183531aaa1fc405a40538e361c641cf86a91f6a0fd444a84030802014c2ae850b0c5218c40e189d91316283451f87ab110a09fc1764053816a026427140479f6a1954661892b125a275c51d8cef03fe18c4442850d07a60f4424280630772253c502899311be1d7c23880470b960fb413240018caa0c3c6738d2113660e644e7888503fe18c41e983d1044e000421340518caa426c02b87a11ca1002619484d70eca1cbc69d83ef1f960d7479383e11f4e0f940048d9706bd0026354830f0982168c30c81810c96040402a87190e360e3400489c913363c3c22c84930556086c4eb8467243500d604284f5004a0084028803501223a5443488b300a5014626b8003002a027c0428e950042009427a83290eca014404783671b762e245fb8be516da2eec61983cb0caa00147f981af139203346cb8bd10b464cac34b8f0d0926086c2338e2929be26ec4e28719131225740ff833a811f3a54194808f01363ed46618cd1076e188c8e18ed9073e108427983cb07f61954354851b188206bc4df89571fb60bdc19d409b9a7607cc1af408f9d2a0ca42d1932b0c32060434b864b011e3ed46618cd123863b64210802f09e60f2c00283fb110a146c52383a1146a3f6c451871b12e626241a6408f9d2a0ca469d83ef1f96438c1ae8f271f4e106c1f083e506b2015408089611392291c38c871b110e2f8c6aa87ae80a3135c0018015013e021474a8021004a13d4194876500a2074474683c507ea023c1b38b8917ee2f945d18bbb18662f4432a800512c23cfc111808d04020ccc4a9895b12e62c7c677905b0502069a047c4d706161d941cd826f1d1a0fd40e883c500a2095c04f8e9506521cbc04d808f1f6a330c66883b723863b641cf842103d213cc0028655188225844e48a470742221c82f88a30e360b6c1d8408f89ae0144459808f1e4d026e74683f509ae027c4348fb51db20e7c01782e8811f05d47e5408b87862dd2042c4f5004a135c00a87650042000c04b806d010a) (ReplayFast.packedGroup 6 0x13045bb8f511f96299c0008369067a2dd44ee865f10ca08b43ac89bf12fa2d4405c8e250bc2177c8038539018e03b439a91570ddd00360048001084a0dec0068013167a2d045a78b4500361a7c000837b14be0f7c01083ab09022924523897d1a423c7c50d806b0772009442c85ad073900967ba828b0bbd0086260869f00020dec52f83df01ea1df418580190f8e21641ce85ad04e2197c19f82dd04ea00ac3e74013801a00040048425003221640128027273e03d41bd83450026102c020802f004210d41ae83af06be0f942459290805f109403e4021884a09c432f802115162fb45e3934b184639ec3a3833f098a29145468795253900860178a4700422192017c65f19ce34845048047009229ec441827f065e38942e385cd17de2efca6d88430b6211bc27787ad0eae17a44d34027801a1f1c0128001003203d43be830b008613fa012c001003200240068859084a00940138367185630545f2849b12c630cc1388713125624a451d89bb11060cbc2e3402780020064004800d004a03d410f822309822164212802f086a0d747e383af1e4e13dc21783e50916292452687131eea26fc4fb89ef0e820c4c193831505e6127c01385c8805f000407a8019102e087c11d800d103e002401282a10446012c26088590efa0c2c21283690072102c02080bd00a2011c4f58a47005e400412c40518776238493d816d04d603a2024cd2107cd00e6000837b0012109401c8a8b18162fb45ed934b17621064138833f05ba00aa01cc00106f600e44fa8a4700922a0c5f48bad181a28845eb89dd07961c4c8af8b1f146a0c8450d81670b7501266be8049235e3c54271899900a21a7c2409341005501465f78bd30e26350c76b84572a1501265d48481176500e60458005175a51245d9937904e23dd2012c0f5043e08ec3be830b1ff2012c40f8859084a1f1c01c8367185630545f2849b17ee258c0128045008e08dc4e489eb1fb2412412380ed0926162408284fc804b2fdc1b3823b162e2eec01280052a16219411b89c90e66412201cc7c701ea1df41858ff90096087c40f8859084a00e41f7843506ba3f1c1d78f27091601241d280450c9a09cc524833f108a1012024cf2707de08ec1858b1721c60094188864d1cf60cfc8c6819f0e623d6c4f540398f8e1e4c26080f510b21df41858379084a00e45458c0b17da2f6c9a582710cbe39ec19f8761148a067c16e89ff13d2286490c87f6807303d4212834500720e9402080450caa011c4e48a4704e61c9412c823317d21fd40d88058808f339c53d8160808b102c3e38269008737fc8fe40398f8e03d410f823b0efa0c2c7fc804b103e109458b886500160c4400289eb148e009412c802f04661cc439a8be917ae226494e402f846e193c0cf4025810e353403a8525133a0522009c425002621944058045000a27244f58a471e2a00845f68bc72696308c52282dd0fde138c482903b0992460c0c186f080431d5c5df84811791003600080f5084a00640728021001a496a010c4252821004e21280ce801b1e1c13d4009801200346dd8cd1000200641b4825105ce0ddc311830b03a604843be812d03da004c42c804f1db20c0477c80d31372004403a80b10b36064ca45400d8012000400c836904a20db40068b891f962dfc4598b7d00261e22006c00106d2002400c825106da0dec1a483df168a22cc0068013003733cc59c40138b461804492802d03fa1ca4098400d8002002400c836904a20dec5a1400980020064212800d19a236ec012801305ce0ddc311800900422164020801b01a602c2010c00d124e1094012801300123ed43278cd105ce1a4451d89bf21ae0b3a004c00106d2006466882e706ee188c18580390efa249c7da802f0f9e216476c865f00f20804044827d047e013c456802d0bf2045408980110a3e0022009c025001a0a5c6dd8cd1084a000400c8013023a249c7da834522a2470c40d8e1b000a095c1fe83ff148e0dfc6be84d912d5004e1b48dbb084a454400991c30042206a012c00d0241005601685fd0be220cc4564013821a10948a880df23850036212800100320d1400a8013001a00945338b891f962dec5bf8b33016e1a6c1168cf3137e21641ce81710b5e44e431885c50246032c299844f004e1bb4238871713d226340378330804b00340008013002a10941bd8b4f16820f7c5a28a5f0d36193c42c839d02c233cc4f58a470dda0b74012400d80020da400c801500260db418580390efa2164006804f05fa0c0445685f10be604549e4400d800200641b6802f06d20c2c01c802d001a045408980090a3e20cc008403984763212006c00d115a17e2017c40b08f900b625484ad23ce516a009c001084a00648a8801316f62dfc01c86db0f11004e000801922a204340068013023a0054212836901ea1b6c010807d005a0d9c1d7830706bd00b6212864f005a30ac5d8847f17b611a470d869b09c20c442d7887b146a13341b5817a805b193c2128111000a291c6798bd1235e45e4015c005148e27ac8208025805a0182010c2b106161df408688ad0bf23e248f38583096615d441d87e102ca18da00acb7d01ca004c212925a8027000400c83690bb5003621280191646037c07a8b708007193c5eb40018002056c26b8013001a000c1cf8421002a073c30185b5003a13cc0dc82971446)) (q (ReplayFast.packedGroup 6 0x11600081e3072a105c36f8ddc805f00bc60d4043800204bc04182be805f00bc01cc02b052900be015886b24da00bc62d82451a7a3022018c001070201c40f08675218e07bc8f3402f866e00ae42d800080531ae46a74027983649b462d883300f61b8a012c00102a20e040e980238f7e410c01e4021884a219a00fc5230b0d006642e8000800f0c8c000400587ea32fa000c0010b1a006400381cf000900660008b83003e0064000800501ea3abc60d401f8002006e2168868801b3b9443f865517ad00266938a76800f00045c180070032001407a800107f221943aa8eb6800b0004166800500020024612801f00022e0c5a4837b032a10b43018021176a006c0068b9d17e20c3c07b85b510b22f7c32a84951ba623042f189bb0e6624a2010c37b1c4e41e200fc001184a2e0c1ad8001001210b400281e307360084000842d092e105c00d8ddd261a110c18284bb2486007a010c019032a0e6c42c815708c221aa00fc24306a9006e61b809c801b104469f4009800230945c1800900022e0c002886900320dec5a4800d02fe41a2002c0011706001400083f925b900265b387591f4100160028001000e03d45c14005800a00640034005873600041fc80091122180c0ad84171bce00c4002809d23964a646ff899d244a004445885210d2e1ed43df83f101ca01044b187d1264a053c67f865510fe28d44c48632800b0004166800107f2306c607864f000221644b18bdf176a0014736950b139227ac51d89bf00462fc2004c001170600046078009003645440068007000230e400083f910b201041388865184a197c00083f9152623245f8833f148a1cd4398929c803700340008c39068a047400d8859181e0fe45ef8bb50cbe00144f289c913d6291c51d8fdf1e2a4bc44df83fd20261ad4384401b83120004009c461001f0fe4432400d8002306a004c0010599001e00083f910d1000600480070002006404b80a7001a3a042cb8cd0801b000400c80070012025c1b4806d03c6039495880290c22076455b814d091a038c822801100ea166c18490ab0e2201949ed40098002006400390ff001200040038019259e029c668837705ce0da40068765001e470c02e929909d2200c4ce84b50ba9003e0048001000e00649678cd11b76109440d400d82420026003800100324b3c07a815b0002001c00c92cf01ea0db41b4841d16e201749399299100609244ce84b50baa2df2003c009000e000443180188013000400c800706d2182a003c00100320da4006801b19a2001c17383770c460c2c010812d03da1df418d87e108da07848f380b30891001e004801b073e0a5c6dd8cd11f6a0034372800100320da400981e3014e4ac40108007076e2adc0128ed9001e009c69080052386102c0a180bd0886042400f83c5002202ec08c8884804f16b43ad849d133e27244fa904909321acc449873f04520974340401f80020da400c81e32562004c2058143088604241ee801123fa13aa007c00900360e7c0008369003200340108013000e2adc0128ed90b5a0a5c05383b70eb612746dd8cd11f6a007c27980bb001e1c4c6ac901f13ea0c94770401f9db216b424e800100320da400981e32562029c66887c7004e272452390490bc6020434b80ed026e336c8e18ebb003e22743f387b50a4600448f381ca804f330c7da800505d604dc8e1402583c64ac430881d9091a053400880e30b3620643f09368800f000400c8369001a0084004801b073e0a5c6688fb510b2060476c864b0b5a001c8e183cb004a13cc05d8713163e5362012c77b2656482c03b4007801a008442c801b0012001c0a940218242006e0068009000200641b4801b17123f2c5bf8b77116600941b6830b004e04b40f6877d0756534c010802b22be0fd4223844108da07841aa89251ab500ae000836900320db418581ed004204b41d58fcb1492291c4fb843316e6216449281550f7e1f8423680d103c204648f3402780362df2012c01b17123f2c4598b7f001a0004009925d014d006e006800900020dec07a8013168a2d3c000837b01ea004c1ef8b3d061600641b488b3003604b40f683ab0fd2008425e89f5148e10cc8af8b3907ea11b4492402188161dfa00dc00106f603d45a180138616000400c8e8d03a2078c8f380b30b361df4072861110321c44032883c801b00240008019084a00347da8cd11b760a5c493839f00260b9c1bb86230242216476c80d30cbe38946b589bb2386338415c950709e5004e0098009001a1d141cf8927052e36ec6688fb5084a000400c801b076e0084053805f0eb60094279800f0cf100968e18fb50002006442c8ed90cbe4464662827280430a5c24e89271f6a008405d8a8d059d008624e811d124e3ed442c8ed90b5a197c15182b913c2277419780d523860ffc1fe85a91c99006e0098009001a1d1449382971b7633447da84250002006400d805f2386216476c865f004213cc00780ff064a1382010c65f008a09cc0238a468037130408e8745124e36ec7da8425068a095c42c821f06fe3b6411189710cbe276c3b18def09e60ae48e183cb00561fd4247401382420036212800d16fe1e240008009001a2dfc009842517122df41b6877d10b22ddc5bd8f511f96299c19e853b073a197c432822d0ac625f452287350bbd004e2128789084a2e245be8b7b10b2) (ReplayFast.packedGroup 6 0xda43b8830b002e00bc87b802d116600cc02781bb107e2104822800510ba15640ee838f216d00ce000802b057a012c4928e6900320f1494685590fce4114440803300a100be000830b0ee2020c42e8e8d1a0a4a342d0855329d641140e486d4802f00ac00d801f27da007c0068003005600bc14a84250616006c1b480190c3e00e401e8c21002e1f9c822803707ea1a341e29487146a338403f8bae806f4cdc65f4017802e000c18587710aa5005e00080030056007c006802f052a006c1b480190c3e00e401e842500461dc4946803b07e60adc3b4835704263c1c063808d027609043a48443085600dc24983f503920704321801717a615ec610403b80024a34185883b0b4a02549e082a51b12077c9b38074807300041858771008e3cb407081df188e051c4078902806729cc02d402f800200ac00f812f0036007c9f6400d8002007c00d8369001a3a8465a812f156e00c401988b303c6181401740338002216c000801b003e00342128ea1025e0122018cfa706e60f82006c01f001a006c01593ec805b0f841ba83de801b000c015801f00360da40168425003230843b8800d004b042c083822a801b006c1b480230056003414a4023800208f4105400d800200ac18580830ee20714011832d001a12dc94485f90fce1a5c36791bd00d22f5a006c00101ba03140a781c102d61a3400683c5146a25cc1c18bae80471dc4666401f8002216c610800300360da40118025259e00c40df804d003e22cc02480010066014c0498415104e431c01d847509564602018c003259e07c411c8ded0529009600080a5100612e43608e2100b201540898513218d008e000885b00064b3c00d800700064b3c21281f10091007e7d3837d07bd002e2128864800700e4001802b25d5001e5b0837d1685000e000801b10b6000c9f680010006216c097800a800b000494694011b1a4f0417881848007000442d800700060014610800110b60c2c01288b3003237b43aa8c5b1d7e1f9c5ec8beb0d5201a2005cc5b25c50016000885b00063084000801b06d2216c185802511660064a088e69124a1f9c005864b000a2082005c0011cd21f9c492802300161534018840723ce1aec00f4031878a220451a8ce10256226a005c0010062500400586bb23cd008e000830b03c6341405686712519001e000800300360da401180071d4232d4097860503c622cc55b802f8296042c12983030892111c1e2928d07ea07d485b402996da0df45a740238002000c00d836910b6001c014802d21ee22cc00c802f2822195418585a31cd201ec49280230fce01a465f869707ea2084942402f971e0dd459d402d800218140f18e8d1a0a00b40e4842b251a16844ca90b68053001c001801b06d21ae4016802921ee000442d8c5b1bd900a600086b9005a00a403d9285124a49149298192805b000423b8d04800f000442d80071841007e01881b3001700043b480c10c89001e00180011166216c013886480070004001842510b6002c00a4003800600ac00440038002216c6108001000e000c016885b003e109400d8c09046e193c00c8a87045a2fac5a189bf12fa2a2408f913917b1007e0008425003d00b6000885b0012000442d8c090002216c610800110b61094a0880010006109442d802d00360da400c853b0f0e00bc5f580570a3a00fa02bc69f084a017c51d8a35147e26fc4be8ce113de291450f865f072d00fe03987cb043248f2017c0010f0e000c42d8425005a006c1b480190a760c2c946805700be28d451f8ce113de00fc2318dcb026216242cc91e7005e10fa01fc0190616109401f864b08720d5c0c882b70c921a5c0cf405fa66e228201fc425000200fc32083470d2e2c1a02bc01900ae149429180011066086447e882680af000410c8057007e19041a38adf104d015e419843906ae064414f864912121ef2017c1cd0de21bcc34f920c805b000400fc083282100465af83731729000e0018011002b000421282ae8023000442d8003084a002e097941080070004001885b0013109446140038002002c212801b10b650440008833003e216c185842506d21e1c0048019000630240089345007a228451a8ce11312308468a91bd0d3603ac02b8a1e802300543df858f0021007e00093cd104d00562cc87fd1075004600087bf1e5a3b941f58a3f13de308468a869b07ea1bb40e68442801300040c4802d0f0e130442d8833084a0da400a88ad0bf20454008855d0b32007c02f87e70afe002451a8133114100266048ce1268a10940178a3b137e30840048001193632a467085d71e2a32741fa83fd0ba2513c99784e31352112c111899909461d046118bdb1c020ea4143862d1251017e000801f061620ec2c383f30a9a147c3b49479017d00be01e842520e2228444084890cbe4d0433183cd1e2a29dc017401f8ffa007a00dc01b007100be1a085bb117d006e000885b183616e400d802f05f601760e780a080b300041c083631a2217e420a8fee80ab4b041b8404984722192001c6550005011e3fc872a8037006c023802f10d2073c312401b8036011e023802f039e0122029c76f208a17b475f83f306060c2403a80110aae33f2028c1dd0d7e1c12025c0011cd205cc6c64049805616e2023c4fb027200ba019c0010ede0e042748fc105c600cc255803b104d00be000885b005d))) (q (q (ReplayFast.packedGroup 4 0x2a40f08f2d09b900b6206829b004500061578000804b101c0004023a2260002010cd190001007ea5f800080370f8c00040179b1a0002009c381000100461a18000801b0f64000400b84260002004c3930001001e000885b18360a540008003001a0ed400380090472002c1c28ded196900260008003001a0ed409781f1070a0022006c2950002000c1ec83951a0a0014212885d0106010400593371812316c00685af0022228461082931469004600085af00060f640eb804705261efc51a907e801b000400183d906160b7c041885d072a3414002800b18b641140118c09266e1d54212826710fe28ec51f897d13de3084006934d178a39e4347400d80024a2401280dd11a5001e00382fb0002000c00383b5025e07c41c2926d0041001e0008003072a0f6468284fb000b000418583d91a3210448f240038056006c002800700560a5400d80050006003415f8043047221941488373172d0036000800500360034097801104723bc2006c003082e006c1b4824c800b000442d801b001a00149f6400d8056306c00080830006017401a885b18b6117c43240058002216c0008003000a081460d40058002000c94380831636011400940038002216c60d80010006007c00d8ea1025e32d401888b310ca216c11c40038002003400f80030036) (ReplayFast.packedGroup 3 0x24007802510220f5a007c00700290026005926d0012000c0068c1b000e006c2058179004e07946924001801649b460d80070006003c2128013003a0002009c0070006002c9368c1b001e109400681870001002e015800b0529003e016800d0012005a005c00b25c6004c0e7800e80274b8c0058df500050046003800325a2448400980c11be2004200ec003001a001c00987668017001c0058003003e219400e809d2825007600e8497184a2d9c4368b9c803f002c003801f116600a4435401f9186002e00c92e30006001c0068009004210440608023003e0044005802f1d5622a2017c01d14aa003a00bc0170616)) (q (ReplayFast.packedGroup 2 0x42004cea110d100160158c1b005600040018df50002000c8bd85b9000e4fb2000c02b0016316c9368c1b0006000412280048003002c9368c1b0616000c006829500322f6462d8755000200f40048beb003a003c75f80250fce0fd41eb85850afe308445982e9026632fa004c00b24da000c0068c5b1836) (ReplayFast.packedGroup 1 0x5604840158295005600040018c1b1bea001400c8007184222cc0048003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h44 h50 h56 h58 h59 h61 h96 h122 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3795,Z845,Z845⟩,⟨Z1552,(R Z4136 u56 56),Z1552,Z1552⟩,Z2254⟩,⟨⟨(R u7 Z297 7),(R (R Z3180 u58 58) u61 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3922,Z1013,Z1013⟩,Z1730,Z2366⟩,⟨⟨Z500,Z3422,Z500,Z500⟩,⟨Z1196,Z3991,Z1196,Z1196⟩,Z1850,Z2474⟩,⟨⟨(R u6 Z647 6),Z3606,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u96 Z1402 96),Z4058,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u71 Z2002 71),Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2857,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3833,Z897,Z897⟩,⟨Z1573,(R Z4152 u50 50),Z1573,Z1573⟩,Z2271⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3236 u59 59),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3938,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,Z2389⟩,⟨⟨Z533,Z3470,Z533,Z533⟩,⟨Z1237,(R Z4007 u56 56),Z1237,Z1237⟩,Z1890,(R u122 Z2582 122)⟩,⟨⟨Z686,Z3654,Z686,Z686⟩,⟨Z1421,Z4075,Z1421,Z1421⟩,Z2051,Z2712⟩⟩,⟨⟨⟨Z141,(R Z2911 u128 128),Z141,Z141⟩,⟨Z931,Z3879,Z931,Z931⟩,(R (R u96 Z1635 96) u128 128),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3318,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z3957,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1799,Z2413⟩,⟨⟨Z569,Z3512,Z569,Z569⟩,⟨(R u122 Z1315 122),Z4024,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u6 Z1924 6),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3712,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4104,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2124,Z2761⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3904,Z972,Z972⟩,(R u65 Z1673 65),Z2342⟩,⟨⟨Z459,Z3359,Z459,Z459⟩,⟨(R u71 Z1142 71),Z3973,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1829,Z2433⟩,⟨⟨Z610,Z3574,Z610,Z610⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4041 u50 50),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1965 7),(R (R Z2670 u50 50) u56 56)⟩,⟨⟨(R u96 Z781 96),Z3749,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1512,Z4120,Z1512,Z1512⟩,(R (R Z2193 u44 44) u59 59),Z2801⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3803,Z872,Z872⟩,⟨(R Z1559 u32 32),(R Z4140 u50 50),(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2258⟩,⟨⟨(R u71 Z303 71),(R u122 Z3201 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),(R Z3926 u50 50),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1741,Z2371⟩,⟨⟨Z506,Z3428,Z506,Z506⟩,⟨(R u96 Z1204 96),Z3995,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1860,Z2483⟩,⟨⟨(R u6 Z653 6),Z3620,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1407 96),Z4062,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2011,Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2891,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3840,Z905,Z905⟩,⟨Z1579,Z4156,Z1579,Z1579⟩,Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z3943,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1774,Z2394⟩,⟨⟨(R Z551 u44 44),Z3477,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1274,Z4011,Z1274,Z1274⟩,(R Z1901 u69 69),Z2586⟩,⟨⟨(R u7 Z695 7),Z3663,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1439,Z4080,Z1439,Z1439⟩,Z2061,(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z164,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z164,Z164⟩,⟨Z939,Z3883,Z939,Z939⟩,(R (R u96 Z1639 96) u128 128),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z424,Z3323,Z424,Z424⟩,⟨Z1105,Z3961,Z1105,Z1105⟩,Z1805,Z2418⟩,⟨⟨Z577,Z3521,Z577,Z577⟩,⟨Z1327,(R Z4028 u56 56),Z1327,Z1327⟩,(R u70 Z1938 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3718,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1487,Z4108,Z1487,Z1487⟩,(R (R Z2141 u44 44) u58 58),Z2781⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z977,Z3908,Z977,Z977⟩,Z1694,Z2348⟩,⟨⟨Z472,Z3376,Z472,Z472⟩,⟨(R u71 Z1150 71),Z3977,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1833,(R Z2456 u44 44)⟩,⟨⟨Z618,Z3579,Z618,Z618⟩,⟨Z1375,Z4045,Z1375,Z1375⟩,(R u7 Z1973 7),Z2676⟩,⟨⟨(R u1 Z795 1),Z3758,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1518 96),Z4124,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2201,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2846,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3811,Z880,Z880⟩,⟨(R u96 Z1564 96),Z4144,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2262⟩,⟨⟨(R u71 Z311 71),Z3211,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3930,Z1035,Z1035⟩,Z1745,Z2379⟩,⟨⟨Z513,Z3436,Z513,Z513⟩,⟨(R u57 Z1223 57),Z3999,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1875 u5 5),(R Z2487 u128 128)⟩,⟨⟨(R u70 Z668 70),Z3635,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1411,Z4067,Z1411,Z1411⟩,(R Z2035 u56 56),Z2697⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,Z3866,Z916,Z916⟩,⟨(R u96 Z1618 96),Z4160,(R u96 Z1618 96),(R u96 Z1618 96)⟩,(R Z2297 u61 61)⟩,⟨⟨(R u1 Z376 1),(R (R Z3263 u123 123) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z3947,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1780,Z2399⟩,⟨⟨Z555,Z3491,Z555,Z555⟩,⟨Z1283,Z4015,Z1283,Z1283⟩,(R u6 Z1909 6),Z2595⟩,⟨⟨(R u7 Z703 7),Z3670,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1453 u61 61),Z4084,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2072 57),Z2736⟩⟩,⟨⟨⟨Z190,(R u122 (R u121 Z2976 121) 122),Z190,Z190⟩,⟨Z948,Z3890,Z948,Z948⟩,(R u1 Z1649 1),Z2333⟩,⟨⟨Z434,Z3331,Z434,Z434⟩,⟨(R u7 Z1120 7),(R Z3965 u50 50),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1815,Z2422⟩,⟨⟨Z586,Z3560,Z586,Z586⟩,⟨(R Z1344 u59 59),Z4032,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1946 70),(R Z2645 u123 123)⟩,⟨⟨Z752,Z3724,Z752,Z752⟩,⟨Z1499,Z4112,Z1499,Z1499⟩,(R u122 Z2157 122),Z2785⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3094 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z3912,Z996,Z996⟩,(R Z1716 u50 50),Z2357⟩,⟨⟨Z478,Z3384,Z478,Z478⟩,⟨(R u71 Z1156 71),Z3981,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1838,(R Z2460 u44 44)⟩,⟨⟨(R Z627 u69 69),Z3585,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1383,Z4049,Z1383,Z1383⟩,(R u7 Z1978 7),Z2680⟩,⟨⟨(R u1 Z806 1),Z3763,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u96 Z1523 96),(R Z4128 u56 56),(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R (R Z2217 u105 105) u123 123),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2853,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3818,Z892,Z892⟩,⟨(R u96 Z1569 96),(R Z4148 u50 50),(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2267⟩,⟨⟨Z315,Z3231,Z315,Z315⟩,⟨Z1043,Z3934,Z1043,Z1043⟩,Z1751,Z2383⟩,⟨⟨Z522,Z3443,Z522,Z522⟩,⟨(R u57 Z1231 57),Z4003,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z676 70),Z3645,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1415,Z4071,Z1415,Z1415⟩,Z2043,Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2907 u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z3875,Z925,Z925⟩,⟨(R u96 Z1625 96),(R Z4164 u56 56),(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2304⟩,⟨⟨(R u1 Z383 1),Z3276,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),Z3951,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1789,Z2409⟩,⟨⟨Z560,Z3505,Z560,Z560⟩,⟨(R Z1294 u58 58),Z4020,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1918 6),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3696,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1468,Z4088,Z1468,Z1468⟩,(R u57 Z2080 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u122 (R u121 Z2980 121) 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z953,Z3899,Z953,Z953⟩,(R u1 Z1656 1),Z2337⟩,⟨⟨Z443,Z3339,Z443,Z443⟩,⟨(R u7 Z1127 7),Z3969,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1824 u44 44),Z2429⟩,⟨⟨(R Z601 u5 5),Z3568,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1348 u59 59),Z4037,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1951 70),Z2656⟩,⟨⟨(R u96 Z771 96),Z3738,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u96 Z1508 96),(R Z4116 u50 50),(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2181,Z2792⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3173,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3918,Z1001,Z1001⟩,Z1722,Z2361⟩,⟨⟨Z490,Z3390,Z490,Z490⟩,⟨Z1190,Z3985,Z1190,Z1190⟩,Z1846,Z2465⟩,⟨⟨(R u6 Z635 6),Z3595,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,Z4054,Z1390,Z1390⟩,(R u71 Z1994 71),Z2684⟩,⟨⟨(R u65 Z821 65),Z3789,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1546,Z4132,Z1546,Z1546⟩,(R (R Z2222 u105 105) u123 123),Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2838,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3797,Z847,Z847⟩,⟨Z1553,Z4137,Z1553,Z1553⟩,Z2255⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3181 u58 58) u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1017,Z3923,Z1017,Z1017⟩,Z1731,Z2367⟩,⟨⟨Z501,Z3424,Z501,Z501⟩,⟨(R u96 Z1198 96),Z3992,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1851,Z2476⟩,⟨⟨(R u6 Z648 6),Z3610,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1403,(R Z4059 u56 56),Z1403,Z1403⟩,(R u71 Z2003 71),Z2690⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2858,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3835,Z898,Z898⟩,⟨Z1575,Z4153,Z1575,Z1575⟩,Z2272⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z3939,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1768,Z2390⟩,⟨⟨Z539,Z3471,Z539,Z539⟩,⟨Z1269,(R Z4008 u56 56),Z1269,Z1269⟩,Z1892,Z2583⟩,⟨⟨(R u7 Z688 7),Z3656,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1425,Z4076,Z1425,Z1425⟩,Z2054,Z2713⟩⟩,⟨⟨⟨Z161,(R u57 Z2926 57),Z161,Z161⟩,⟨Z933,Z3880,Z933,Z933⟩,(R (R u96 Z1636 96) u128 128),(R Z2324 u105 105)⟩,⟨⟨(R u65 Z405 65),Z3319,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z3958,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,Z2414⟩,⟨⟨Z574,Z3515,Z574,Z574⟩,⟨(R Z1316 u89 89),(R Z4025 u50 50),(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1925 6),Z2627⟩,⟨⟨(R u71 Z727 71),Z3713,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4105,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2135,Z2762⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3070,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z973,Z3905,Z973,Z973⟩,(R u65 Z1679 65),Z2343⟩,⟨⟨Z460,Z3372,Z460,Z460⟩,⟨(R u71 Z1144 71),Z3974,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1830,Z2434⟩,⟨⟨Z612,Z3575,Z612,Z612⟩,⟨(R (R Z1372 u89 89) u123 123),Z4042,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1967 7),(R (R Z2673 u50 50) u56 56)⟩,⟨⟨(R u96 Z784 96),Z3754,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1513,Z4121,Z1513,Z1513⟩,(R (R Z2194 u44 44) u59 59),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3805,Z873,Z873⟩,⟨(R u96 Z1561 96),Z4141,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2259⟩,⟨⟨(R u71 Z308 71),(R u122 Z3202 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3927,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1742,Z2376⟩,⟨⟨Z507,Z3432,Z507,Z507⟩,⟨(R u96 Z1207 96),Z3996,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1866,(R Z2484 u128 128)⟩,⟨⟨(R u70 Z661 70),Z3627,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 Z1408 96),Z4063,(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2016,Z2694⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2892,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3841,Z907,Z907⟩,⟨Z1586,Z4157,Z1586,Z1586⟩,Z2280⟩,⟨⟨Z368,(R (R (R Z3260 u123 123) u125 125) u128 128),Z368,Z368⟩,⟨(R u6 Z1067 6),Z3944,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1775,Z2395⟩,⟨⟨(R Z552 u44 44),Z3485,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1275,Z4012,Z1275,Z1275⟩,(R Z1902 u69 69),(R u122 Z2587 122)⟩,⟨⟨(R u7 Z697 7),Z3665,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1440,Z4081,Z1440,Z1440⟩,Z2062,(R Z2724 u61 61)⟩⟩,⟨⟨⟨Z187,(R u122 (R u121 Z2973 121) 122),Z187,Z187⟩,⟨Z942,Z3884,Z942,Z942⟩,Z1640,Z2329⟩,⟨⟨Z425,Z3325,Z425,Z425⟩,⟨Z1110,Z3962,Z1110,Z1110⟩,Z1809,Z2419⟩,⟨⟨Z578,Z3522,Z578,Z578⟩,⟨Z1328,Z4029,Z1328,Z1328⟩,(R u70 Z1940 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z735,Z3719,Z735,Z735⟩,⟨Z1488,(R Z4109 u56 56),Z1488,Z1488⟩,(R Z2142 u58 58),Z2782⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,Z3909,Z978,Z978⟩,Z1695,Z2351⟩,⟨⟨Z473,Z3378,Z473,Z473⟩,⟨(R u71 Z1152 71),Z3978,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1834,(R Z2457 u44 44)⟩,⟨⟨Z619,Z3581,Z619,Z619⟩,⟨Z1377,Z4046,Z1377,Z1377⟩,(R u7 Z1974 7),Z2677⟩,⟨⟨(R u1 Z798 1),Z3759,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1519 96),(R Z4125 u50 50),(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2203,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3813,Z882,Z882⟩,⟨(R u96 Z1565 96),Z4145,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2264⟩,⟨⟨(R u71 Z312 71),Z3219,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,(R Z3931 u56 56),Z1037,Z1037⟩,Z1746,Z2380⟩,⟨⟨Z516,Z3437,Z516,Z516⟩,⟨(R u57 Z1225 57),Z4000,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z670 70),Z3641,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 Z1412 96),Z4068,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2038,Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z3868,Z919,Z919⟩,⟨(R u96 Z1619 96),Z4161,(R u96 Z1619 96),(R u96 Z1619 96)⟩,(R Z2299 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3265,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z3948,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2401⟩,⟨⟨Z557,Z3495,Z557,Z557⟩,⟨(R Z1291 u58 58),Z4016,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1912 6),Z2597⟩,⟨⟨(R u7 Z704 7),Z3675,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1454 u61 61),Z4085,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2074 57),Z2742⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 (R u121 Z2977 121) 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z949,Z3895,Z949,Z949⟩,(R u1 Z1650 1),Z2334⟩,⟨⟨Z437,Z3333,Z437,Z437⟩,⟨(R u7 Z1122 7),(R Z3966 u50 50),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1820 u44 44),Z2424⟩,⟨⟨Z590,Z3563,Z590,Z590⟩,⟨(R Z1345 u59 59),Z4033,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1947 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z760 u32 32),Z3733,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1500,Z4113,Z1500,Z1500⟩,(R u122 Z2160 122),Z2786⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3103 u123 123) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3915,Z998,Z998⟩,(R Z1718 u50 50),Z2358⟩,⟨⟨Z480,Z3385,Z480,Z480⟩,⟨Z1158,Z3982,Z1158,Z1158⟩,Z1839,(R Z2461 u44 44)⟩,⟨⟨(R Z628 u69 69),Z3589,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1384,Z4051,Z1384,Z1384⟩,(R u71 Z1988 71),Z2681⟩,⟨⟨(R u1 Z809 1),Z3784,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1532,Z4129,Z1532,Z1532⟩,(R (R Z2219 u105 105) u123 123),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3823,Z894,Z894⟩,⟨(R u96 Z1570 96),(R (R Z4149 u50 50) u56 56),(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2268⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3232 u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3935,Z1045,Z1045⟩,Z1752,Z2385⟩,⟨⟨Z526,Z3445,Z526,Z526⟩,⟨(R u57 Z1232 57),Z4004,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z677 70),Z3651,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1418 96),Z4072,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2045,Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z3876,Z926,Z926⟩,⟨(R u96 Z1627 96),Z4165,(R u96 Z1627 96),(R u96 Z1627 96)⟩,Z2306⟩,⟨⟨(R u1 Z385 1),(R (R Z3286 u32 32) u56 56),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1093 70),Z3952,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1794,Z2410⟩,⟨⟨Z564,Z3508,Z564,Z564⟩,⟨(R Z1295 u58 58),Z4021,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1920 6),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3707,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4089,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2081 57),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u122 (R u121 Z2981 121) 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z955,Z3900,Z955,Z955⟩,(R u1 Z1659 1),Z2339⟩,⟨⟨Z448,Z3341,Z448,Z448⟩,⟨(R u7 Z1129 7),Z3970,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1826,Z2430⟩,⟨⟨(R Z602 u5 5),Z3569,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1356,Z4038,Z1356,Z1356⟩,Z1952,Z2657⟩,⟨⟨Z772,Z3739,Z772,Z772⟩,⟨(R u96 Z1509 96),Z4117,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2183,Z2793⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3174,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3919,Z1002,Z1002⟩,Z1724,Z2362⟩,⟨⟨Z493,Z3412,Z493,Z493⟩,⟨(R u96 Z1191 96),Z3986,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1847,Z2468⟩,⟨⟨(R u6 Z638 6),Z3596,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1391,Z4055,Z1391,Z1391⟩,(R u71 Z1997 71),Z2685⟩,⟨⟨(R u65 Z824 65),Z3791,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1547,(R Z4133 u50 50),Z1547,Z1547⟩,Z2250,Z2834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3799,Z856,Z856⟩,⟨(R Z1555 u32 32),Z4138,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2256⟩,⟨⟨(R u71 Z301 71),(R (R Z3183 u58 58) u61 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z3924,Z1019,Z1019⟩,Z1733,Z2368⟩,⟨⟨Z503,Z3425,Z503,Z503⟩,⟨(R u96 Z1200 96),Z3993,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1852,Z2479⟩,⟨⟨(R u6 Z650 6),Z3611,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1404,Z4060,Z1404,Z1404⟩,(R u71 Z2004 71),Z2691⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2888,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3837,Z902,Z902⟩,⟨Z1576,(R Z4154 u56 56),Z1576,Z1576⟩,Z2273⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3257,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z3940,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1769,Z2392⟩,⟨⟨(R Z549 u44 44),Z3472,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1270,Z4009,Z1270,Z1270⟩,Z1895,(R u122 Z2584 122)⟩,⟨⟨(R u7 Z691 7),Z3658,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1428,Z4078,Z1428,Z1428⟩,Z2059,Z2719⟩⟩,⟨⟨⟨Z162,(R u57 Z2927 57),Z162,Z162⟩,⟨Z935,Z3881,Z935,Z935⟩,(R (R u96 Z1637 96) u128 128),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3320,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1102 70),Z3959,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1802,Z2415⟩,⟨⟨Z575,Z3517,Z575,Z575⟩,⟨Z1322,Z4026,Z1322,Z1322⟩,Z1926,Z2630⟩,⟨⟨(R u71 Z729 71),Z3715,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1481,(R Z4106 u50 50),Z1481,Z1481⟩,(R (R Z2138 u44 44) u58 58),(R (R Z2776 u50 50) u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z975,Z3906,Z975,Z975⟩,(R (R Z1687 u105 105) u113 113),Z2345⟩,⟨⟨Z463,Z3373,Z463,Z463⟩,⟨(R u71 Z1146 71),Z3975,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1831,Z2435⟩,⟨⟨Z613,Z3577,Z613,Z613⟩,⟨(R Z1373 u123 123),Z4043,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1968 7),Z2674⟩,⟨⟨Z787,Z3756,Z787,Z787⟩,⟨Z1514,Z4122,Z1514,Z1514⟩,(R (R Z2195 u44 44) u59 59),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2844,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3806,Z875,Z875⟩,⟨(R u96 Z1562 96),Z4142,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2260⟩,⟨⟨(R u71 Z309 71),Z3204,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3928,Z1032,Z1032⟩,Z1743,Z2377⟩,⟨⟨Z510,Z3433,Z510,Z510⟩,⟨Z1212,Z3997,Z1212,Z1212⟩,Z1869,(R Z2485 u128 128)⟩,⟨⟨(R u70 Z664 70),Z3632,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1409,Z4065,Z1409,Z1409⟩,Z2022,Z2695⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2895,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z3854,Z909,Z909⟩,⟨(R u96 Z1615 96),(R Z4158 u56 56),(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2283⟩,⟨⟨(R u1 Z370 1),(R (R Z3261 u125 125) u128 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z3945,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1777,Z2396⟩,⟨⟨(R Z553 u44 44),Z3486,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1280,Z4013,Z1280,Z1280⟩,(R Z1904 u69 69),(R Z2590 u113 113)⟩,⟨⟨(R u7 Z700 7),Z3666,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1450 u61 61),Z4082,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2067 57),(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z188,(R u122 (R u121 Z2974 121) 122),Z188,Z188⟩,⟨Z945,Z3885,Z945,Z945⟩,(R u1 Z1644 1),Z2330⟩,⟨⟨Z431,Z3327,Z431,Z431⟩,⟨(R u7 Z1116 7),Z3963,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1811,Z2420⟩,⟨⟨Z579,Z3524,Z579,Z579⟩,⟨Z1330,Z4030,Z1330,Z1330⟩,(R u70 Z1941 70),(R Z2643 u113 113)⟩,⟨⟨Z739,Z3721,Z739,Z739⟩,⟨Z1490,Z4110,Z1490,Z1490⟩,(R (R Z2143 u44 44) u58 58),Z2783⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3092 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,Z3910,Z986,Z986⟩,Z1698,Z2353⟩,⟨⟨Z474,Z3380,Z474,Z474⟩,⟨(R u71 Z1153 71),Z3979,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1835,(R Z2458 u44 44)⟩,⟨⟨Z622,Z3582,Z622,Z622⟩,⟨Z1378,Z4047,Z1378,Z1378⟩,(R u7 Z1976 7),Z2678⟩,⟨⟨(R u1 Z802 1),Z3760,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u96 Z1520 96),Z4126,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2205,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3816,Z884,Z884⟩,⟨(R u96 Z1566 96),Z4146,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2265⟩,⟨⟨(R u71 Z313 71),Z3220,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,(R Z3932 u56 56),Z1039,Z1039⟩,Z1748,Z2381⟩,⟨⟨Z519,Z3439,Z519,Z519⟩,⟨(R u57 Z1226 57),(R Z4001 u50 50),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z673 70),Z3642,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 Z1413 96),Z4069,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2040,Z2701⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2904,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3873,Z921,Z921⟩,⟨(R u96 Z1621 96),(R Z4162 u56 56),(R u96 Z1621 96),(R u96 Z1621 96)⟩,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3267,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3949,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1784,Z2404⟩,⟨⟨Z558,Z3498,Z558,Z558⟩,⟨(R Z1292 u58 58),Z4017,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1914 6),Z2600⟩,⟨⟨(R u7 Z706 7),Z3689,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1457,(R Z4086 u56 56),Z1457,Z1457⟩,(R u57 Z2076 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 (R u121 Z2978 121) 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z3896,Z950,Z950⟩,(R u1 Z1653 1),Z2335⟩,⟨⟨Z440,Z3335,Z440,Z440⟩,⟨(R u7 Z1124 7),Z3967,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1821 u44 44),Z2425⟩,⟨⟨Z596,Z3564,Z596,Z596⟩,⟨(R Z1346 u59 59),Z4034,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨(R Z763 u32 32),Z3735,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R Z1502 u32 32),Z4114,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R Z2165 u105 105),Z2790⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3158,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3916,Z999,Z999⟩,Z1720,Z2359⟩,⟨⟨Z481,Z3386,Z481,Z481⟩,⟨Z1163,Z3983,Z1163,Z1163⟩,Z1841,Z2462⟩,⟨⟨(R Z630 u69 69),Z3591,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1385,Z4052,Z1385,Z1385⟩,(R u71 Z1991 71),Z2682⟩,⟨⟨(R u1 Z811 1),Z3786,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1534,Z4130,Z1534,Z1534⟩,(R (R Z2220 u105 105) u123 123),Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2855,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z3824,Z895,Z895⟩,⟨Z1571,(R Z4150 u50 50),Z1571,Z1571⟩,Z2269⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3233 u59 59) u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3936,Z1048,Z1048⟩,Z1754,Z2387⟩,⟨⟨Z527,Z3446,Z527,Z527⟩,⟨(R u57 Z1234 57),Z4005,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,(R u122 Z2578 122)⟩,⟨⟨(R u70 Z679 70),Z3652,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1419 96),(R Z4073 u56 56),(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2048,Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2909 u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3877,Z928,Z928⟩,⟨(R u96 Z1630 96),Z4166,(R u96 Z1630 96),(R u96 Z1630 96)⟩,Z2311⟩,⟨⟨(R u1 Z386 1),(R (R Z3289 u32 32) u56 56),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z3955,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1795,Z2411⟩,⟨⟨Z566,Z3509,Z566,Z566⟩,⟨Z1312,Z4022,Z1312,Z1312⟩,(R u6 Z1921 6),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3708,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4102,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2083 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u122 (R u121 Z2982 121) 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z959,Z3902,Z959,Z959⟩,Z1661,Z2340⟩,⟨⟨Z450,Z3352,Z450,Z450⟩,⟨(R u7 Z1130 7),(R Z3971 u56 56),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1827,Z2431⟩,⟨⟨Z607,Z3570,Z607,Z607⟩,⟨Z1365,Z4039,Z1365,Z1365⟩,Z1958,Z2667⟩,⟨⟨(R u96 Z775 96),Z3743,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1510 96),Z4118,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2185,Z2794⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3178,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z3920,Z1003,Z1003⟩,Z1725,Z2363⟩,⟨⟨Z495,Z3415,Z495,Z495⟩,⟨Z1193,Z3987,Z1193,Z1193⟩,Z1848,Z2470⟩,⟨⟨(R u6 Z641 6),Z3599,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1395,(R Z4056 u50 50),Z1395,Z1395⟩,(R u71 Z1999 71),Z2686⟩,⟨⟨(R u65 Z830 65),Z3792,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1549,Z4134,Z1549,Z1549⟩,Z2251,Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z868 u50 50),Z3801,(R Z868 u50 50),(R Z868 u50 50)⟩,⟨(R Z1558 u32 32),Z4139,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2257⟩,⟨⟨(R u71 Z302 71),(R Z3184 u58 58),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,(R Z3925 u50 50),Z1022,Z1022⟩,Z1736,Z2369⟩,⟨⟨Z504,Z3427,Z504,Z504⟩,⟨Z1202,Z3994,Z1202,Z1202⟩,Z1855,(R Z2482 u128 128)⟩,⟨⟨(R u6 Z651 6),Z3613,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u96 Z1406 96),Z4061,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2005,Z2692⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2889,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,Z3839,Z903,Z903⟩,⟨Z1578,Z4155,Z1578,Z1578⟩,Z2275⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3942,Z1057,Z1057⟩,Z1773,Z2393⟩,⟨⟨(R Z550 u44 44),Z3473,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1272,Z4010,Z1272,Z1272⟩,(R Z1900 u69 69),(R u122 Z2585 122)⟩,⟨⟨(R u7 Z694 7),Z3661,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1433,Z4079,Z1433,Z1433⟩,Z2060,(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z163,(R u57 Z2928 57),Z163,Z163⟩,⟨Z937,Z3882,Z937,Z937⟩,(R (R u96 Z1638 96) u128 128),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z421,Z3321,Z421,Z421⟩,⟨(R u70 Z1103 70),Z3960,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1803,Z2416⟩,⟨⟨Z576,Z3519,Z576,Z576⟩,⟨Z1325,Z4027,Z1325,Z1325⟩,(R u70 Z1935 70),Z2639⟩,⟨⟨(R u71 Z730 71),Z3716,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1486,Z4107,Z1486,Z1486⟩,(R (R Z2140 u44 44) u58 58),Z2780⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3074 u58 58) u59 59) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z976,Z3907,Z976,Z976⟩,Z1693,Z2346⟩,⟨⟨Z469,Z3375,Z469,Z469⟩,⟨(R u71 Z1148 71),Z3976,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1832,Z2438⟩,⟨⟨Z616,Z3578,Z616,Z616⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4044 u56 56),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1971 7),Z2675⟩,⟨⟨Z792,Z3757,Z792,Z792⟩,⟨Z1516,Z4123,Z1516,Z1516⟩,(R Z2196 u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3810,Z878,Z878⟩,⟨(R u96 Z1563 96),(R Z4143 u56 56),(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2261⟩,⟨⟨(R u71 Z310 71),(R (R Z3208 u125 125) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3929,Z1034,Z1034⟩,Z1744,Z2378⟩,⟨⟨Z512,Z3434,Z512,Z512⟩,⟨(R u57 Z1220 57),Z3998,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1874 u5 5),(R Z2486 u128 128)⟩,⟨⟨(R u70 Z667 70),Z3633,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1410,Z4066,Z1410,Z1410⟩,(R Z2034 u56 56),Z2696⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2897,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z3861,Z913,Z913⟩,⟨(R u96 Z1616 96),Z4159,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2287⟩,⟨⟨(R u1 Z373 1),(R (R Z3262 u123 123) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z3946,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,Z2398⟩,⟨⟨Z554,Z3488,Z554,Z554⟩,⟨Z1281,Z4014,Z1281,Z1281⟩,Z1905,Z2594⟩,⟨⟨(R u7 Z701 7),Z3668,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1451 u61 61),(R Z4083 u50 50),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2070 57),Z2729⟩⟩,⟨⟨⟨Z189,(R u122 (R u121 Z2975 121) 122),Z189,Z189⟩,⟨Z947,Z3888,Z947,Z947⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨Z433,Z3328,Z433,Z433⟩,⟨(R u7 Z1118 7),Z3964,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,Z2421⟩,⟨⟨Z580,Z3550,Z580,Z580⟩,⟨Z1334,Z4031,Z1334,Z1334⟩,(R u70 Z1944 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z746,Z3722,Z746,Z746⟩,⟨Z1491,Z4111,Z1491,Z1491⟩,(R u122 Z2155 122),Z2784⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3093 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3911,Z992,Z992⟩,Z1704,Z2356⟩,⟨⟨Z477,Z3382,Z477,Z477⟩,⟨(R u71 Z1155 71),Z3980,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1837,Z2459⟩,⟨⟨Z625,Z3583,Z625,Z625⟩,⟨Z1379,Z4048,Z1379,Z1379⟩,(R u7 Z1977 7),Z2679⟩,⟨⟨(R u1 Z804 1),Z3762,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u96 Z1522 96),Z4127,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2214,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3817,Z886,Z886⟩,⟨(R u96 Z1567 96),(R Z4147 u50 50),(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2266⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3221,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3933,Z1041,Z1041⟩,Z1749,Z2382⟩,⟨⟨Z521,Z3441,Z521,Z521⟩,⟨(R u57 Z1229 57),(R Z4002 u50 50),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z674 70),Z3644,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 Z1414 96),(R Z4070 u50 50),(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2042,Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2906 u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z923,Z3874,Z923,Z923⟩,⟨(R u96 Z1624 96),(R Z4163 u56 56),(R u96 Z1624 96),(R u96 Z1624 96)⟩,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z382 1),Z3270,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z3950,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1786,Z2406⟩,⟨⟨Z559,Z3501,Z559,Z559⟩,⟨(R Z1293 u58 58),Z4018,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1915 6),Z2604⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1462,Z4087,Z1462,Z1462⟩,(R u57 Z2078 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 (R u121 Z2979 121) 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3898,Z951,Z951⟩,(R u1 Z1655 1),Z2336⟩,⟨⟨Z442,Z3337,Z442,Z442⟩,⟨(R u7 Z1126 7),Z3968,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1823 u44 44),Z2427⟩,⟨⟨Z599,Z3566,Z599,Z599⟩,⟨(R Z1347 u59 59),Z4036,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1950 70),Z2655⟩,⟨⟨Z769,Z3737,Z769,Z769⟩,⟨(R Z1505 u32 32),Z4115,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2170,Z2791⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3172,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3917,Z1000,Z1000⟩,Z1721,Z2360⟩,⟨⟨Z484,Z3388,Z484,Z484⟩,⟨(R (R Z1187 u32 32) u56 56),Z3984,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1842,Z2463⟩,⟨⟨Z633,Z3593,Z633,Z633⟩,⟨Z1389,Z4053,Z1389,Z1389⟩,(R u71 Z1993 71),Z2683⟩,⟨⟨Z814,Z3787,Z814,Z814⟩,⟨Z1545,Z4131,Z1545,Z1545⟩,(R Z2221 u123 123),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2856,Z35,Z35⟩,⟨Z896,Z3830,Z896,Z896⟩,⟨Z1572,(R Z4151 u50 50),Z1572,Z1572⟩,Z2270⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3234 u59 59) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3937,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,Z2388⟩,⟨⟨Z530,Z3469,Z530,Z530⟩,⟨(R u57 Z1235 57),Z4006,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,(R u122 Z2581 122)⟩,⟨⟨Z682,Z3653,Z682,Z682⟩,⟨(R u96 Z1420 96),Z4074,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2049,Z2710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2910 u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z929,Z3878,Z929,Z929⟩,⟨(R u96 Z1634 96),Z4167,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2317⟩,⟨⟨(R u65 Z396 65),Z3317,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z3956,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1798,Z2412⟩,⟨⟨Z568,Z3510,Z568,Z568⟩,⟨(R u122 Z1314 122),Z4023,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u6 Z1923 6),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3710,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1478 u125 125),Z4103,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2117,Z2753⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 Z2998 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z967,Z3903,Z967,Z967⟩,(R u65 Z1670 65),Z2341⟩,⟨⟨Z451,Z3353,Z451,Z451⟩,⟨(R u71 Z1139 71),(R Z3972 u56 56),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1828,Z2432⟩,⟨⟨Z609,Z3572,Z609,Z609⟩,⟨(R (R Z1370 u89 89) u123 123),Z4040,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1962 7),(R (R Z2668 u50 50) u56 56)⟩,⟨⟨(R u96 Z777 96),Z3746,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1511 96),(R Z4119 u56 56),(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R (R Z2191 u44 44) u59 59),Z2800⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3179 u58 58) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3921,Z1004,Z1004⟩,Z1727,Z2365⟩,⟨⟨Z496,Z3417,Z496,Z496⟩,⟨(R u96 Z1194 96),Z3988,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1849,Z2472⟩,⟨⟨(R u6 Z642 6),Z3602,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1400 u32 32),Z4057,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u71 Z2000 71),Z2687⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3793,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1550,Z4135,Z1550,Z1550⟩,Z2253,Z2836⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
