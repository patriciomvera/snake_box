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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773485263) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 3539307) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 16711885015)) (node (node (lf 647185) (lf 70927023595583) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 1966213) (lf 92919941079177) (lf 92919941079177)) (lf 12416589985) (lf 139103322218701)) (node (node (lf 30238650343447) (lf 3408153) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 16643981329) (lf 4228243495) (lf 4228243495)) (lf 1044953874094915720) (lf 8302034753247350751392)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835947542) (lf 138550948364346) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 1925227))) (node (node (node (lf 1335443) (lf 132507057856689) (lf 1335443) (lf 1335443)) (node (lf 3557138469) (lf 3391869) (lf 3557138469) (lf 3557138469)) (lf 12685107357) (lf 51133398278171)) (node (node (lf 927837191354318982) (lf 70927023808609) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747504683) (lf 12214255623) (lf 32438747504683) (lf 32438747504683)) (lf 13624713411) (lf 52232909938767)) (node (node (lf 118208171532435) (lf 3391779) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 16107372568) (lf 97318524526761) (lf 97318524526761)) (lf 129206509461699) (lf 7047241765)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (node (lf 31339772715033) (lf 136353804124246) (lf 31339772715033) (lf 31339772715033)) (lf 5704933395) (lf 131407411765419))) (node (node (node (lf 581639) (lf 2072789) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 3309953) (lf 30239724199971) (lf 30239724199971)) (lf 69823216705583) (lf 1810525)) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 1966087) (lf 129205167055019) (lf 129205167055019)) (lf 56630151012419) (lf 140202833862815)) (node (node (lf 10330428900450345582600) (lf 3244331) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3691405347) (lf 139649252048936) (lf 3691405347) (lf 3691405347)) (lf 7315628109) (lf 57731273252903)) (node (node (lf 4228112411) (lf 3473751) (lf 4228112411) (lf 4228112411)) (node (lf 101717107875993) (lf 128658296356966) (lf 101717107875993) (lf 101717107875993)) (lf 1531274456545656852) (lf 132507057873101))) (node (node (node (lf 368669) (lf 70926889492573) (lf 368669) (lf 368669)) (node (lf 127005875364007) (lf 12214902838) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309471) (lf 68725718556701)) (node (node (lf 83417800140907063963435012) (lf 3162383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 12482723857) (lf 11611234469) (lf 11611234469)) (lf 15637995717) (lf 53332690051105)) (node (node (lf 32437673631771) (lf 3506487) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608667668) (lf 119858981978166) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 1908841)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 122610110881991) (lf 69826438324271)))) (node (node (node (node (lf 286727) (lf 9372026984762366017742) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 3482023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 136904298930389)) (node (node (lf 647199) (lf 1720445434923302974) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 16912523388) (lf 128104447402121) (lf 128104447402121)) (lf 104466222547104) (lf 9298167940976811344028)) (node (node (lf 47832446984211) (lf 3522841) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 17046683665) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 1013430876934635680)) (node (node (lf 981886983818403986) (lf 3227973) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (lf 14027448525) (lf 59930565173323))) (node (node (node (lf 1089541) (lf 1085498367919587504) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 3506557) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 12765570287955624935450)) (node (node (lf 401425) (lf 1729453183732744288) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 14227767303) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 69825364451359)) (node (node (lf 7895918115861830975622) (lf 3195173) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 98967321215016) (lf 132503030849705) (lf 132503030849705)) (lf 1053955576194228418) (lf 7315726373)) (node (node (lf 10805813397) (lf 3162451) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 126458467762266) (lf 66524279119913) (lf 66524279119913)) (lf 6107586627) (lf 129758144315562))) (node (node (node (lf 1630343) (lf 2039929) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 1106053) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11732412989545260630046) (lf 53332555816989)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 16912449543) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12027736546106338197510) (lf 140202699612367)) (node (node (lf 88520954929289) (lf 3178801) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (lf 15906480331) (lf 13208364209916567142438)) (node (node (lf 6375858207) (lf 3391835) (lf 6375858207) (lf 6375858207)) (node (lf 12416622745) (lf 139653412798566) (lf 12416622745) (lf 12416622745)) (lf 14832804037) (lf 139104396091597))) (node (node (node (lf 1286289) (lf 1711438235534458972) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 14228168788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 123709890978005)) (node (node (lf 99516339626131) (lf 3293455) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 14362001425) (lf 12685025453) (lf 12685025453)) (lf 14027382921) (lf 106390194929471084095471648)) (node (node (lf 50031738740763) (lf 3277113) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058197) (lf 16107618358) (lf 12685058197) (lf 12685058197)) (lf 6375989319) (lf 8121032745)) (node (node (lf 10625473221738958618640) (lf 3506533) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638576050203) (lf 122060287959238) (lf 132507192090855)))) (node (node (node (node (lf 548899) (lf 9372026984762097385646) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 3473779) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860061) (lf 136903762026649)) (node (node (lf 1433745) (lf 17114710238) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 1187847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4765294659) (lf 1826911)) (node (node (lf 84023517546408279781031942) (lf 3277083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 100065759117336) (lf 12819226795) (lf 12819226795)) (lf 12175328513094859710530) (lf 811043)) (node (node (lf 4093878299) (lf 3227975) (lf 4093878299) (lf 4093878299)) (node (lf 104465954168982) (lf 136353669906516) (lf 104465954168982) (lf 104465954168982)) (lf 15101206733) (lf 61030076801067))) (node (node (node (lf 565253) (lf 1085497268139327664) (lf 565253) (lf 565253)) (node (lf 810742502000967812) (lf 3408255) (lf 810742502000967812) (lf 810742502000967812)) (lf 16980091061) (lf 122610379350171)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 10994736881380318609451) (lf 14630469639) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11953868503918561476612) (lf 123710025195735)) (node (node (lf 18143619768341) (lf 3260711) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686381) (lf 117659019165736) (lf 16174686381) (lf 16174686381)) (lf 5167996997) (lf 1603340847951921188)) (node (node (lf 14832345237) (lf 3391829) (lf 14832345237) (lf 14832345237)) (node (lf 11511308765289750265880) (lf 138553095848026) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 51132995625029) (lf 7315742797))) (node (node (node (lf 11342651529) (lf 8590925880) (lf 11342651529) (lf 11342651529)) (node (lf 100616656707747) (lf 1187973) (lf 100616656707747) (lf 100616656707747)) (lf 12819325087) (lf 68725718605901)) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 10200743953) (lf 7315234859) (lf 7315234859)) (lf 14430101703) (lf 9371954918371161194702)) (node (node (lf 119307817394325) (lf 3424565) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538930286629) (lf 128654940913716) (lf 33538930286629) (lf 33538930286629)) (lf 14832738501) (lf 128108608413863)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (node (lf 16711622825) (lf 139653681234026) (lf 16711622825) (lf 16711622825)) (lf 1761367) (lf 1080994218401956012))) (node (node (node (lf 1417349) (lf 16980484317) (lf 1417349) (lf 1417349)) (node (lf 57727649128487) (lf 14630821978) (lf 57727649128487) (lf 57727649128487)) (lf 12819341489) (lf 121510733455565)) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906349229) (lf 15033171985) (lf 15906349229) (lf 15906349229)) (lf 15638077637) (lf 123710025212113)) (node (node (lf 102815008792731) (lf 3473723) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772796951) (lf 116560715481146) (lf 31339772796951) (lf 31339772796951)) (lf 14027448519) (lf 16712016103)) (node (node (lf 10805829785) (lf 3424615) (lf 10805829785) (lf 10805829785)) (lf 11584834534455803985946) (lf 122060220711062) (lf 140203907735783)))) (node (node (node (node (lf 1597573) (lf 132507192107185) (lf 1597573) (lf 1597573)) (node (lf 3557072931) (lf 3449251) (lf 3557072931) (lf 3557072931)) (lf 11658900734477227884572) (lf 16711884953)) (node (node (lf 1695879) (lf 140203706269886) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 11274616839) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033746499) (lf 69825498701911)) (node (node (lf 100615985504407) (lf 3178785) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 119856968712216) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 4093878293) (lf 3244363) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (lf 8855446076609906966672) (lf 13355929156955920744490))) (node (node (node (lf 1613957) (lf 203416228479026) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 3539327) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 15435874311) (lf 129204227498147) (lf 129204227498147)) (lf 14295867589) (lf 123710025162959)) (node (node (lf 10330320810210796666888) (lf 3457321) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959857203) (lf 128654135607336) (lf 3959857203) (lf 3959857203)) (lf 6241787981) (lf 1892455)) (node (node (lf 2214846487) (lf 3539285) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297269) (lf 16107962464) (lf 136901614297269) (lf 136901614297269)) (lf 1531274456545771588) (lf 8389501005))) (node (node (node (lf 630801) (lf 16712016057) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 11275378728) (lf 127005875314855) (lf 127005875314855)) (lf 17114325175) (lf 53332555767837)) (node (node (lf 29139004497941) (lf 3244301) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 12080021521) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 9371954918370892693662)) (node (node (lf 7969822186296669536392) (lf 3359031) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608782372) (lf 139650057355316) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 12819095703) (lf 3408225) (lf 12819095703) (lf 12819095703)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (lf 1540282755446358038) (lf 69826438324327))) (node (node (node (lf 1679533) (lf 139104060407996) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 15436128358) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12819243169) (lf 139103053766813)) (node (node (lf 7822230220957885309060) (lf 3227927) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449485359) (lf 15704342545) (lf 7449485359) (lf 7449485359)) (lf 15638077577) (lf 123709890961617)) (node (node (lf 120409073885339) (lf 3277117) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307680279) (lf 126456320278586) (lf 34638307680279) (lf 34638307680279)) (lf 14966972619) (lf 136905372803241)) (node (node (lf 15100813469) (lf 3359083) (lf 15100813469) (lf 15100813469)) (lf 103916399583387) (lf 119311441764505) (lf 140203907735727))))) (node (node (node (node (node (lf 286725) (lf 140203773485231) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 3342701) (lf 6644080675) (lf 6644080675)) (lf 103366643761306) (lf 14564384921)) (node (node (lf 253959) (lf 69826438225983) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 16643981317) (lf 128104447402149) (lf 128104447402149)) (lf 855787295642878112) (lf 139103322218653)) (node (node (lf 47830836387863) (lf 3424537) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468967) (lf 16644186232) (lf 7449468967) (lf 7449468967)) (lf 1044953874766020744) (lf 1013431976714764448)) (node (node (lf 837756402579759250) (lf 3547567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437233557518980268054) (lf 139650460008506) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 61030211084387))) (node (node (node (lf 1597587) (lf 132507057660081) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 3416479) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091067) (lf 52232909905995)) (node (node (lf 1187857) (lf 70926889590881) (lf 1187857) (lf 1187857)) (node (lf 32438613270563) (lf 12214919222) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 69825364451415)) (node (node (lf 118209782145171) (lf 3424547) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702701) (lf 136349643374616) (lf 11879702701) (lf 11879702701)) (lf 129207314800843) (lf 7315677253)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136297) (lf 138552827412566) (lf 66524279136297) (lf 66524279136297)) (lf 6107619411) (lf 130857723322570))) (node (node (node (lf 1122439) (lf 2072757) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 57349) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705567) (lf 53332555817045)) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 1966215) (lf 129205167022243) (lf 129205167022243)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 88520954929301) (lf 3260715) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405331) (lf 100067638165556) (lf 3691405331) (lf 3691405331)) (lf 14027432139) (lf 13208364209916567371846)) (node (node (lf 6375596059) (lf 3490135) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297257) (lf 16108011622) (lf 136901614297257) (lf 136901614297257)) (lf 14832836821) (lf 132507057873069))) (node (node (node (lf 630813) (lf 70926889492541) (lf 630813) (lf 630813)) (node (lf 6715398561535624495238) (lf 12482723845) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866551) (lf 105180088500219139439820828)) (node (node (lf 83418980732527781374738436) (lf 3211535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992683) (lf 12483436602) (lf 12684992683) (lf 12684992683)) (lf 13356277897) (lf 12987084341976450695248)) (node (node (lf 50029859676187) (lf 3522871) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685090997) (lf 123157516910646) (lf 12685090997) (lf 12685090997)) (lf 5302214727) (lf 8121032807)) (node (node (lf 53328528793629) (lf 3391845) (lf 53328528793629) (lf 53328528793629)) (lf 33539064422427) (lf 122610110881943) (lf 69826438291535)))) (node (node (node (node (lf 548871) (lf 9372026984762366017710) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 3359091) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 123709622493337)) (node (node (lf 647215) (lf 14093889002892771967038) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 17046683653) (lf 128105521160357) (lf 128105521160357)) (lf 104465954111648) (lf 9298167940976811278492)) (node (node (lf 47832447049751) (lf 3162395) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 17046839422) (lf 12819243183) (lf 12819243183)) (lf 58829979639883) (lf 843875)) (node (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 126458065109076) (lf 101717107859607) (lf 101717107859607)) (lf 15101206735) (lf 59930565173291))) (node (node (node (lf 73733) (lf 8892402629997261095088) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 3539325) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021037) (lf 12765561280206010400794)) (node (node (lf 663569) (lf 3162371) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 14228185172) (lf 58827831861283) (lf 58827831861283)) (lf 5167947843) (lf 69825364418639)) (node (node (lf 7896026205551489900678) (lf 3162407) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16174686383) (lf 100066832859176) (lf 16174686383) (lf 16174686383)) (lf 1053962173398221003) (lf 7046996005)) (node (node (lf 12684894365) (lf 3227987) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119897) (lf 128657491050586) (lf 66524279119897) (lf 66524279119897)) (lf 6107586579) (lf 130857655943338))) (node (node (node (lf 1122313) (lf 70926621024313) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 139269) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 11732696719070564040734) (lf 51133398294605)) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 16912539772) (lf 1417261) (lf 1417261)) (lf 13893165251) (lf 140202699612319)) (node (node (lf 101715631349911) (lf 3211569) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538930286643) (lf 119858847760436) (lf 33538930286643) (lf 33538930286643)) (lf 14027432133) (lf 13208364209366475784230)) (node (node (lf 10805829787) (lf 3440987) (lf 10805829787) (lf 10805829787)) (node (lf 16711622837) (lf 16108044394) (lf 16711622837) (lf 16711622837)) (lf 121510330671253) (lf 139104396091565))) (node (node (node (lf 1417361) (lf 1711438235534458940) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 14362001413) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 123709890977997)) (node (node (lf 117108525670547) (lf 3326223) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 14362484822) (lf 15906250925) (lf 15906250925)) (lf 15638143175) (lf 12987084341976450596896)) (node (node (lf 50031738707987) (lf 3359035) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148056213) (lf 136351656640566) (lf 12148056213) (lf 12148056213)) (lf 7449731143) (lf 136905372803303)) (node (node (lf 10625756950164884652048) (lf 3539301) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 32439015923739) (lf 122060287959190) (lf 140203907735787)))) (node (node (node (node (lf 9518817198302440767492) (lf 9372022478413690945710) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3506547) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 16711950553)) (node (node (lf 1695889) (lf 17114710206) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 1187975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 87421443301523) (lf 3326235) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 102264782405656) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 6241361947) (lf 3342663) (lf 6241361947) (lf 6241361947)) (node (lf 101167352037526) (lf 138552693194836) (lf 101167352037526) (lf 101167352037526)) (lf 16174948557) (lf 58830516477995))) (node (node (node (lf 1122437) (lf 811091) (lf 1122437) (lf 1122437)) (node (lf 810742502202318980) (lf 3441023) (lf 810742502202318980) (lf 810742502202318980)) (lf 16980091053) (lf 121510733373595)) (node (node (lf 1712273) (lf 3227907) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 13758931139) (lf 123710025195727)) (node (node (lf 31337759301653) (lf 3309863) (lf 31337759301653) (lf 31337759301653)) (node (lf 16174686377) (lf 119858042454056) (lf 16174686377) (lf 16174686377)) (lf 6241755211) (lf 1603338648525766692)) (node (node (lf 14832607389) (lf 3424597) (lf 14832607389) (lf 14832607389)) (node (lf 12416639157) (lf 139652607492186) (lf 12416639157) (lf 12416639157)) (lf 51132995624981) (lf 7315742765))) (node (node (node (lf 6198790635083801870468) (lf 8121024568) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 10200743941) (lf 127004935774371) (lf 127004935774371)) (lf 17114325179) (lf 68725718605853)) (node (node (lf 29138736029715) (lf 3227913) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 10201735192) (lf 4094042157) (lf 4094042157)) (lf 15503843527) (lf 8265145767599913156766)) (node (node (lf 6789122479188201341064) (lf 3473717) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286613) (lf 16107601972) (lf 33538930286613) (lf 33538930286613)) (lf 15906480325) (lf 131407143297191)) (node (node (lf 10671579287) (lf 3318163) (lf 10671579287) (lf 10671579287)) (node (lf 16711622809) (lf 16644964472) (lf 16711622809) (lf 16711622809)) (lf 52232641470535) (lf 1135037413930401964))) (node (node (node (lf 1679493) (lf 16980484285) (lf 1679493) (lf 1679493)) (node (lf 31338833174537) (lf 15033171973) (lf 31338833174537) (lf 31338833174537)) (lf 12819341473) (lf 139103053766869)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488486564) (lf 15033573472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15638143173) (lf 123710025212065)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638441930775) (lf 117660227125306) (lf 34638441930775) (lf 34638441930775)) (lf 14966989007) (lf 136904835915945)) (node (node (lf 123705863954585) (lf 3457383) (lf 123705863954585) (lf 123705863954585)) (lf 11584825526706189451290) (lf 123709622509781) (lf 132507192058063)))) (node (node (node (node (lf 1204359) (lf 132507192074417) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (lf 11658900734476825231388) (lf 9150593986187843240088)) (node (node (lf 1433759) (lf 140203706269886) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 11275395112) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570617411) (lf 53332690001951)) (node (node (lf 118208171548823) (lf 3211553) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 123155503644696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 6241361941) (lf 3260747) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 126458199326806) (lf 31339772813353) (lf 31339772813353)) (lf 5839167571) (lf 13355938164155175485482))) (node (node (node (lf 73735) (lf 2072825) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 3178881) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148527) (lf 122060556427418)) (node (node (lf 3422724115) (lf 3293443) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 15436144742) (lf 129205167038635) (lf 129205167038635)) (lf 954875284410613892) (lf 140202833862871)) (node (node (lf 10330428900450345598996) (lf 3522857) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187619) (lf 16107503656) (lf 3557187619) (lf 3557187619)) (lf 7315529805) (lf 57731273482311)) (node (node (lf 4228128799) (lf 3359063) (lf 4228128799) (lf 4228128799)) (node (lf 12416639145) (lf 136354475212896) (lf 12416639145) (lf 12416639145)) (lf 1531274456545771540) (lf 8389500973))) (node (node (node (lf 237573) (lf 16711884985) (lf 237573) (lf 237573)) (node (lf 100617059360931) (lf 12080021509) (lf 100617059360931) (lf 100617059360931)) (lf 17114325167) (lf 68725987057741)) (node (node (lf 46731190542357) (lf 3260685) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 12080783412) (lf 7315365933) (lf 7315365933)) (lf 127008023044291) (lf 9371950412022486253726)) (node (node (lf 7969822190145161576584) (lf 3408183) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782356) (lf 102266795671606) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465227) (lf 127558852591782)) (node (node (lf 14966579351) (lf 3440993) (lf 14966579351) (lf 14966579351)) (node (lf 34638710399027) (lf 139654620758136) (lf 34638710399027) (lf 34638710399027)) (lf 1540278906820018198) (lf 61030076833871))) (node (node (node (lf 918828892453732484) (lf 2089087) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826474012186542088) (lf 15704342533) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12685090993) (lf 123709890928845)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 15704662122) (lf 3154468903) (lf 3154468903)) (lf 1044953874766020804) (lf 123709890961569)) (node (node (lf 102815008776339) (lf 3162431) (lf 102815008776339) (lf 102815008776339)) (node (lf 30239992635415) (lf 128655343566906) (lf 30239992635415) (lf 30239992635415)) (lf 16040714443) (lf 16175145129)) (node (node (lf 15100813465) (lf 3391851) (lf 15100813465) (lf 15100813465)) (lf 105015911211163) (lf 15101272279) (lf 140203773485287))))) (node (node (node (node (node (lf 548869) (lf 140203773452495) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 104466155389082) (lf 136903762043033)) (node (node (lf 647175) (lf 1720445434923434078) (lf 647175) (lf 647175)) (node (lf 97318121824393) (lf 16644087928) (lf 97318121824393) (lf 97318121824393)) (lf 104466222612656) (lf 9298167940976811344076)) (node (node (lf 47832447000599) (lf 3473689) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449600047) (lf 16912449553) (lf 7449600047) (lf 7449600047)) (lf 1044953874766004360) (lf 1013431976714698912)) (node (node (lf 981871590655615122) (lf 3178821) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835849238) (lf 117661971955796) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 61030211084363))) (node (node (node (lf 1597603) (lf 132506789224625) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3441021) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 12765570287955625001034)) (node (node (lf 139273) (lf 1729453183866994808) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 12482723847) (lf 58827831877675) (lf 58827831877675)) (lf 111063963566275) (lf 52232909938719)) (node (node (lf 118209782210711) (lf 3457315) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849709) (lf 138548666662936) (lf 132503030849709) (lf 132503030849709)) (lf 129207314768067) (lf 7315677221)) (node (node (lf 12684861595) (lf 3244369) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136281) (lf 139652339056726) (lf 66524279136281) (lf 66524279136281)) (lf 5839151171) (lf 130857723322538))) (node (node (node (lf 1237127) (lf 1745077) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 1105925) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672815) (lf 53332555817037)) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 16643981319) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 84122774184073) (lf 3309867) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840803) (lf 102266661453876) (lf 3959840803) (lf 3959840803)) (lf 13758980293) (lf 13208364209916567371814)) (node (node (lf 4228112407) (lf 3539287) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297241) (lf 136354877866086) (lf 136901614297241) (lf 136901614297241)) (lf 14564368581) (lf 139104127639757))) (node (node (node (lf 630829) (lf 70926889361469) (lf 630829) (lf 630829)) (node (lf 8486285992611741450374) (lf 12483338298) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866543) (lf 105181121531399715726917660)) (node (node (lf 99516071190675) (lf 3244303) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 14227767313) (lf 15906218155) (lf 15906218155)) (lf 14564335815) (lf 12986944728738600452128)) (node (node (lf 32437539397651) (lf 3178809) (lf 32437539397651) (lf 32437539397651)) (node (lf 103915996881045) (lf 126456051843126) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 7047274537)) (node (node (lf 53328528793625) (lf 3424613) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115755) (lf 119311441649815) (lf 69826438291503)))) (node (node (node (node (lf 286739) (lf 8855513644349823500462) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 3391859) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 16711885013)) (node (node (lf 9961593105864873607174) (lf 1720444884026638398) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 17046741118) (lf 128104447385737) (lf 128104447385737)) (lf 103366442483872) (lf 9298154428528259072156)) (node (node (lf 84022336846697872777953286) (lf 3195163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 92369177608216) (lf 16040468655) (lf 16040468655)) (lf 58829979607107) (lf 876643)) (node (node (lf 2214830107) (lf 3162439) (lf 2214830107) (lf 2214830107)) (node (lf 105015642742935) (lf 128657088397396) (lf 105015642742935) (lf 105015642742935)) (lf 16174948559) (lf 59930564976683))) (node (node (node (lf 172037) (lf 1085498367919390896) (lf 172037) (lf 172037)) (node (lf 774711505958748292) (lf 3359103) (lf 774711505958748292) (lf 774711505958748292)) (lf 12685058221) (lf 12765570287405265141786)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 14362001415) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5704818755) (lf 69825364418591)) (node (node (lf 7896026205551422750854) (lf 3211559) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879686313) (lf 102265856147496) (lf 11879686313) (lf 11879686313)) (lf 1679437) (lf 7315431461)) (node (node (lf 14832378013) (lf 3342675) (lf 14832378013) (lf 14832378013)) (node (lf 66524279021593) (lf 16107913306) (lf 66524279021593) (lf 66524279021593)) (lf 102157552558725185994768402) (lf 1941613))) (node (node (node (lf 9739988966106397196292) (lf 8590925928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 1187845) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819325111) (lf 68725718605909)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 17046683655) (lf 3020251173) (lf 3020251173)) (lf 14430036163) (lf 140202699579599)) (node (node (lf 119307817394327) (lf 3375413) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834789) (lf 123157382692916) (lf 33538661834789) (lf 33538661834789)) (lf 14832771277) (lf 131407277777095)) (node (node (lf 10805829783) (lf 3490139) (lf 10805829783) (lf 10805829783)) (node (lf 101716973658265) (lf 136355146301546) (lf 101716973658265) (lf 101716973658265)) (lf 14295802005) (lf 1135039063399416012))) (node (node (node (lf 1679505) (lf 1711438235534327868) (lf 1679505) (lf 1679505)) (node (lf 31338833174565) (lf 14362386518) (lf 31338833174565) (lf 31338833174565)) (lf 9371806279240076607646) (lf 139103322218715)) (node (node (lf 99516339658901) (lf 3178773) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992677) (lf 14630469649) (lf 12684992677) (lf 12684992677)) (lf 14564253833) (lf 12987084341976316379168)) (node (node (lf 10404224882845128286226) (lf 3391803) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163456660) (lf 138550679928886) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 16175145191)) (node (node (lf 10805829789) (lf 3359079) (lf 10805829789) (lf 10805829789)) (lf 11584834534455804051498) (lf 118761685827734) (lf 132507192090831)))) (node (node (node (node (lf 1204357) (lf 132507192107241) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 3539315) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 15101272217)) (node (node (lf 1302663) (lf 17114579134) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 10200743943) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570601027) (lf 69825498701915)) (node (node (lf 100615582834835) (lf 3440925) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 116558433779736) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552431766) (lf 139652204838996) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353741) (lf 13355938164705535475786))) (node (node (node (lf 1220741) (lf 811059) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (lf 16980091037) (lf 122610245001371)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 15033171975) (lf 129204361732267) (lf 129204361732267)) (lf 14295802051) (lf 140202833862875)) (node (node (lf 31338296188951) (lf 3375401) (lf 31338296188951) (lf 31338296188951)) (node (lf 8855234388183685070992) (lf 123156577386536) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497035) (lf 1603340847549022244)) (node (node (lf 1302559) (lf 3473749) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 126458870415456) (lf 101717107974313) (lf 101717107974313)) (lf 46734814781461) (lf 68726792478797))) (node (node (node (lf 237585) (lf 70376865202232) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 10201636888) (lf 100617059377319) (lf 100617059377319)) (lf 12819292335) (lf 53332555767885)) (node (node (lf 46730922074131) (lf 3178765) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 11274616849) (lf 7315267629) (lf 7315267629)) (lf 15503909063) (lf 9371954918371161194654)) (node (node (lf 7969714099905612644488) (lf 3506485) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638464533) (lf 136351522422836) (lf 31339638464533) (lf 31339638464533)) (lf 15906611405) (lf 130857454854342)) (node (node (lf 12819095707) (lf 3342687) (lf 12819095707) (lf 12819095707)) (node (lf 136901614182553) (lf 16913399932) (lf 136901614182553) (lf 136901614182553)) (lf 47834326425623) (lf 1135039063399170220))) (node (node (node (lf 1417373) (lf 16980353213) (lf 1417373) (lf 1417373)) (node (lf 31338833158153) (lf 15033475168) (lf 31338833158153) (lf 31338833158153)) (lf 12819308721) (lf 121510733455517)) (node (node (lf 7822122132367603810436) (lf 3162391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 15637979273) (lf 123710025179297)) (node (node (lf 102814874558611) (lf 3178813) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772698647) (lf 119859250413626) (lf 31339772698647) (lf 31339772698647)) (lf 16040730831) (lf 15638257833)) (node (node (lf 15100813471) (lf 3506535) (lf 15100813471) (lf 15100813471)) (lf 11584834533905444192282) (lf 14564384981) (lf 132507192058031)))) (node (node (node (node (lf 1335431) (lf 132507191877809) (lf 1335431) (lf 1335431)) (node (lf 3020234789) (lf 3219847) (lf 3020234789) (lf 3020234789)) (lf 12685107381) (lf 1794139)) (node (node (lf 1695903) (lf 70927023841401) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 12080021511) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 69825498701903)) (node (node (lf 118209782161559) (lf 3277089) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 126454038577176) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 7315726435)) (node (node (lf 6241624093) (lf 3293515) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813337) (lf 128657222615126) (lf 31339772813337) (lf 31339772813337)) (lf 6107603027) (lf 131407546245323))) (node (node (node (lf 188423) (lf 2040021) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 3211649) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148511) (lf 120960977551514)) (node (node (lf 5570207763) (lf 3318163) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 15704342535) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 123710025162911)) (node (node (lf 10330428896601853558792) (lf 3162411) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187603) (lf 136350717116456) (lf 3557187603) (lf 3557187603)) (lf 6241755205) (lf 61029942616135)) (node (node (lf 6375612447) (lf 3408215) (lf 6375612447) (lf 6375612447)) (node (lf 12416639129) (lf 138553498501216) (lf 12416639129) (lf 12416639129)) (lf 1531270608053633044) (lf 13429788191944845393964))) (node (node (node (lf 368645) (lf 136904768684216) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 12080685108) (lf 127005338427555) (lf 127005338427555)) (lf 17114325151) (lf 68725987057693)) (node (node (lf 46732801155093) (lf 3293453) (lf 46732801155093) (lf 46732801155093)) (node (lf 90673421238059478307651620) (lf 12214255633) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127008023109831) (lf 1843297)) (node (node (lf 7969822190145161560200) (lf 3424567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363446580124630417428) (lf 116560447045686) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 14966841503) (lf 3490145) (lf 14966841503) (lf 14966841503)) (node (lf 34638710399019) (lf 139654889193596) (lf 34638710399019) (lf 34638710399019)) (lf 1540282755446259734) (lf 61030076833839))) (node (node (node (lf 253969) (lf 70927023726687) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 15704563818) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12685090977) (lf 139103322218709)) (node (node (lf 30238247673875) (lf 3293463) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243499) (lf 1966097) (lf 4228243499) (lf 4228243499)) (lf 972891882010476680) (lf 123709890896033)) (node (node (lf 120407194820755) (lf 3277119) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 16107651130) (lf 34638307581975) (lf 34638307581975)) (lf 14966972615) (lf 16712016041)) (node (node (lf 8264866511433774596240) (lf 3441003) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 104466222637226) (lf 136904298930391) (lf 131407411994831))))) (node (node (node (node (node (lf 155655) (lf 140203773452463) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 3309935) (lf 6644129827) (lf 6644129827)) (lf 1548349) (lf 15101272277)) (node (node (lf 385055) (lf 1720445434923434046) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 16912449541) (lf 128105521160359) (lf 128105521160359)) (lf 104466222612640) (lf 8265136760400524181660)) (node (node (lf 47830836371475) (lf 3490073) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702699) (lf 16912621692) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 1013431976446263456)) (node (node (lf 981886983952629915) (lf 3195205) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437260579116744491030) (lf 119860995244116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1513254010252525584) (lf 61030211084331))) (node (node (node (lf 873787397950718084) (lf 1085498367919587536) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 3473789) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 12765570287955625000986)) (node (node (lf 270353) (lf 1729453183866994784) (lf 270353) (lf 270353)) (node (lf 58827026554915) (lf 12483354682) (lf 58827026554915) (lf 58827026554915)) (lf 1613893) (lf 69825364451407)) (node (node (lf 6715326495144419672198) (lf 3522851) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702697) (lf 139648178307096) (lf 11879702697) (lf 11879702697)) (lf 981897982156300482) (lf 7315726405)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 123159932829786) (lf 31339638497305) (lf 31339638497305)) (lf 5839151123) (lf 1071986469458493610))) (node (node (node (lf 1368199) (lf 138555109834932) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 1089543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672799) (lf 68725987057755)) (node (node (lf 5570256915) (lf 3482023) (lf 5570256915) (lf 5570256915)) (node (lf 1053937981860438178) (lf 16644104312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027664488512300269574) (lf 122610245099679)) (node (node (lf 119307280507029) (lf 3457325) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840787) (lf 116560312827956) (lf 3959840787) (lf 3959840787)) (lf 14832738507) (lf 13208337187768711561254)) (node (node (lf 6375596055) (lf 3359067) (lf 6375596055) (lf 6375596055)) (node (lf 12416622761) (lf 138553901154406) (lf 12416622761) (lf 12416622761)) (lf 14564368533) (lf 139104127639725))) (node (node (node (lf 9887797121271134814212) (lf 68726792364093) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 14227767301) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866527) (lf 105181121531399715324264476)) (node (node (lf 117108257235091) (lf 3260687) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 14228267092) (lf 11879686309) (lf 11879686309)) (lf 15638077639) (lf 12987084341976450695200)) (node (node (lf 50031738724379) (lf 3211577) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058213) (lf 128655075131446) (lf 12685058213) (lf 12685058213)) (lf 7449731147) (lf 66527500754985)) (node (node (lf 53328528777241) (lf 3457381) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115739) (lf 122609976533143) (lf 13503516619794991923246)))) (node (node (node (node (lf 548883) (lf 9372026984762365821102) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 3424627) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 14564368537)) (node (node (lf 1302673) (lf 140203773386943) (lf 1302673) (lf 1302673)) (node (lf 101716705222793) (lf 139271) (lf 101716705222793) (lf 101716705222793)) (lf 1597507) (lf 9298167940976408625308)) (node (node (lf 84023517438318590189256710) (lf 3244315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 98966247473176) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 811075)) (node (node (lf 1946378261) (lf 3211591) (lf 1946378261) (lf 1946378261)) (node (lf 104465954168998) (lf 16107864148) (lf 104465954168998) (lf 104465954168998)) (lf 132506252353743) (lf 61030076801099))) (node (node (node (lf 303109) (lf 1085498367650955440) (lf 303109) (lf 303109)) (node (lf 810740302977712260) (lf 3383707) (lf 810740302977712260) (lf 810740302977712260)) (lf 12685058205) (lf 122610379350219)) (node (node (lf 1319057) (lf 3195139) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 14362402902) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5704884293) (lf 105784551419033653416149022)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 116559507521576) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 1603340847951921220)) (node (node (lf 12684861589) (lf 3375445) (lf 12684861589) (lf 12684861589)) (node (lf 11511308765289750364184) (lf 136354072559706) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 1744981) (lf 8389501035))) (node (node (node (lf 9740061023700435124228) (lf 70376865202232) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218610196643) (lf 1089553) (lf 96218610196643) (lf 96218610196643)) (lf 12819325103) (lf 51133398294557)) (node (node (lf 84672462880915) (lf 3178761) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009387) (lf 17046757502) (lf 4094009387) (lf 4094009387)) (lf 15503777987) (lf 140202699579551)) (node (node (lf 88520954912905) (lf 3391797) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661834773) (lf 126455917625396) (lf 33538661834773) (lf 33538661834773)) (lf 15906513101) (lf 131407277777063)) (node (node (lf 12819112095) (lf 3195229) (lf 12819112095) (lf 12819112095)) (node (lf 12416524441) (lf 138554169589866) (lf 12416524441) (lf 12416524441)) (lf 990910679573102740) (lf 1135039063399415980))) (node (node (node (lf 1286277) (lf 1711436585126035516) (lf 1286277) (lf 1286277)) (node (lf 57727112241189) (lf 14630469637) (lf 57727112241189) (lf 57727112241189)) (lf 12819341497) (lf 123709890977949)) (node (node (lf 117108525703317) (lf 3195157) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218149) (lf 14630920282) (lf 15906218149) (lf 15906218149)) (lf 15637995657) (lf 123710025212121)) (node (node (lf 10404368998033204142098) (lf 3440955) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (lf 14027448523) (lf 132506789404841)) (node (node (lf 123705863954589) (lf 3408231) (lf 123705863954589) (lf 123705863954589)) (lf 11584834534455804051482) (lf 999917878962077846) (lf 132507192090799)))) (node (node (node (node (lf 1335429) (lf 132507192107217) (lf 1335429) (lf 1335429)) (node (lf 2751766563) (lf 3252619) (lf 2751766563) (lf 2751766563)) (lf 11658617006051033448476) (lf 136904298930329)) (node (node (lf 1433735) (lf 140203706269886) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 10201653272) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644342851) (lf 53332690001999)) (node (node (lf 118207768879251) (lf 3522845) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 117657945423896) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (node (lf 104465886920854) (lf 119861129461846) (lf 104465886920854) (lf 104465886920854)) (lf 16175079633) (lf 13355938164705535475754))) (node (node (node (lf 1351813) (lf 679987) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 3506559) (lf 30239321546787) (lf 30239321546787)) (lf 9298010295745849426076) (lf 122060556427466)) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 15033491552) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 123710025195679)) (node (node (lf 31338296188949) (lf 3408169) (lf 31338296188949) (lf 31338296188949)) (node (lf 3691421747) (lf 126455112319016) (lf 3691421747) (lf 3691421747)) (lf 5436448837) (lf 1603340847951675428)) (node (node (lf 2214846491) (lf 3490133) (lf 2214846491) (lf 2214846491)) (node (lf 101717107974297) (lf 128657893703776) (lf 101717107974297) (lf 101717107974297)) (lf 51132995510293) (lf 68726792478765))) (node (node (node (lf 368657) (lf 16712016089) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 11274616837) (lf 127005338443943) (lf 127005338443943)) (lf 12819292319) (lf 68725987057749)) (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 11275477032) (lf 4094009381) (lf 4094009381)) (lf 118211393151171) (lf 9371954918371161129118)) (node (node (lf 7969822190145161576596) (lf 3522869) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93089501971846011145191444) (lf 138550545711156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8707854109071898132676) (lf 130857454854310)) (node (node (lf 14966579355) (lf 3375457) (lf 14966579355) (lf 14966579355)) (node (lf 9150418326558640242840) (lf 17047617662) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1540282755446358086) (lf 1957999))) (node (node (node (lf 1679517) (lf 139104127525053) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 15435874309) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819308705) (lf 139103053766861)) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 15436226662) (lf 4228259887) (lf 4228259887)) (lf 15638143185) (lf 123710025113761)) (node (node (lf 120407060603027) (lf 3195197) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680295) (lf 123157785346106) (lf 34638307680295) (lf 34638307680295)) (lf 13893198023) (lf 16712081641)) (node (node (lf 10805813401) (lf 3539303) (lf 10805813401) (lf 10805813401)) (lf 105016045559963) (lf 136903762043093) (lf 140203907735759)))) (node (node (node (node (lf 1597575) (lf 132507057856721) (lf 1597575) (lf 1597575)) (node (lf 3557105701) (lf 3375485) (lf 3557105701) (lf 3557105701)) (lf 12685107373) (lf 51133398278219)) (node (node (lf 1695919) (lf 70927023841377) (lf 1695919) (lf 1695919)) (node (lf 25841543503907) (lf 12080701492) (lf 25841543503907) (lf 25841543503907)) (lf 13356277955) (lf 69825498701855)) (node (node (lf 100615985488019) (lf 3293473) (lf 100615985488019) (lf 100615985488019)) (node (lf 1369121227842879504) (lf 128653061865496) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 120410416439491) (lf 7047241797)) (node (node (lf 85837127663781805736280084) (lf 3342667) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136309) (lf 16107880534) (lf 66524279136309) (lf 66524279136309)) (lf 5704933443) (lf 130307900137643))) (node (node (node (lf 319495) (lf 2039989) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 3277185) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 122060489179290)) (node (node (lf 1812127763) (lf 3326211) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 15704580202) (lf 129204361715875) (lf 129204361715875)) (lf 47834057990211) (lf 140202833862863)) (node (node (lf 10330428900450345598984) (lf 3195179) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959873587) (lf 138549740404776) (lf 3959873587) (lf 3959873587)) (lf 7315497029) (lf 61029942616103)) (node (node (lf 2080595991) (lf 3424599) (lf 2080595991) (lf 2080595991)) (node (lf 16711622839) (lf 139653010145376) (lf 16711622839) (lf 16711622839)) (lf 12544200348022960848916) (lf 139104396091627))) (node (node (node (lf 630789) (lf 2072701) (lf 630789) (lf 630789)) (node (lf 127005875298467) (lf 12214255621) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309487) (lf 68725718556749)) (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 12215001142) (lf 11879686315) (lf 11879686315)) (lf 8486466157489704943750) (lf 70925010329693)) (node (node (lf 1269787) (lf 3473719) (lf 1269787) (lf 1269787)) (node (lf 11363464594523139899412) (lf 117659958689846) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 130857387475110)) (node (node (lf 8191210140627843104918) (lf 3514795) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 12617996332616565440534) (lf 69826438324303))) (node (node (node (lf 385041) (lf 70927023726655) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 1966085) (lf 97318121824421) (lf 97318121824421)) (lf 12685025441) (lf 123709890928797)) (node (node (lf 47830433718291) (lf 3375385) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468971) (lf 1966225) (lf 7449468971) (lf 7449468971)) (lf 1044949476048404616) (lf 1013431976714764496)) (node (node (lf 120409073901723) (lf 3309887) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835947558) (lf 136351925076026) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 1117024664621465768)) (node (node (lf 1335331) (lf 3457387) (lf 1335331) (lf 1335331)) (lf 104466222637210) (lf 123709622509721) (lf 131407411994799))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc1c84cc98b2e1c1a663c935119a28b4429876114fe13543aa85f10fae1fc4348888d151533162f986bb0bd5324612c805b149621440f583bb114232441ca4cbd997a330e6418a56997b078402d8a4b03d60eec64d8a8b08b232e653f8cb78666122a64dc8a110a1320e3b388529903320452b805b1496000449a88cd12b228b41bf833f02da242c456891910a61d843b38a7f14ee13540f587550fae1fc454588a1110d24d65268a45006200bc016802b126a26bc13d87610ece29fc53b84d5191a1d5453387f50fe616f42ce80a114de1b1c2f84c8183c2320419b833f14b6298c1e3841d19061232640c1e106fe2564466894d1902255c53b8257005e00b41ae885114b60f1c64d8a8b113a2a1c53f843119470ccc2464c9b949a291464d86cd0d9e028264dca4d148a17c426e87530142117444c4c8190a61d8465b89578ec6214a138c3bb0729000e07d82710006041452f8a57046a0eec1c949318a4a18fa45cc6690c75092e4658956800709c411a81bf01f6000c0008a431946320452f811111f622e4498824b0ec6326a640cca314d604d407d837b06fa32e45418235197a3202660c3d1197f0ccc14c4cbd806200bc016873f107a20fc41d8a6714b62a1c1ae894d12aa180446688c90bd628b44db86910b82223432b8a8b0d7629ca65dc7f1112132e63b082350ec632de63d8a76996b10cc03d4ca3846a04d407d8ca314be214c64d4cb3876a0e4a651ca6b046a04d41bd885319462a0a658c77914fd32be46489b6995b279c50489b499570d74654c9b7194f277c4aa4ca5944626c2651cc81006200bc016883f14b61c2c1ae8733194330c44a94c9f945e28b264ec6c50be13226323886c99070ccc53f427d8e161cca138c0fb04fa09c40828a5f190632245414c99907a299a644c2351931320e52f8761046a2934522876714fe29dc3ad875709a61fd40508c7988ae0e5a497ca17125d09c613e8271046a04d40df80fb00b6292c0008a4314d6320c5418c8914be044463c88f711f223ec52d88b1116a22e448688e5126205b419c8c93129a23344b58c9d011a0c041f6840d10762a1a64ec0031486022c3b2824c991308d46418a83047e3202641c767190629da13ec23501f609f40828a5f1912326e5418c99877e0e4a639c3ed07c723344b5427d84e208d409a81bf01f6016c017802b0002290c1f18a5f022223dc458890d02da214c5418c7914b6324c4a788c3126e31cc13e4c93867231d6017802d06b931ce11a8c7914b60ce46398c93119a31d421c83bf072931ce18e81e118e531d618e81e112d60fb4639c407077e1232350c4d519190f8e5358235047e29dc6448c7486af0d7463f4271846a0bec13886a1047e1d9452f81bf18e60f8c1f5813501f60d5a648c459151524ae26285d70ada1d0a350c271037e0bec63983e307d60fa411a813501f6016c52580030002290c53b892b14be0934496892f126222c445a88b9121a239447d816f011a044435085a306ae1d8453f87570eb61f5c3f884bd1516175c4468c8b937e28645194357805e00b4015827d126e230c4a78356925729dc11a8135020a29ac641892a98eb31d45414c838ec231ee26a875a925729ac4958a769323285c4c8492b98ea3242138c1bf05f631cc1f183eb046a04d407d805d00b6292c0018001148609c463d816f1906297c6458a6b0b4624ac64988cd1376282c64a808d11c622c449f82af192f1c4c41c4c958b461a8426285d6992700bc016894d06af0d5c52d8c791923214c5414c77876631f2495c2fb0006290c1268c771255322e17d8001148617440888c7711e9320e11a8105047e320c6458a82991f16742de4c8d8bea17b2645c271191304d44294c878fe220ba642c5fb0d761c1a641ca6b190331d453b4c7f907e296a63ec431091931ee17d890b18ef22b463b4c7987720e4a63bc94900ba292c18f4c7589aa1dc43ad4c7380ba016c001800102da0ab44888943940a250a638c339081a0d62637c89d109d31b619b839b047e0d743a38c6b929a27b651789ec98d31c2c3984985932a286c4c24c538afe314a633c8070afe0282632c2c30f55318e12987730eb5318618c8c5f8fe6028262ec7e90f55316e44e888698b31c343d7879498af287c62aca2f13f1314e18c80a098a31c343cd4c4f8a9218f2626c2b30801312e2338465014131263fb8890988f042c0848c3e988b2c6c06e8b4c98870dfc3a28c4192be27ce50489f2987f090c1228bed97da004a61ec0d10b7530ee0b883fe987306cc1ff4c37830218ea61ac45107fd30ce256872e9863231c4f34c2f843e2cd2616c105070130ae11f837e9853186458d4c278bb216ec612cc1b1375308e44783fe98431b2c36480a0983f230c4a7835a983b22bc0094c1b919a26ba601c0130442300a60cc67700f5305e2328404982b1e943d582f10a9201ea609c6030bd9304618a8210981f200c40080a0981b238c605c067181322c446b48ab9156004a603c5250f5130160098c0380ce22ac50d88d49803286c4554bff945e25625fec8e1143626823e3c7c70f8a01ea5fdc52317f31b2431b4bf7883a0ffa5fac43f110d2fce26a85e897e3132c5f7c51f09492fb604688af143a238a5f5c8e301192fa64628a2497cf12843d14be58782056a5f1c11d0bd92f8626a82590eb52f7e5e987631785) (ReplayFast.packedGroup 6 0x332a694cbe912a1342e32b8d0b19e1349e5f489b29a3f03ec0018005020a297c68f83991a26298c64c88cd141620fc52d83a70672295c41e839314ce09642cd8a770e1620e2692c70b0e85348e3858746993326bc64c4d2199e2299a68fc02b005a050441f8a5b0bee2404461894f005e0efc6898a6307c20d72689c44d0721243612c8756916b118c1ff43758d322222002c003037e03ec02d8001148629ac1ba836f022223dc47c88b1116a2434472816d02de001468f84391a26000402d81bf14860dbc08888f7116224340b683df0872000c07d85f71996296a68fca4d148a292c5218d1f075a0eac52b8a5b1966096412a8ccb14ee116422b8a8b0142156404687e51a36221c51688cd135e323c53384d11919347e016802b02822404461894f1926296c6658459151634764288d1b913a34664218a869a2f1b3468ac80511210ee626a8754800b016c0df800114860dd41b7811111ee22c4486816d000603ec541800508720f7c1dc8a5b0bee344e1cc83909a232214683cc9f13ad17de017802d005605041b0837b12010016541805b037e0004521837506de044447b88b1121a05bc0b688f9116a23944cb8a6b000603ec018802d1a0e0e6468785fd0bee29cc53386430b3a17044d789b1119a230c4e38a2d13b200146698a8a800b017c525800514861a5431286e50ab6023428887e11119343e5268a450bd617b41c9839103ba15f4686c3150141342e4db886d119228a260dcc1b1459341e016802b02822404461894f1a0d342622b83909a0f324c63f437594d6000c0af802d0056297c1ba843906e60de40a089011186253c68382f71515341e21c843f14c600bc016835d17ee296a682c8a10d3a34063758ce78ac22212485c05d00b600040b6890b115a25d64ba841899632144541437b9446253a1bac00301f600b40158cb106ea0dec0a089011186253c4d88ce715160d5c5418d010d76340e2fd85ea9a03214453988a3150e00bc016835d1086296a673c357150621444508a730bf6339c5338a6f991e29bc67fc6b10bd50d5e017802d06ad33f664f888699cf323426a8a7719fa1d8c4274cb18006339c1ce83a51962296a4f1ca2313c5339e015802d0282240446189b1006223fc466895906fe20dc2de8a67066e339a67ec89d19f721045434cf98f9601ea67ac9df120d33ce3ec874a99cf211452d4ce59436242a658c83f150515b6444856d110d308635d8894926b02340b788e30ccf287448642f7949a291444988950d9e1b346724003837e03ec09a8003126a041452f81e105ee29cc333843908b22a2c34c8c9b150620ec543889f111228b446689af19b529066588a568ccf297c3338ce11505199e5398a5f0cce2a1c45ec8a310a1199e0af8cfb14b6199c19c8c0f14c5199e5268a45005e00b41ae894d119a282c42888a1151629fc44988950fd61fc43fc8c2114f629dc53787130b4620e217bca5f03c2016c52580010dba07ac48c891b123e22b445888bd11c2242c4bd89cf148205b40b785a305ee116454586a30cce2a0c6738a87005e33cc41f8c7114b5339e017802d1086296c19c8cf68ccf1164545866719722a1a333c459151610e4017802d108633e217bca5f005e00b417b8a83077e0ee42438a5b080e33d217bca5f0cce2a1c67382f71973227442848a78bae15ac44242f794be00bc015844b05ee332c52d8c71129e230c49b82771971199e2d186dd14be017c02d8a4b005e00b4521885f19f6296c19c8ce706ba25344aa88cd119226ec4e389b710a233c433388a70d46110431285d70ac60232453c85f114d33ee21883b3090d339e2d18ce715161a8c67d4cb994ae0eec65c4cfb805e00b46658cf994b60ce41ae894d119a26ec5058a2d0bae20e44468853097a1cec3eb87610eaa29da67bccf306b910a621483fe99eb0d84679c955119226dc64ccc9919e300c40168cec99df1fdc2c7882c99db166c2de43b987720e42675c8c7127133a641c894d145e282a673ca4d148a225444986bf0d82339605087f914fd320636185230c7d303e21183fe926b320421c8a6b01f624d46078a5f19c30efc1c84c0f887204d40df815f01f6016c525802f005a00041bc8c0f151610fc0b6883f1216296c456835d123225540f588c9136e336e018802d107a20ec5338a8719af195c2e04c0f83c200bc0168c0f14de20fc66b8a5a926b320421c8a6b000604d40df805b149600045218a8319b629dc49a811111ea22b448c81eb10a233844508a8a926b2a0c21c81e102be03ec5268a4519ca295c49a8853119a1d845168a7f09aa1d543eb87f50fe61fc40508a8b03be1a4435e8885114229ca672ca83087207844288ce1151610fc44e8a6314fe2a1c2118ce386661222670ca7f19bf1fc44494cdd87760e4266dc13512ae2a0a607ca4d148a1b1431d863f0be2077c44d84a30a8e15dc607852899b3288c5104cd1993e2532640cc811506000c09a81bf00b600045218cd1022223dc458890d02da05bc017802d107e296c19c8cd786ba255446489b7191e326266ac2590725323e018802d191d334e22c839099a331fc017802d066e0d741bf8ccf97fe253265ec45317ed324646189ee990329ac0018135037e03ec0008a431902297c08888f5115a246465e8c9114ed333645086951111331e34885ea992332446638a569997)) (q (ReplayFast.packedGroup 6 0xe644284d7f95be2c2c6bec459091535ee05880af10d221bc44e8407081a2c2c244845315c535e61d488529aef03741ad4d7590a60e642464d7390ae35c66a48afe9adf02343f388e913a6281a6b6c2a50556189c312816702d614342848c04932b286c4ca4d6b8942151425d4d698e161c345e287e91799359e1ae835f1acb0e64203848c9ac70eec6b0c259053132d621a8cb49abf1fd46aec25d0ead356e1dd838e9ab307e434187029aaf224444a845d18a5231e26e88c69aab155403d86830fa5354e26d8d530eaa17c43fa87f3024a02826a9c02509b61d543ad87f504c5354630086131731353e2a884ba9a9b1fd44174d4b815e02cc5758af30bfa1c1a6a4c06b00da02cc3e988309a8f17ac27285f09a8b07340ec8488983319e460c49f98af615bc417462390de287c46689f914161e5431188389a87116c6a0c7f9113134fe3fb858d105d34ee22c88949a730f3c0fd815a9a4318543834d1f89a61d5268ec5f90bd9346e35c86fe9a1f1fd462f4d0b8eda1d5a651c1fb194533ee078860b02ad33de199848499cf095c14c830d0ead334e1cf8852998720c418688269927089c526c24f052d291626885ec94831ae44f3c4d10bdd231e3f9875485ef10fc1ba427d8f5e29ea02fca8304fa017c41e800314ce279c46389b505ee273e6788a6a8c2308d41c942f781f6017c0008a5305ee0e6441f8a5b1a1e297c1cd8a4085ef18443028a6705ee29aa02fc39910ba20f441f883b14ce296c5438a7f0002294c30b8a7319ae26dc4648955073203ec02f889f1516273c6698a5e939f0e64017802d066e0e6c1af8a57080e103419989cf14c5017e0008a530c0a29ac30b8a73073203ec6858407081a298c6898a5f06e60e6c02f8a5715160ccc4e7c453090926c64348357993e287a13eca830002294c41f8a5b04fa29ac4d880fb139e00bc41d8a870006279c4638953148a0d5a4e7c00114a603ec017802d10ba20ec4e78a87136e23244aa835d148b31c419b8a631a26297a4d8c3c514be0cdc4d849cf8c2234824d8c02f005a33da4bec7eb112109f641f8a5b0002294c07d802f005a18144be8d0f10ba297c19b827d06b925f600083d314a525de668888484fb09f44a9494f945e278249cc3751217322c2eb48c3943226fa45acc250bad1d7651789ba85ef33c44da827d918e279c001405f8c22185c5338a7319e2306c1ba405d93da2782001ca7f0ec21dac13e8a76800303ec45a8a830002041452f89390005016e046844911ce28144be40038002041452f88b51506040c07d80031516116453f889307221fc41dd8cc314ed000e02e805b149600bc016802b10a2228444e8a871086296c67d8a6719e226c44db88c3119224044aa814106c2324c0f58419123628744bb400194d6000c02f8a5f00022a2c22c82f6800303ec45a8a8314d6000c02f8a5f0756016c525802d00560004521875d118624040a088510372228468e475d806200bc016894f1362324c1ae8a63106e344c2de83bb14ce295c67388528ccb0eac428405f916a2a0c1d5802f005a00ac19b835d129a253c4aa88cd118623244ac8901136e050442988b5150621443b0810101f62934522805f15160bdc21c845b08ba0dfc05082350ec6134453b88050eb9017e02f805b149600c4016889d114207ac48d88b1139e1d8c53b86a10cca299a001c8b51506000c52f80fb14b6332c22c8a8b07660e4c68d83ad14ae09644854d1b916a2a0c0018a5f01f6296c66584591516346c45a8cb09a3b04440f58d1991ea286c48c4ce78ece347a432c55f19cd000e07d88b51506296c0018d1d151634641d28a6b005a00ac43281411a7234ec5394d3d878e32da69dc1e114fe165c6424d39874a22f2432c031005a23fc48088cd118625ac4d8885111460bdc539843908a633145318a67067e0fbc43285c09a3b22d45418a5b074a347269bc3c71945347e3508a7699af00c40168cd699330f1c19984828ccb1704647866493ab0e9442848eb93aa230604688c111d522d607d8003116a041452f8d1f0732344c5318c99119a25ac41f8a5b10760ce41c88a87087234d620683ee9a6732cc4424d1f916a041407d8d1e9a63168c34986269a3f297c41f8a5b077e344c531883d0672299c1ab8ca919e129be1258360916b29ac07d8a6f0c020e6468788b514bd336e4d88a2313b129be5358a6f0bfa29cc017802d005620fc41d885b19b6296c54389b1136e230c464890112aa05041ab836118e20784203833714c6121c2268a5e94df29ac07d802f005a20fc68f8a5b14be0cdc41e8a6706ba255446489b714de336c5394d2f8fc62212696c691111124ee0c084049197232c49d4d1f877e343a659cc9f13c131fe694886c98c3278439948b5873a31fa002c4d50bd9000e00181bf01f600140828a5f1a3e22d4541427d806200bc13e48b5916a24e61d683ab14ae296c6658cb308b20964545890b94ee1d8c68d884c920b1f2441848b582be00b401581411202241446188c7129e24e46968a5718c2296c64985f710a2298c203890b116a22745454c6187662934522802f0056332c1c9845508b2115c11a8a8b014209ec13b8c9b0ec21d9c18e8a7314ee29fc2c78c61105d34b6015802d02822404461894f077634b452d8c931a26298a67cc7c919f134b6659885304b21d8c53b4d2b88b2) (ReplayFast.packedGroup 6 0x381666c89d89c0702bc056811d078a056a700c1550126023c339867d0dad374e25e8dd29bb301a403686bb0d8a1a2c6cbc84102a9347608e8d1c929f087c63446ef929e25620aac06d00d2055437786bb0d8a1a1a377cdd902aa1bbc6cb8af29bff087c3994d979b2e2c2c4508c269bf302cc058882e9b2f309c05880ad109a21443b083990ec61da457b8ad709aa0a646fc8d969bfb1f5c4424dfb8f5a1cba6fcc0b3015a21344288761074a140c3018ad29bef02cc05684d50ee218042814df581ba0d726f9c23f0e891bbe6ec86ef184d37ae19b8c91847e20e43a28c911419378e519895d943225726dcca3313e328644f84a2d8f7e2bfa377c64115ce376458581550d622bbc2ce8de315b61a443778a2d15be0e7c19b8deb1b722b4a6f8c7bf102536e605980b1015e214c3b08aff106221dc24683cf1b7137ae06e88530b7623264d789b7119a2324505895510721c841ae4a2d8c8202cc05880af1bbe37ac56980dd10a616ec3b089af119a28b457f8831105e21dc3eb84891bdf10e44464deb815e02b46f2c11d077a056a6efc0af015a0e641d58dde9bc7210c6ec4c7d816202bc1cc8c7c9bbf2b4c08e815a98ef02c40578c769bb3055403680690d1e1ac434641558126023c6ec81550db1376603680691bb21a3c35a868c9bb305546f58dd906cd35fe4e189df12c135c64de8a23141905563778154952720bc3f8876315ed05566f58ae715d637945818a930d22190405880af00da01a40aa8ad31afe1ad46c2868d10a6377c56d80dd1bc6373c08289b715be232422c89550912101c2118d7106b5377e3b080b3016202bc2188489111e377a6bfc093011e2c2c36d866d160e22746bf88511b331d841d68ad71b3237b66db8af69bd72b9c5758de516062a4c34886410126023c03680690db21a3c0aa8ad31bd6361605880af07320e946c24deb816602c405788530ec22bfc4178831111e21dc24441558b3602cc05780ad02b605541cc80d11b9e26bc46689bb0bae214c25e87610a0537965758ae7015a2a4c0578de502b62b4c2cd86910c8202c40358069107e20ec56d80dd1b9e26bc46689bb1bba2b7c2468d13086d37965758ae70d2219046f283d315a5379e1ae8955119226dc6e748b5916a373a6f2c83f15b6166c06e8dcf135e23344dd8ddd077e2b7a6b9c21f06c1309e41d8b02952703ec5738aeb0b361a4432080b3015e02b46b98adb15262c0c2ec8de31376034406e88cd15a626bc0ae85b90732129c6f54a9395ce19043488d7315b603ec575859b15262b4c06e8c26952702bc056806914a22a4c08a83c501ee0572549c0af015a023c549812d01920f4c0ae4d739bca35cc41f8b029ae703ec575859b016602bc056808f152617644dd88cd135e16e42538d73025605741cc8dea9ae7129c6f38023022a2b4c05980ad01262a4c28284fd0ec2137c6b988529bd7214c6f4c7610a09379e05780ad011e2a4c094812d076e05726f2c0fb15d603446f1c59b184d378661285d89bb3376457f4ddf905e2bfa6eec1050bb1376e4d78105119a26ec2ec4d919b220d6a6ecc0b301621fac3df882c9baf1f5c4154dd58b3616e26e9c7d70e8536463ae894c918b166c05980ad145a28cc46688c5135e26fc6c84dd18fae22426e7c59b0b7537360f286ea9b3302c40568399074a36626e5c25f0ebd372612f875a9b8f14a431f4dc5816202b43b0876905362b5a6e1c7d90e85370634c88849b7f349c4374dbd90de2fa65f489e49b7702c405683c3053536e63b48ad69b6f1d8c4264db58fb21d126d9c3b3091936c62d288aa9b5f1ebc4354dad8b3e16846024dab92b228bc47f4da9867e20e26d3c7d70ea922be50e88ae983b079c09d48b1916212b460e4c0d981a02326d2c1050705368e3cd87970a6a143a6cec0b1015e0e7c6c24d8381b20d6a676c0dd19d935c619c8ae286cf0d9c4218adb10762c0c05980b1012602446b888731b06367442983a915ae2bfc418882d0ede204a46ac8d500cd36766ce8459190e0e7c56f4d9d816202bc6cdc48b1b270e644294d83816602c43b08d829ae30d9c4208ae710862b6c41d8b03016202bc6ce8d71091a0e646c988cd145a366a6d0c6910e09366e21c883b160602cc05880af190e2c2c450885315fe2bcc3b08831105e21c43eb87050d2222326c9c399129a26bc6438b0b1142214c579876915ae17ec30a83bb15d62b4c56f859b01ba0cdc1ae872b0b79321e05980b110a61d843b18c869ae3210c56d883b160602c4056884d0ec21da43b18d9a86cf2c1c6b88af306ce2b9c41e8b031146211456d883d1606183c6c94d9f873e21426cec0b1015e12226cdcad715ee21441cc839f1b330a646cbc25915bd0d9e05980b100da01ac3e983671606215c6c14d958b36362e06e85ba86cf2c1c57d87af00da01ac3e98d7115e6195c2d780b3016202bc05688491146211c4348a1f119a28b442687610ed21d8c56b8af715fe20ac3eb87f11616316c1e3843905360d9c64c4d738eea0eb456b4d71816235c46b98b029ae335c46c54d938cca2b4a6c8c5d70b7a12f46c7c4a709fd321e57f8c8715ed22b61d58852915722b44554d8b9b162c1a6c6c89d1099362e6bf8d898c2a2b4a6c3c3b306d935fe05880af109a214c44e8399074a35fa6c2cd7d15bd360e4188afe9ae31d840588d709b03))) (q (q (ReplayFast.packedGroup 6 0x8d41ac8ccf07053a560828b149d2721345c84e9180a20a6c14c883f041608c417682e107f93a3e11a83829d1b39e42424e8b84861c5c3a24e899cfe0ffa743c7d911092ff62c38bfd01193a1616183fc9d0313342f64e6b873e213a625ce6916ba3a045c88c4b172a39ac7428b15074a213a742ca6900a22e3c199877b090a0a6c14c841d083e082c1184e838d2217a2625cb8515562b9c44988950d9a312c3fc8b8e9d0339dc5c24e7f839606840fe4e7d83c21baa73dc1f502fe077a734ce7d0776344c7348b9115ce39ec5c7877906662174242814d0356184c0fe4e7d8776344c0e68e7b8776122c73cc333171d39de3be8e758c022172739c77d10b939a61dd838f04aa344c5558ae71cd22e5444988950b02076c0504e718b462e1a734c3bb1cd639a2737c665162939b62cb882e9cd722745c78b930666108c2424e6987760e3c12c8e679b6e2e2a732c23501f60e523e7c40507fa069460a47cd8f9a01e43e74e63873e11345ae498d94362632730c259071d397e12c8d5a9cbb0cfc21f83ee9cb7097c1cb4197944a276c32e819710d9396622386ad1111395e18982c69cab1a04341807a9ca71a5c375855d0bad394622b81190721393e506883898871c4c6214d0d808e3432726c7f91c9711944494e498652391e3fc882e9c8b11ac44a4e4386720cdc5ad4c4b8142312c720c6cf112938ee10f8e3b129d38fe56380a09c7b07642f84da98e161c345e04d719b5235c46ee48e19436238271dcca106b138e625085289c6f1d0c02e872e9c6b20e46b885d69c67114c44d4e31811a04344738a0511f538be19c83589c5b16e465687329c57118c1cb4dff914236da620cc4106fd01b63d7886880d301a40368e2b107637fa715c155016602bc3098706936728644d94d4b8ff622424f2ca1913c91a2e3458b031076352a481ca191205389e251863e9a971a2c58181551c4e1b746a54e278d162c0c034806d1bff20f43474a938e161d946ff468b95d60554034806d15262c2c3458b07113a2134715868f0ec62bdc6f8c5f517e537b665c8b0a832f065c373474d8e261f646f9468b95d62bfc5498b0b0d1619b457988a102aa1d342f48e271bd9258e4c189628e9b1a2c3368af315262c2c4508aff0e9a37c2713c0b3016221c41b387e9105937c64dd8df08e9b02cc0588871105a1d344184a9395fe389c5498c7d98fa214a713cb071c562bcc4518e269c57055405980af1c5317ec3834e279c3e2132712c023019a371a711c02309b6049c2f84877879e120a345c155016602bc034806d10ee1a2c38386869c4322844264e198bae1d0c6fcc9f313811a2e420868a9be302cc0588091012637e46f888309c2f36e4442468b90ee055405980af00d201b4383868a9c1f21a45128a19137e175a57dc0b301621eb43d7882b0fd22bea653c2530ead31de3eb8886936f10e41c748779c2e21dc2fd8aea918b26dc653835a90ef21dc581806d00d2385c304883b0d1921de5778e1700d201b443b86a31616231463b868c9b3b1c343984c878702311c1bf4c778c2a31da472c8e5011931de5698aff1c1e2a4c42948c58c0e385a43bce1715de168c6438b0b1b3a214444e8aff160e19f4573861515a625ac05980b1015e20c46fc88770fae122421c888d1466231450c80dd137e2b6c6ee8c7715bd36766438b0b1c2e36746c4cd891c1f0e941d58adf18ee2b6a6cec3990c822c1c44e8e0e98fb0e646ce8c7d15b5321e70c8c869c3f2a4c57f4e198732367456d8c7d1c2e01a4036868d0c163614569489988b2226270bc06900da170c3434a93816602c43b08a929c13341c37349dd93be27726efc0230302371a0aac15515fd37662d18ddc9b2f256437348cd816202bc22c83bf09151e4e206886c82ab1e4c6cb8ddf1bb22bac0aa8641119935ee231889292b31d744eb48cd816602c405788cd12b2122c447882f13761ddc58149bb8ec221324acc399079626ea466c0b1015e01ac03488cd08a610dc2468d811c2d23366bd8adf15b60cdc58380b1015e122c2448399080e21b450f8d81119a2c0c4ac83d107a6224c56b8ad30fe2041457b823f070535ee05880af08b2122c1cc83bf1377214458147939b2e2c1c6ef8dd915d605543488641016202bc03580691c122c0c4518af315fe19a457785a30f2635ec46689bb138e189c0af8e1915be116424485d901f6387c1d984369c3f02440358893080a1fac1cb8e1b841e0b1a70cc5a31c32386a6bdc399016602c450f8e1f15b635ec3d6896b1061387e1cc83c715ae38763b488529c37271c50586271072057c19b833f15b632f45714e199c321fc43f58af70e262bea70cc399016602c4700c82f12d71d8442947938d2202cc05880af0916123421c888f08a61164203882d15c62b7c3d6833f10de287c466896b138e282c1f6862510720a743c985070f562bea600c013180224626efcdd902aa024c04786d90cd21b6a6ecc1551bb22c2c7008b071bbe227470b4ddf82aa377c70bc83d160538563b0884e9c27092c1ac4e1190221e8a6efc1551bbe2b7c42880af015a0e641cf83a515b62b4c2fc80f102b9383e05880af0916123421c8407111238361ab886c9c1721a46f4c3571109377e6ec8e01160e38245818b0b113a05542e185c9108a2b6c6ef884f016602b46f44e09907a0552703c6e710da) (ReplayFast.packedGroup 6 0x294405040438066010a50cc0371d49014e0198052809b0294026404f814a013a026c03b0099013e01d804e81432924050401f803e028200ec01d0141006e00d80a0804f2b0c0134a17955e009a50acaab004d284e551802694232b2c0134a0f956e009a505cac7004d28265678026940b2afc01349df953e009a4e9ca97004d273655d802693932a6c01349c7954e009a4c0cab3004d025e04b8026812b025401340498092009a023c047004d010e0218026813302640134045808a009a033c98100cd004e4c0801292272604489408d93a6023245dc9d3117526764e9899c923f274c48f48fd93a623f246dca0511b522fe50288be916f281445b499b940a266a48bca17122d22ce50b88b291f3285c47c48f1942e23c2469ca1711a5265e50e8996927f287449f4929943a24a2477ca1d11dd16b650d85ac92f7286c4bd493d943624f247aca1b11e9249e50c892691d3286447449c39446393a48aca23122926b651189c892db288c4b64925945e24924c1ca2f138d239e4c188e6833f260c0cf4973930625ca484c983121126ae4ef89cc9353277c4e142dd94120b72104ca09041120e650a8838928f284c41c4927941e20e2492ca0b1071248e50888388b5b26a42d64921935a16b248bc9ab0b590b764a382dc84132494104491592420822474c9230411239e4938208833f245c0cf48df922a067a046c8e90119236e473808c80cf237c03348d991b2019a45fc8db00cd004e45f8012917722ec00948b7916e004a459c8b3002538de3858e369aa7007c6a94c47807a311a61fc03f187d3be64288bba9c47007c7114d578092355a6a4c0b11a9133ce3898cf29d5b0f547564e9b87aa3a6a728c3bd1ca1253e3b2894e98cf0124633410f807a043a18fc0a9063d07a605381e883d7029c0f540e3805a038a111c02f0445044601e8110821b00f40864249807e0922123c03f048d093601f824c898f010426344c980821322258c03109610136015804c8b0f02ac2c3404f8056013a070c02d01c13a961708ea49c0718147014d4f8072353a26fc04909bd1666059859881e700d407940f5806a03d207bc03501ed0cd6058833480a7010c02941fd815e07f2629c04918a5049e022812682530114094412b808a04aa133c04704cd098e0238262825b011409640f9806a03e2119c037046509a6023826884cb011c13244bb807212ea118c037046108b601b822c845f00dc117422b806e08aa73fc0af1cfd3a9e01a8ea69c73151471c4d6b807235aa77bc5fd0bd13b1e028815a9a1f148c31b4a218b1213f2483c90715562b9c2278451014228845c783331a1e1dbc763882e992f13743af4a21971628841cc83d112ae2e42506ca23141a325a510ca21171e0ccc4838453172a2aac573844f08a202845348efb1712163c77b8ef9172222745c98cf91dfb1dec4184efb9142227c5c88e6390762e4a510cb8f14422e2477b8b9110a2241c2268b5d1cc60e945a38b15083a07ec69b4ef9884207e42464ef787a21de4746c61310b92886510839907a2238a510cb8b120e11345ae8a21172620ec4218b91168e1d8c7354a21971628847464ef583ee1232746cdb7172128864838453172a2e3c1998aab15ce113c22880a108721de44fc883f1d1a221c5188a2314423bc43d688690c82191c5c386371de716042b9882e9de320a42ba88309d1b0ccc5558ae7120e113c22880a113f22e2c2298b95089a29a43eb87d910522e343e18c65046209a41494e798a461ff43d14e6980a2140a62fc5230b05312e1ce8c2c920f39e47468e6918961d845558ae7120e2e445c78cdf18be2e52746cb8b18961d8c4838b909d13341c3754e699cf239a24ffca0913fd39a6744841d168e39a45ae89071b3e2e42744cae718961d847448e8d0732238a777c4d50be13a261e8848710ba3ab43098e889ddb17ec2f44eeb888a221a774c05102b9241e1e88e771d5a241c5c24ee782fe0ffa4a8ca1912a13b962d1890a9dc71a8c5c349fb944627ea770c1a1090d3b1e2b8875491c721445c848d79d961f7c04688e3143a235c76387b70f6a019a76fc1cb07fd3b760eb83fe9db7168c5c24ed98b2a1c1276bc0d302753b563e087c300f53b4e15d83fc91c323840464ed185ca0b1a767c6b511293b3634888949d971974764c41510d93b1e4358869082a104c32d80669d8b0c14181837e9d87111c760c69f11113afe06c841506b53af60cd835a91bb019c4e988dc9d771a8c75cc5a30bad3ade419872e9d6b191c5c34eb39052153c4174eb183a2122a757c4bd0bd10df61be813a98bf22744508b931712108c24485971cda07d46a68c5e9d2f07e42444e8f8d6217a2625cc4b07320f4474748af915e004a604c0671812252a4c4ca1713113a4616083fc930f28744c34c4b9cf2312a4dfc5a3143226fc2ec4c4b9cd22d746258e91162a121420e8b47073a241c747c8531721241e7348b5d162a121420e8b47073a0cdc24581e1083e101c0828ae714d21df442e8e970c26012c73f813f080a241c75289df052625847474e919cf23a42756c77d1d57186442e4e9194d21214245842303f62e4c5c48e9117223aa6451884c9d231df47484ea78196068c07b4ea5841a08c2751c05102a53a8610783fc9d3f1f5c74ec4bd0ea93a6e028861902b53a6632388689d2f0cdc14d82990426)) (q (ReplayFast.packedGroup 6 0x2e327aecf691eba3d9a7b7c96306fd3d767ad8f811092017c7bb4e638e161c3459b87fb1671063679b818d1cc63d744448a33146228dc4d988c313ba3dbc7c18f890b46175c2ec8f7d165e3d1c5c84f7d935a323c32185bb0c4a16e437186e7032a02dc24c853101563df27c4cba11eff3d1c5984f7d80823dfc7be8b291f0f0ce44e14f8396663d1c5d74f6f966a3d1c5dd418d9e6e2ddc5b88b8314c62a945a28b7516e6190c444818d0b3a28cc65289ad118637546e786270c4a12b406f80d71f05398e7318f371ed23d9c2cd8f6f16b22ca45a68a5b153a2b644448643146628c451b89b3118626b44ee85b91b9e175c2ec86250dce12bc2568195016e3dfa7b7c8491ede22245df805f16813dbe19c859b146628c44d988c3124e26b464785d71eb6190c31285631ed51c7e38f88951edd3e164c18c551ada1e5a7b7cf371ede2ddc5b88b8314c62a945708b4516ea2dcc321859d031a32944d685b91b9e189c31284ad01be035c7c189a90eba28dc4eb8889110a1b9c0dd8567060a3d2e7a5816c9f07175c2ec8f7d037e270c0b6833b1166243a0c6cb7116ee2dd42ce864315c22a944de89d91462175c2ec86e30dce2224442855d03720c1446088db134e24440c68627139626cc2dc84af0b0d06360dc80bf031a05b27b7cf6f1f0320ec5ab4f7f93c6158c7be89c3068a22cc7b6899911b21d9428887b3145d3df638587111ed93dbe7b78e629ef711047184f7991f223927b7cf671ede3dde41d8b3e9eeb38ec7b9c9c314613dbe79b88491ed2017c7adc83b1779017e2ce83390c863dbc4de89d90bae176437186e70aba017c0dc8f5b07360e9c68c8627139626cc7b589269a3306e40b3816b03d234640864f5b81561574020821f0b3a3dcc38787111ed626bc4dc89830496189c3128e2f02ce05ac2978f5a9ed71c44387870b0082373c06b8f6a9ee702ac10f859d0672249c4a38839139632bc12586270c4a373c71781670a5e03742048f7183d222fc48e4f6f8c86167419c8ca5135a270c64785b91b9e189c312870b0e1e1c4438684af01be037406b81691eda175c3ae89d70dc61b9c2ad899b83d214444cd891c9edb01042b18f6b8992004c4c94f6990762e8a7b3c83b17613d963b58bac9ec70ce4652837b13860d74717870f0e22037c06b8409115623547b0c6551ebf12bc2dc4f558e16270a38fc8950e3d3ce65a68b4b0d262d226f3cb89170e1a4c5c2471f9e6e3d7438f8b9115062eec59e8ac5175e2dfc5ec8ba116aa190c2ce83391bce28cc5188a371366249c4d689dd1eaa373a6f3cb7f0672190c10f8b01158a2c0c5428a831e2e3ce41cc83bd164603746f3471f9eba3cdc6c0871e9e8b1c3c7a24f5d97b63c7c4264f5b8812301238fc71f17222a0c5428b0317762cf45628b01175e2dfc5ec8ba116aa190c2ce83391e723d665198a31146e26cc49389ad13ba3d5e2dd8f558e1e1c4431386e70172063c06e88ab02d23d4e48c81e89e730ce42ce8643043e2224442844308823ce41d38f5313b627644d988c3124e26b42dd85d70e1e1c4431380b90ad62fb27a9c59d0c861b8c373886511b624740f4818d032a3d4631385bb1e9f26cc4e54f3991123d3c4ed89d912a226b479c8e2e9e9f2224220844306721b8c373886503c22fac2438997080e32d4717852d129a260c49286250e1e1c34288471f8e3e3d367a38b2c9e97199c5f5471f9e8e2cd459f8b2f16522cc459983390b46190c7a48a331366249c2dc871f10993d263218a5915ae22143eb884d0ec22cec7a489db1366249c38f85b89e931b8c373858503c2209c243843519f13d1e3b4884c9e8b1c445f64f4397d623bc0704f418b46176279fc8511e7b3cf41d183a916853cf6594839f16553cee1d488509e730f7c3134f379e6e3ce45d386a317313ce634a8699172d3cde5df8ba50d262eca79ac33f06fd3cce15a87a69e632eec3238bae9e5f1b34367801e9e5b15cc2be85029e570b0c3e74f299b6e2e6a793c1050bb93c967928b2b075a2c42792c3a507462c32791c7af16cd3c865df864717653c7e3b48b409e3b07440fe4f1b86260c5c1084f1984ba1d7a78bcb6b16fe38ec5ed4f159b5e2f32789c2c31daa1e92788ced50f453c3e04f85790f5629441624f0d8eda1d52785c049008a17b2095c1db02553c262be84de9b6b1c4c6da4f07976e191c5d54f019e023c163d78bd09e07075c0c14f019d4a2f4277fcda91df71ebc3974ea58e1a1cba727c7af179538ee21f88888dab026c36c46d18daa02743684dc18132025436c4c0f83b604a2567c4b909f92b2e25a84fc958f076c0964abf8412257a524ca49157e21a254bc1550ce22a5a561c12307212afe435840d169a191c5a54abb866a0bac55bc2df0f492ace4c08647141d2abe3ab84eb0ebd2aae01a80390b9d2a9e03b818295470124023875e8bab17541c14a9f8f4629443ea422b841a08aa54dc21f18e12a5e317867514a201ea524ca4910d129c629284a494a31e8c17287aa84570b841154a4996ee191c5ba4a2f843a31a2511c7651c75287644f8dc0804f2a040134a1794da285a50aca691429284e5308a1294232a245084a0f94ea283a505ca85141528265468a08940b29f450249df94ba277a4e9ca5513a5273653c89cc939329644e449c794ca271a4c0ca711301286e2268c0e8143) (ReplayFast.packedGroup 6 0x40064f8811d0c0600142f68bc5097a1d9469240058c0600127fcc6910d32402c5d04fdf978a09943ec801d041e2f3429187aa9fa3097c26e8fe69d8b2c8c5818a8516d60ce41ec84390b6a378444287d71ca20e441c780fb023a04545d0859b0bb226f44e1870d0e162f345e2825f04c201147f385251e1e1e8c43886369bc328cc4618b6b164616d47d38ba1140f166c7ae85d88fcf23044c984c88b6b1a647d38ba0841320ec7fc8851041210e4221843f08822dac5818a85043e16bc8008fd1110a1f5c2da8d2f0fbe2f145e98bcd0f7e1e8c28e8cb510f219e460c8fdf066203e41de84848b6b087c8008fd1110a2c0456283390c3a238404688e5140e23e46f0894d12aa32bc4ee85b50b361f9a2dac3e316022b145f58667011a281c4728b6b15060ce45d085b51d8a018420487e70b3e16840b788b305460fca3f3c9250e1a1c2c3f34ec591c226845f58fd51ef21b8c03185869bc32dac5808a8306723f6c7d1835d200a3b1446a80d701ba2e84257810d0b3637846ea4fd196d62c045628b03150a2a0c19c86910d3a1a645d08ec5129a25541f18caf19ea3ea45918fd10596102460c863b0c6e057c1f982a5179a147465a900310f13f4606e88e511f22fac7ea8f791f96079c2d0811102753b1619c835d0b6b03747e84209843e4004444888706ea1a4434e869f16062a1419c90070b6a25341f182090596102460c83ef183b057c31d42098b6a254c6188955195e33d44a683e317fe2e845808ac515060ce430e900d0f5a253c5e284d51d8a17a42f885bb0c0603ec419859f0b422c8c60e8208a01b1f5c5808ac515060ce430e8ec50b7620cc2cf85a10412102c1f6829d05fe1e944728bcd055622ca104cf7905fe0c0c1048ffe9d8b2e845808ac501ae03747628b228b6b2e843eb8b01158a0ce41ae80d701ba2c8c2da895b1d8b3b145b5900b823a402630185ea85f30be418182788b6b2c045628a8313c63c5c41985b50e661d843b283b91789401e5808ac515060ce432086590caa18ec0af9005129a0f8c1f783f508120bfc60650058c822c045628a831f4638bc7ea840717d621e43f08bcd20071efc5e9500196022b145818a8515060ce45198a3113ca254478b835d1066166c2da80dd17421ccc59187610eca2f4c8008bc49fff22dc459891111ca05bc7ff50018c061354786875b0bd2231c3fa86c7003a3f9a7ffc2ff07e93de64708beb11aa3f5425785c08953167c25485b89d8b0e047628f79021d3ff643286e29ff73fbc1574ff990a22cf2701cadf15a6380c5754ff78e1a2e727fac3d3077e2c427f9c1bf07013fc630085049fdf167c38c89269fdb0ae43d24feb8b3617627f0c59b124d3f6e19c840b01be0d6a7c5cfdb1fc23e2a7f4c1d109113f9e00f801b008d3f961ad818f07dd3f8e7628d6e9fc321047c48b2e9f7b087c385894f0fca3ef27efc87118321e8c3d286330a46149416f82b505722a8c00d8d45019d3f7610f87369fb720ec41e8b92926b0bfc49a4fd98af238e27b1c3751ec60fba02fc05f1f032ca45ab883b1f013d6e4d0858680bf017c7ad8fd797763cec59a4fcf89aa1db47c6c7e90ea93d6e02f8f5a9ec725cc51c405f80be2d045ee8f4990763cec5ed4f17843e3d8a02fcf8d00be3d247e78f169fab196432a8c0a9f470ce47d14fcf9e763d227acc35d1eaf20cc2da87329e2f3c5c5c98bb117b21a547ab88891c7610e47e78b6d164a0efc7d34f578d2a190c2ce8a8715920ce47ac4f179eae3c5c34a8fd29e2f3c5c7e9c83b175d3c5e444843907b220ec5c88f171f9e3f467d48b229f9f190c2ce8339074e03746c589af1372260c125862707be0d6a7e6c9b30b713f2e1d38cab81ba32ac6c54f57867228cc5188a37136626b44ee883b17222a0c5628baf0b3a190c34a8f57124d3f262cf85a111553f1e39985b506b9300660081e89e930ce459f8b2f16661674321869510762cf47e38695111210e42ce8d811e913f1e5198a37136627742dd88510cca1b9c06883991e7a2c340f086031f8b04740ab4fc381ba2c327e0c5ab11653efe3b4884e9f7b1ccc5f5853f18153eee3de8fb980ce280a7dbc3a9109d3ed657a8ab9181917e62fc8fb3823a17aa7d8c7191f5f16a44e14fad83d21bb27d5c23d04722fb27d4c3bd1f4f04741c84fa5909a2f4a7d1c40904360d627d0c5ab0b5205a45f64f9f932a23527cecf3b17b13e6e4b789cb1ada0fb27cccc8b11093e5e32185ba9f2b10fc1c04f938e261f644e18f91946222127c7cddd16d1017e36883d900be3e3641e884116ae3e2e5ec8f3b167d3dde221844118193da619f8f729ecf1ddc5eb4f5d81f60e4279cc16b1809398e20488d88e3f281c3f3418d8156029c375405f8e3e10e40c6805f165a2d145c0883b1e762dfa02fc05f1eba3ce47318f770d262e8479d8b309ebb3da47ad86931ecd2bbe577801f003600744c0405f9eba017c5978b471f133cec5c8405f80be2e845988f3b1691017e7bb805f1f072ca47c0cf4716a9017e02f8e6396663cec5d7405f8672166c321805f167a398c492894713ae26a44d586e710a219942ec8627073e3462731c05f1cc6224202fcf3b00bd3dde59a8bbb1e762d327aec4391eba2cbc5c38b85168e168c19c88911eee270c4ad845916ba0e6c1bf823f17163df665d8b8e9eef1c2c3868b8b0ff6)))) (q (q (q (ReplayFast.packedGroup 6 0x82602f8439088610fc220820912ca2bcc59a8b631ef60e9c58d8751202540564f98922a0272e642cd8b1b16c60efc5788a73156a0ce4206821f2026190432f8661202a28944a888c3124e0d7c388870f01ae22bc47b8beb021a1aac2ec501596360efc5798a7515e229cc55a886b1b5e1eec5db88d511c215641c8838f1ca2045436c86370a4a011412d801ca0270ce43c98a25124e1c2c5da90118c321dc442e4f7b867210347bd8b1b01ba0d6c4a68955049632bc515886b2022166c49287230b7940461df8bb91aa23f2e3bb885c9ef72cd45798af114e62ad42068a9b129a092c3ae8c9f14561e4c435865f0cc21eec46a88e10ea22e642cd88a78d56229a485c6ab121634ba4b2c441087e110c20686570f26289450f8a291366254464f89dd1ef63f2c54c8a5715aa212419c8f8111c22fac4b283b101ba362c1af82191cf93f2e54c8a5715aa110422183391c5e3f6c1ad80d7193e08641108ffc9ef7403c1d383990cae1e4c51489dd143e327c51289511366279422084430672103466b8f811ef62b4454a88e117d6246410f835f01be035c0f48f8b0dce249c34c8f57162e1d8473a4f7b943e327c51489dd1f0228944618951088210fc2218339043e0d7c06b8fcb0d32166c2ec818d007a3dea7e5ce03144a27947e58aad15d22fac30c8f8b10ba249c3b08f569f9728944f28a1f0c0a1d4442e8aa115ba1d847e58beaa01f195c806c793200f2894802c9511535400e5568ae91ff940065688a951ff90826220843f088610e442f83d904122cd456a8a99167a2cac32b8793143e28a464f89dd10a219941cc8b0d0ac21a642dacfa7166108261048441087e110c21c885f07b2195c3c98a1f1452327c4ee900107320ea41d38ac516022dac59185b50ac31b9c44286e303c21584243848b11c20ba448c8437031607a22dac4390b69400632b87931452277450f8c9f144a25444d9844108860ce42068e2f1fb63e8c63a835b042a035c4288ac516023ff62548f818d3a3ff2254c8e109522faa02fc05f1f013f2e7ab8fca9fff1db41dc4ff981b60354254c8d5095222ba7e5cf8b124a1ccc1a288b09f171c4438788ae9a030ef41c880fb023a2d24544c6991fd5017e02f8bbd166a20ec104cf3b1775017e02f8f8b04122cfc5ee8d01164a087c5444e7d8b3e16844574a8981ba0ce41d3861d0cca2f6473e835b12aa33d44a68c9f07c6254c6758b0515922a241f783ed06ea222444381c305fe2e8c348869d17d6199c7e5813b01f618042f54fcb8386079c370816f0b423f2a7efc0bf02212a261d38b0715120f6421c843f16da0efc1c78391046a03ec09d81e1090e122c18e82e9061209e421b8765036606945e3863d0c76097c0ed85791fcd39f610f84090816101c06e83a7150e2c14564833906ba25344aa8c9f195e277473e83751112221c5d1869f0d3a1f5c7bc87e5178e2f547e3c76b077139f65438b05159210e4221843f08822db47bc83bf0d3a219473e84869e2f1d5c6f0c20f0589340659f8b07150e2b2419c861d1bc20e641cd83a916da2f6468087511ca22e8c10f86990b363c5c1ba8a3314622544461892712da0d7c2ec87110e1e0fbc06f80d7116606fc487816e9e2f166c5838a8715122c1456483390872110c220838f072203ec2ec89bd06f6270c1af87110e161c3c06b88af178e3c5c5f54f7b88863dea680cb3f1bc20ea45ec839b16da0e645838a8715122c145648339080e102c20483530ea239445d186990b3634041ba8a331366230c4938dcf0bae1764385870f1faa03ec5e3898f09920e4c78bc26104be15647f34d018b361a6421c84430882121c1c881e101f617644de89a90eba329451b89d71a023de26f0cb3f043e378478b8e2e9bc32cfc4288bd907a60ce44a6837b193e37845d1859b1fbe0dd26f0c3d3160e18146f08751198e2db278bcb3f10a22f641e98b07150e2c1456483391f8e3f7c7fc8ba30c0a1d445b68f17198f256c5188381111203ec6634ff986ea3c5c518475187a618143a8885c9fbf2a1c5828ac9087210fc6f08b6d17460e4434c80fb1e2e26f42ec4fc78c3a2cfc4288bd908160f4c5838a87160a2b2419c88330b36167c2d08ba30c0a21743b08de10ea22db47ef89e1129a3f1a7efcbff07c6327c1bf8889110e3b0c11b869d1ffd1d46728811d0bd617b41c883930d861d4422a801d04c9378621c843f1f4e2db2104cf8b00be08246f04f498b362e926f0cf4916811f9e49289e10e61082619c883b04121f9c59e8f3d07562c346f08e63111228cc51888c3109a36dc3b08b3716763b14598859b0bae270c25e870d0eaa1fa459c4ec5823a0012731c3ab161a1a4434c900b166137861d58b0d07320ce421c8391071e03ec08e811516621a642cd85d9137a26a44e18a370e1621344428b370ec21f5c12f8755099e27223f3c209073220ec1cd83a9074e3b145b58b231ff222245198b03150a1f9c5d0811d1f4e400422a84570fae0e4c7ef8fd104be17c43618fe68fcf2224518896d1466230c4d98b2316022b145818a8515062dac19c83d90b36176449385d701f61c34388870b0e1e2f345e28de10fce02240df81071ed60fbc45986590caa398a6f0c2f501163dac3208e510726097c7f387fd1e1e343a3f3ca33124e1c3c3858b01158a2c0c5b58de10fce115422b85591c7d) (ReplayFast.packedGroup 6 0x2f12810c8851a5e1f5c5e2876d10521d5c3d283090662097c162501d80be0f64104849707522e4421f8b6b074e2c8c3338b01158a0e64220844308720ce4206885f203a27944a888c32042287c5148c9f13ba1584320865b0cba408c30783a917220e9c59183991f4e2e8410f835f01a2173c25383910e6a03ec41985d8a0430e641d483a7172240744618951087e2dac59186670882110c21c8339081a1e4c765886b0cb6408c4eb8c9f20422212811c3a9074e2c8c5808ac515060e647d38ba1043e1eec1af8c0b117e246c5f588f303d2038c2d38e52a043103443587930cb63b2c5c8901d1186254421f8b6b1646199c5808ac515061104221843906723e9c5d0821f0f760d7c60588bf17d623cc2b580e3016e177280ec43f16d62c8c3338b01158a2a0c2208443081a28940cb82a10f2621ac32d89648ccf1a4434c85f91741125e3338497196320f45724497a00a125a47dc69d1f02219432d8f710dd51e2e3c582ae892f18744b78a25146632c44aa8cf5092e401c80f87930cb610344358ecb0c3a23ec80e501f805a00ac000813ca03b2214206886b0f5a10fc80e883d1daf2d741df8ed6a03b1104221901d17d53b5e3eb8d2f17162e3c3b58755104e139442e48fb888210fc22183390d3a1a6437088db17d617dc48888fb18160b441f9816f1fbe3b5a24bd007144a1e4c32d840d10d63b2c41e8496a03b1e4c32d840d10d63b2c4b24497887e18745738a6716ba2c5424b901b8ea22e12658ca25067231d46589007907a2aa2333d0071fae40143334fd79f7e2c02333c3390cce3f5c016802b000231d4800c95519ea04f27ebd0190c3a32c44a98ceb129a28cc4b7840d10d61e4c32d86411d96110422188512002221446b8bcd0f7628cc44287d712de1eb4220843f0886187419c88bf12221e9414e83f302de3f5c0638924a00311042218339081a1a4434e8beb18160b4460e83f2996328cc4b787930cb63b2c2208443067210347178fa311c6085460588dd07e62fac4a2869d055e235c44246679962199c7df8b22996340646589000a033214456250018f26196c206886b1d96187424bc69912de11042218339092e0a846058fa305a225341f9875d02de3ff62d380bf0bb1199e3338fbf1741199e21f84391ffa199c7d48aa09ffb3ea452f4fd7981622fc496894b17d62444697816f063e003410f871d049a09e2471c3391f460d6c45f80b9122205ba333c43f11c6110c2208ecb081a21ac3c9865b0cce0a844b2c7bb1815238e7df8b6a854328cc4ed891b05422faa333c6910bf2238a24bca3313b6244467288db12321a74150c86503d21baa104c61d0672017c2068209177e2a2c5668b0916162d0432b8793144a287c51489b311860f8c4ee900f07360ea41d38b6f17b62c9c3a88ba50b3637546e78f7b124e125c06f82a107de0fb410388b3121e05bc34d81b70dcd0a8615081c9089706ec37342a19b9e037c6ea84971ef6166c19c82a105fa0fcc0b7890f0e2222ca150c44b12fe247c04681e91ca5082619c805f081a08243338a7315e22bcc59a8fd70542021c4b2839b074e2d8c58d87511732166c3569001111125964b288891c0740145194965867210340e18ffd07dd0a867eb8b3515e62bc4539861d0672103470182f512ca0e6c1d38b6316361d445cc859b2032221c5198a31124e33644b6879310d60fbc1f6865f0cc21eb43c5829d054222fc5db8c0712221e940b787a9016a15ec5078e510039406617a8af314ea0ce420687d70fca0bfc5dc8bb507da1dac3aa875712e6097c515886b1ca21eb47f38571104d25965788a730672103480b8965110d405e19c840d05fe0fb47fed00512dd380e7eb8b3515e62bc45398ab50c3a0ce42068e0307360e9c5b18b1b0ea22e642cd8ffd200328cc518892719b225b43c9886b07da197c330878b040e0b4446e8945055d3ff655a8a7315e21034443856d11b602344708911128a01843c9886b0cbe19843dd88d480c30ce45128a1f12a2249c1f183ef07da081c3c882af00c2086c0b780d706bd380e19c840d1c0615b44b2ca331462254466c896d1fb63e8c3c983ef0cbe259467288d49c070ce420688db11c22444701879310d6197c33088d51cc73e8c1688c7398e62532701c339144a287c4a883e312ca0fba333c339081a195c3c98a1f07c6327c1f783ed110e222417f86670cae1e4c50f8c9f11121a7434f8887081a0ce41f183ed05fe0fbc51489dd144a25444d98cd90c3a335c7bd8e0315aa2a6446d8beb122205bc06f835f0b76080473e4e0393663dec444869d0d3e1a4444382ff06ea254430e83391cc60e6c1d38e0315a22a547fe4e039c063dec30e900115422b7446d891102de087c809c0df06bd40067bd861d2002400c5748ffd91b62fac4888ffca00718147d950018ea22ab2731c9b31ef6222434f8691110e0bfc1ba89510c3a0ce47178fdb1f460d6c4b2821501ba243c48890012006250c30282af198e17ac7f7811d154222ca333c69d0d3e199c59e88511cc63cf2333c61d0ccd259619c8fdb06b6035c0b746678cae1e4c512895113660ce42068cd712ca0ea45628b0117d6199c7bd8ffd82de037c1af85bb042a39f27bdc5a101ae16ea4b2c6570f2628944d98cd71452277450f8c9f12a20ce420688511c5e3f6c7d1835b158a2c0410a80d71ff9)) (q (ReplayFast.packedGroup 6 0x238447d89190a763eb2088c05f0222080c5a08663172a125c5a08f212019198e79087931452277450f8983144a26cc5d98acd15162efc19c900f0b3a0e6c1d483a7124e2dbc5ed8b2712861894313816702d605a424e86e70dc607a42ad891913361c6c455420382220f6402f885f0406198c59a8ad515322ccc32389170f2610e42218441144a287c51489b3193e27744718b2f11ea2cd4599869515322b541cc83ab0ac1238e34a83990b3a362c2b046638406044402f839b07520e9c33188e3174e2d8c5dd8b1b107a250c5c488890c9a2742471c91716c22ebc58c883d12861b8447149d186ae1e4a331c203074e0ea41cd81110672017c22184410cc62ad45398af1174e2d8c5dd8b1b107a250c5c4864d0b3a1e4c5128a1f124e260c64f86250c4e22142b3816b1e89198e10183a707520e6c1cc811100be198c41e820307320e6c1d483a700be0444331813f0882110c21c83d910be3cc45628b010f26287c5148c9f13ba1582331c441088610e41ec885f0cc61b843c98a25143e28a44c18c9f13ba274434a888518ea2b94554856098eb1a544d984430672167449386250c4e159c3c7849d02ce266e2dc86e70dc614dc4cd49d195622bb45b08b190ac2250e34890031e6d1b8632b8eb48cc71104221833917222ebc7988ac51602167434a8793144a287c51489271306327c4ee86250c4e22142b3878f093a059c46088db133e247428881e90a5e1ba2101c1110672017c2068663166a2b5452b8a991666191c34a89170f26110c2208a25143e25444c18c9f1c5e0d6c4428851167a080c104c83d165d080e2ce80d7124e189410182088cc7044402f8663174e3be4370883d17111b86326900c8cc7044402f86e1107a198a49ac8e1032a3d4a331c6631f7e2eba48bc6470d2a238e3c9879186ae2222370d00f170e198e323900c8bef14444cf8067151e004a104c567093a2fb2088c20902222d045ca85f7092f0ea424b40bf837e02fc0b745f7841204445ca8b411f7e125e41e8bda85431c2c3b28732822308240888b351712125c1d482a0892f2e247df82a1907a2eea10dc663117e2742088c2090672017c206821b02222cbc56a8a570542125c4448a331462254466c896d0f263b2c43583ef07da196c16888d911e223d41d585f71099199e00e89c88bef199c07185f68ccf02e42fbc72906bd125e47a8f3d07563b5c58642a190a223d2088c339081a0a84088839b07520e9c09f8889146628c44a8896d07de0fb466c8339081a1e4c765886b0cb60b4441e8a8316022364478821f06be02e407141b7803a282a09fc83d16d6199c5914111854204fc41e8110827f0ce42068e528223187419c840d022204fc5128a1f12a20f8c64f8c751c5e3e8c1ad83ef07da0dd44438889042a02e417f869f02de243c48888f11286038c1578791124e245c00589350cca2c0209fc61d067210343c9886b0cb625947eb81b71a0a2a0c6cf8a5e8223187419c840d06de125c5128a1f120625441f18c9f18ea38bc7d1835b07de0fb41ba88871112085405c82ff0d3e05bc487891111e223e44a180e302220abc3c88927122e002c49a80a7014a04fa24bc61d067210343c9886b0cb625947eb85f7036f22245198a31146e25444b689dd18ea0fbc60588e3134602240db84968bef1e4c20686910d321b8468285f714d617e45294d05a0323412150c61d067210345738a6715ca2aa47c482a107360e9c5ae8b150ea22e1434c8375146628c44a888c319b225b43c98ecb10d60fbc32d87bb11aa22fc46c8ce511e63ff4071816f06be06fc10a85dd0bb2126c45942a1867210341508b5d1c06394e7658a25143e25441f18fe49c072b94533861d067210347018889146628c44a8895d19b225b41c0879307de06fc32d88e29c072aa45728a670c3a0ce434c8d05126a2e1466c8b150c0a331a150caa915ca299c30e83391c060dd444482a1126a3b2c6948ebe926b1a7434f8339081a34145128a1f12a20f8c64f835b07de0fb444380d31269341634e869f067210343c9886b0cb625946058beb202e221c5198a3112a225b447183ee92cb0ce473142a1962a2b9c80d421b8412017c10d8b2f054223d641e8b3c91df28a44ee86e6854321441cc83ab165e10fc5958b0d1dae2a6456a8441088610e442f83d90542289450f8a291186327c4ee88850ac2196c32e8fa7166223bc682856b03d217742eb89190b4e23d408648ef8882110c46d88c1123a269c0f484978b0e1baa150cb2f16562c3476b8a9914ae2b5419c840d0f263b2c435865b054222145198a3712a2230c4ee8fa7166225944778c0b05b2125a4b2c8f712362fac0f48e5285433b2c5958b0d1dae2a6452b8ad51f4e2cc44b288f705422fac461856b018717742eb80c302193b5e34886990bf22cc210dc20900be407441e821a892f0d7c81380e28437125c1d38399087e2b9c5ae8b150ea22e1434c8ae514ce10fc8038441088610e419c840d10be0f6476b8a25143e28a44a888c3193e277444285610cb6197447d821b06be409c07188ed11ea2384086856b0bb9409e05b85a70bb123ee60588fb17d53b5e34c843f15ca299c8038441088610343c98ecb10d6196c3d687bb181623dc48d82a117d607a44618ed7146e2774729c6eb1ca615742d3810d0bb93b5e76b8884a04b0cc441850238fb2) (ReplayFast.packedGroup 6 0x24927ebcfd71fbf20ec5ea4fd79ef22cea7e3cc3112453eb601d803f04f7087c13d468b815e02cc34587049f0707ec1de848682ab3e0c05780b302aa1c227cac1fb0bfe37926accd590cda3d4c31d81f50306033467f4f83815e02cc3834f799e762f4a7a9c66d0d621c0a7a2c067134d3c8619c840b20253c5e2fd8bf29df3197475ec41110d93ad646189b31fd604c46e74e059c0a21a2745c31f05aa398e207886a8f6f1edc435410d821a1762729c23f1e691c5e38b82390e89380e34a8b4a9b07167431248ef91de1e4a6bbc9dd0dd1292646988d88f1716742dc4207840e1e2a030c339143e0f8c1f682ff07de28944a88a49011a236c5f58945122201842d08e7d02de08548094d099a521e4a682c3a71aed3406694835a98eb16942eb4a49805a00bc1af49d18f263814371499b8b36175a4b3c60117e5250e4c189d6920715dc29448e391c618da47ac64911e923ee3868bcc91eb059c31348e383ae18f2331c1e911b624722f2c2610ebd158612d838e8ab7068c06580f2893b1d9c42744978672102c75e43df8672102c6c143af853a1e92139c40f10d60b441f641118fc63a2a032c44308822faa02fc11100be2d640328b47107a09ca16ec1d10db10a8e3dd8a2e84eb0cfc7ca427382223e0a101c8890882110c43688690dc63e04207853b1819019656c8a5b169a0f6432b806516961a542ce8203146628c451b8cd9135a2774524886d0c4e189416d853508220f840338927133e12743c485110ab61b8a101cb4b0b3a2d3434a865715b22a7452d83d91112221422184410406292443682db0f7210441ef8c0b0c4e2fac4c189d71f01080e5128a1f1306189c312816b07ce159c7a2892680cb2d3432b8b2900ca080c5aa83af07422d0c1398a31146e33644ee886d10d2398c203840f08223be2139c20316aa2ca403283af07422d0c5a683990cae2b6454e8497144a289c5148a2b13ca26cc4ee8f8104e60dd4443888916921a4434f85e51286238447189a100c6079c2c386ec84e7195c7c089b313ca0e6456c8a9d14b610e4221844117d609cc47a86e7081e078409b821d0f76122c2dd831d1cfa0a8c16e4273953a110c56c844111ca23e45f58903136627941d08b430cae296c34886991692266c47d841101b6079c2dd819f106620dc73e83e91fbe04e413a827311d1125e5948065075e0e845a18b4d04062d5424b8e6311110ebe1018b5500ca0e645a6865715b2296c1d78b430ac228cc5188a371366230c66c89dd10da21a420784111ca62d2434c859b1baa1764373853f02163dc22b0c06516522d3410183af168610fc19f8b0f16aa0e6432b8375110e22245a486910c0a17ac42e80fb0ac228944ae8387047e1dc45a7456190da21a420784111c050ebe5878b550cae2b6452d836f0ac2198c5188cd910da21a42078411075e1ee460589668cc70dd44448b490d22400a2b0c65710be0f6421c84430882125c50f8a29193e2774331420380ca0e645a6865715b2296c5948f3d075a2c3c1018561146628c451b89b3118633644ee884d10da21a43b3840f08222d3c7628b490d32166c6824561961e2d341ba888916921a448054203961e195c56c8a9d10be0f6421c84430882080c50f8a29193e277442685610ece1a645a78ec51691080e220844308722c3c32b8ad9153a296c4368869081e10444e889db1466080a4e8c8c31a0101965a6885116aa019463a8a25143e28ac66c89e51366240c64f8375110e22242b68b490d223ad458789d116860cfc3008cc693a32d345a4869f0d22195c56c8a9d16520dbc1df85e511ca23e44a189d111c72d3434f86571652380c56c8a9d14b6238c2f2c3bf0fae0bd43f28b4f16a61dac42e8755118e17946848ed69d6b400c3028b43067e331a63acb4d165221445aa80650cae2b6454e8a5b10da21a4203840f082231d475a8889146628dc4d9895d13ba1b9c371853b11aa3be45a1833f07023cd409882371f9216ea77cca5b15b2195c371853b1816268c37381e1077e121c22a84571dae15642c34ed795b6006c00f801d13bd3ad65a68b2910a22d5463a865710da1044207886900ca2b6454e8a5b0d3e1a747318b43067e380c4438a33136625741c08f3501fa08dc11d84a89c072d3434c8b490d3a1a7c56c8a9d14b6380c5f587b91815398e5a6869916920efc729cb530c023f2a701c7d70fca2d3c7e38b5298eb2c3c32b886d0822103c434806515b2296c63a8b490d32166c1ba8a33146e26cc46189dd1a0b37542ec86e70a7e22fc48e81b903d131d61e9860510ba1ddc5a940658cae2b6454e8b2910be0f6421c8443087e11045a18497144a287c5148a2b13ca26cc4818c9f13ba198c7c088e1134231d437188f500ca161a47ac6570dce079c54e8ad91f0223d45f54c75953a11042218ad911ca23e421f8b430cae1a4434c8b49133623ec4e8c41101b6079c0cf8fdf0275266e1df8943843a1eec30085e910ba13543b08c69169d23ee54e8ad917d6195c47aca5b18161ee4471cbeb181623847bc84af01aa3fe47c582170e69198e1df8ad9153a2b6c587875116921a642b04497887e2d0c1df8441088610e432b8ad9153a296c1ec886d10d2101c20784110f5a121c24281e10f72302c5f5869d0dce275c64f88851a5e1f5c3ef8b4f16a22d4c3b587a506620cac78b42039f02))) (q (q (ReplayFast.packedGroup 6 0x225285cce1d139142de00c8017002a42d4505839f0032005c00a885315021fc43b189cca16b117400c8017002a225434886c10d961b3c0ed81d114da42d44e9883b107e20f450889df14d22acc83150b5806a00cc1e98152a057037481550ada15642b4859c45d112942b600c8017002a1b2c36790aca15742cc855509d8032005c00a859d0b364272859c019002a005c3fc8026a163114c857c42307f942b64c085a314d942ae0508017003200543fb8026a15310741fe50a7861a0cd2760c4431d81429600c8017002a190433689810b3a16ea29cc5370a723752851c019002e0054386870b140a1fec53c50a1879e3c7284fc59b14d9427650b86c51301426e12b9099864e0c6a84bc8070141425612a8455072942165278a470052220c1828197210a1b9a849c2c10f49424666c908d10d116c64198a4f148e00a432f86610b621cbc39987bb042e36b2847c7691af1423665289c30e4616e2845c72d0b81422653c8fff09aa205c27f508790a2282a842c1bb1819420e22c8cdea0ef00cc01b9076a103165c282507f83ba075c200507d8d7e312283dc893112a1fe43fb90798d82028283bc333053541d63fc87f7014141ce00c8017002a009a838c70f0e2222aa837c8930d9e1b3422d80a0a00340041ae4d918b3603746c88ddca0db1efc3d14cdb99b61b9a835c453112941a600c8017002a1de40135067895e12b46025065924a287a831c59b20c337746128d8aa0bf1ddc013505d8af218f26cec2211b39416e03b80750fa541662ed8df90e8d415e3bb8504a0ab130c2628beca0a710e41ff50518b3a413e3218d8aa09b165c281504b893e137a824c9c312b5411e4f78744a08b069c20150438702307e60f895aa0830ffc1718404a07f072c380503d85f60814156503b87fe100c1888ed0a07327944a88731206f20d41ac50358a6212c27e3cfc70e5d40ce579801d0036283a818c63b0c7e06cc2a3807a9807086460149b7846a26da817c4130f7621aa816c7110676270a810c04118164082815c40d0c9a32a61ad8ca90b7540a60e98126a04315a40e48beaa03b0e0418083829f07034c19e835a95570144280496592ca018402f8aab1f0618548164f839e76103419c83a72056408454d4f15803a007c0224aab80c2017c1ec896510be3e0c21f84391e762dac80e89651e76018402f8f1515562e4280ed01d20593e760fd815c9f1306cc21b4f8392ca1034030833900be3e247ce8f830cca3414810c24b1456165c43587ad20513e0e21f84391f053c56206843f06720f643328d0515062b145808b6b129a092c64f8a2b0b2e1e4c4358f150c82197c33087ad0f761bfc7bb869120413e2602f8f9d205640b43058f88a05b3cec591502b874e181c81550058fd21d5a7cec96510be10fc21c806100be211c7c18aab82aa04bc029812f02aa10342cb9005144a28cc3c9886b0c821eb437f870915561a440fc81f5110a1f5c416832b066201ec25c8acf0b9e15f400d80f29f073e747df8f82a0573efc5c85005874e40127c1cb6b1f062c8a7cec3990752121c0fd8b229a37163c68d496580c2017c4b2883b087e2db44bbc613077e3f2a4b2c06100be25944bb8f9d080e0ce479d8a85160632d42ca87c910822e448148615164540a6682894d2052166c2fd8ba0a05324943858d69178a35663b6882692ef3e7421f843906723cec5428b0316d63e0c59183a710822e4406e821f06ba254c4a68c3112ee2c0c54288790f5a1efc67c894f179a07e45e2870d0912249441188191042166c38287550bc22e824bbc6fb09120cc472a4965887e10e4030833900be356479d8a8516062f644b28407196a1a042ca87c90dfe1c24348847f03f620b459187d712ee34124b2cb6b16062a147c18b23074e03744b2866d10e2395410f8baf06620d742ce8489129a1bf44928d69105940760fd83bd09160ba421b81b31ff7165c3844fe58b2a1c227ebc761115925960aa887919f207e44b24fa3866212227bcc59d0c4d356679d8bd910822e42604c3311059259624488230e110bfe3588d5880c3018459d427384020b3415740619fae017c0308f78842b037409e406184e62b0453f8afd1812018430b860916422e3c1d3821480c32bf453f8ac10d22103480d8215074e2c840fd87031fca19042f48793173e287c35686ab0d46018210ac40d067225945128a1f12a20f8c64f8c7106b63e8c1f683ef110e15b410a80d703860bfc472808d116625147fd4965881a0ce43c9886b0cbe19844b28c0b153625341f18c9f07da0fbc443856d03860bfc5f5501992de28cc80c501b907a2e3a604c613181109ce30982729d171c544934751840a09e2139c40d067229fc57e8aff181222245198a31118633644b6879310d609cc1f781930a8222fc4889005074e0e6c5908b69107a2e3c3268bad017e1d447f58b9e98132bf453f8439087e11045b483bf10ba20f43b0838f171e08d460483a7164207ec245848706120ba419a4c09843e103454d8953049633ac51582790f2621ac16a8e8b0cc2197c604406180c233f280cc3ed0f0e221a80bc0bf1fd5404e0fd8fc4821b166c06b810ca01f198432f8f76a01b287c4c18624a01725cc5154fc5877a3f12803ccaf128d400e0fd87029ff3166c5974fe583f60f4c38384e710b923ae7f28bea8d5f23ac3574fe59f16) (ReplayFast.packedGroup 6 0x43963668894a1c70e640148033006e36dc53c8f4714b209644dd8296a1c3166c2ed50df8c6e43762c087a2a1b72004364889aa1b306ec0de8888a0f7116483d50d7877a047468950d5823a17fc67f50d388c6226a868c09b0251433e18a8264a19b0c5c13250cb81f6344a864c265072d430e0e4805aa16f07d4380509d88b2224a84bc3430b42270a2afc6ed0abe161a83cd079112d36860f08da0a10b12b42dc50798d7e41e2840c64d10d9411e2ce864d0b753e7616084049edf15a43a14ddb9076421a6a8c805212d305e41c823f1edd298618787a494ab0b043d54a4f90762a12523c2c1182d260625688b291931a4c6ee48c58fd6009a1bec0dd118a365201ac777119100a600c8017002a00d454280291f390d8e2ce8d950d46376a014c017002a006401a8a8500524272038c23f208d00a600b8015003200d4542883f13be298419b802913d6092c03889c90736087c1ae80dd047501c600c8017002a0f440384029806a2a14014823b80de2952038c5b1004d01be1e98019002e005430c8fcb004d00a65308017002a00641b18035150a20fc4ef8071151a01bc53c8d5113921dc411d80290f5a1ebc5408a050fd242dc3d2423b807200cc44f8a751502184c8404029866e0e7406e821f06ba25345ff8a6512a228944aa8cf5193e293c5238029130240bc52e88690476105432b865f117e302c48e8beb03d60df42b64d518032005c00a83d10ee641dc01349818032005c00a894d12a22ffc512838310d203ec08286570c9a285c53a89810bfa33fa52ecd0110d501be540806f14b20f442d8c77920ed01be540870b01ba0e7419b80390066087c11f8765129e31b41ae87bb0f7212f44a9894d12aa25443bb89f317fe24944ee85010e8a0dfc2d8859b1aa21f8c43f9084806b0d8c0388a8d006a006400b8015006e01bc52e8843083a28441b68399078e272485fc76918dd42de16087e9216b098c3ab50a384c61d7a037ca6100de428a852c7df11c1428e00c8017002a428c4e441c7888e0e040e38888a13f1ee47ee90898a7a21a2839c0b902d9299622381010701232601c80330b2e17ec282406f80de01c45468a61113a367a037ca61073e0cdc1b18071151a006400b80151422108c53289d315022104534806f119219b48398a749193037400c8017002a21e43df8a7d0e1a01cc2cd8a1710a600e401987610ec64222037ca6901ba006400b80151302167403788790f7e29f43868073928e20e4657824b0b7a0d74395885280df29a400a8019002e26042ce80dd00de01cc34390a5119222b2821c6951112189c21c8ab382be0ffa20cc41912f322fc4bc4a658032005c00a83cf004e0d8c2118033002e00dc199907719ee0a443b7844f04d10d8e5308071151a006400b801514ca0d8c50890431416210c4ef909f073e295464d8a75216a29641e78ab2a16b005400b80191422282c42189df21470e7c70e509f8032005c00a8a0b14222a341d28017002a006442189df087e0cfc01c8033108229a406e907314ea2a04851837f12b632941bd835d10a61d843b1872b14f216f42cb84ff09aa427a851c033006e08d442987610ed242fa839c8a10cc9410e00a801700320d8c7cec83b142118263858e3486c729940388a6106c6182452e8f9d107e2a127ceca6100e22a3465c8399074a2954559c6151f3918265468019002e005455986091972282a304cab3081a2a3421f833f0032005c00a90730bfa182430b8a6d14d2274c08280dd208541ce546843f0032005c00a9073004e006400b801507a227241e989d315660cfc42c8a9b129a2ffc1c0837f01f6041411a823f142e29e42f588c70eae1af43fa80a0a0e721743bb9072a13b20f450a4f9d806a00cc7ce4ab3806a00cc1cc839d073e295454289178c2e3e721b1c071151a29945308019002e005453a836313be005400c8017087e29d444f89171302103442f8ab30f26195c50a883d1b3e282a559ca75087e0cfc0378019002e01cc00a8a1f19b2327c1f183751c760fbc50b869102be18ec34785c3107a42dc663436380e22a3444f80350032005c00a8037107e282c540836306da0e6445e43638032005c00a883f14160d8c42687610ed241dc52c407194c2006400b8015214642d484e8a11218610e4229845b08ba028436686c90d7e26045598a6d0b4615cc00a801700322844532833f0d22293c52380291e1e29f40388a85107e277c206870d124e3e6a038ca75002a005c00c8a1100e201cc4518a810fa6431e4dd8826a18b228c6cf50c3a146224a860c4930a1d42ee4b18382a13b298484e8019002e0054421883b13be42de1cf8a0aa13b298485190b520de29b43488a4f148e006400b8029002a210c41d88411126277c5058a690872114c22d845d066e427453280a10ab21b2435f8f0f130229d453e86430e1a249c4e189471c6a272c7cd895b195e23d4312840906fe214c6ea850d0a6223643a08991099142d68518890a057167481550ad88ee1c0a225c69b089542ae08585d8a1472984855845d215a42dc85d8a5d0032005c00a90b51416117453a8e4114da225436581d717ee299419f8843108a284453486e11146428c49289af143e21346ea872710d1390622e8e40882f22fc4bc8416a17b05fc85e863ea17f29641998294a17b1e8420250b794c242dc85550bb8d82)) (q (ReplayFast.packedGroup 6 0x39b421c8c7695b720fc56d4d8982061ab42ec48a78eba327c453468b95d61a2c8908b02984f349c823468b95a60d9c5838c270d162c2c44e8d991099309e1b38b070d1637b2516c5250c6d0d9e6138155145a0d9a613cc27016202cc57f88310ec205546c48852a27b141c31b513b921a2b5a89cc1e50dcd0a1e1cb8287072144de0c08402a26b1ebc3984f459e8a161a899c9a30b0d44c6048808f0126195c3268af30d6a2bba897c1810c7944b66dc8886a2571cbc894cc31144e21a2893c39b144544964f189bca2470ce41d38a22a24317f40aa468b95d61aec345511f867e44764e1895b1859446e05880ad046a08fc56b83d10ef20a6288cc5a31ee643aa88bcea104c5445625e8f8ca2272114573511182ba056c064812ca21f1ccc41a835ca21b140c8258504a217113488581a317ed442e03a844d07660db41c783fd07fe083c0d0822d04fe120a884c3331051175641b85d4a19f0e4c8678390a20f008c07a50f785861ea285cc425084e01ea608c79d05de30443e7507b80a613fa7fac3cb1fea36545a15079935628da83bc555036601ea7e0c5a91f8141d60d0818491b726b43128f791112159c0e080b9031e0c1446d88e517d624444598f8b02da0d144e14f4b8c5a18940e081931e9540de4f28951206e1cca837c5970c0e1bfa82ec76f2063095c3ab497b881a104c224897b11a93f9e267875a9fa3201c7cac45b11253cae56f801d0036007c5094f15866620c239bc031005e1cda789c7570eaa133c12f80489e23417431d49d395a6007400f801b13a5182619b860898eb124463a4f0b8ff61d5200ac01520613b5600a8f149cab00547e84dc1802a3f9a6d0c0151e25355600a8f2a812f005404b4cf9802a370265ac0151e212a5e00a8a96812b005404a4045802a011204cc0150131011e00a8046983300547854049802a0122551c0151545305600a8e548f9f00543e74c03802a3b52546c0151aa92a1600a8cf89503005465a4a7d802a306203dc01500f529d600a8c148f8f00543e34a698366069c2004a618d46221252cc1a50305293e0d681fc945f1a64371413b895e12b460140378e1600dc01a80a1027521562cb876d09fd06f62ed85690bb100d66348a2f006904ee7d58beb04f20b5460540a1847a0be43a2406f820617640de813a807317646d0813a806f087401ac217180900ce1dd844d1cc100a600a8047008a0cdc19c8a131c56271a00cc21906760d7200bc45904e100560148a81002a0eec42a4015802e005400c803714c2282c42189df006627343b18d79139100ce01b8a4f005200d452c8a8d006e01bc01c80330032005c00a88a1150229d42cb876d108613fc28289df09a6181c30a8a6913a6166c1d580dd150a1fd43f48753014229f422b870d072e01cc0e983391436271a542c017002a006401b8a59151a01bc42189df114229d401980391502165c282861513a60eac7368333217129660148a5921062a0252cca59005241ec5404a59805200d42e88019002e005453a8a611416296454083bd077634ec22c8c0f11260e5c3fc826494b301bc4508a5894c320ec01b4a59a1ee2a3201bc015002e0064508806f005200dc546889d113e2a14540897714e916c63098fca806f006400b8015004e00dc53a907b005100de0148459002a005c00c8a1100de228c5428a81077e16c41c78a61072100d603780290032005c00a8a17006a29d454080371422228c44f8a85151a0efc22c910720ea224a01bc0150032005c50b8a81006a29d403780291076282c4508a8d1a761b3c83a906e806b006400b8015004e01bc01480330032005c00a8f9513a600d452c83bb0b6241dc5058761006e1164546889d2212284201bc01700320054014803514b20eec8838033006e0ccc14882550b62282c037910b14222274546907520f1442e00b8019002a00a401a8a59077600cc2d88a0b20ee1d847ca89d32213210c45689dea20f00a422b9105824a0e4201ac019002a005c01a8a0b0032005400b803300523e544e99103875a3872880c77910b934266848c70a1271ffc84950ff8ff6224a87ec1d3025143ee40b870484771dbc486406f80de08ec0148019002e00541df83bb14163efc4e450f98b461a4c2eb50e382061a947f550cd8672288a843c6a91111376e20a80d906c135463558d2e80df00a403790e315192986449889503b6354242ac77b20ed01be00c8017002a01bc013460d94c20992037c23b0032005c00a860d00de421a306cddb0052006400b801513a643344e3844d1a2603ec306885494db07d4245460d8032005c00a883f1f96277c30686130c0229a453a8a6d0cae2a246128d94a19b376c11d8019002e00548668a85107e3f2c4ef860d0c26180419c840d14d229d4536865706f9376e11d8019002e00546ed8a10a1ef00a4871c4591a76438c0ed8390a1eb10e444450e38052116469d838f11260c5c87150f3830618ea530c31714c143be2d190eea1e31f64443485590aa282a877c6a30bb143b62c7882694f303ec53c50eb8d46222253cc4390721215611d802910aa36dc3b48a791cc22962874c5a30d261762866c23b10a1354600b8d512199438e2c080a0a0d3195c6ea423b802e005400c90e3150a20fc4ef906913920e9c11d5069a1c62a1400c8017002a41a4013839920ed439e29187ed0f45) (ReplayFast.packedGroup 6 0x15bc2a18598a2d335ac31f8637034e1544347516584aa0e3a3e7c06905821f3a8afc83b22be2ef45e3870b160a2b2441f8b57107a2e4c7ef9169112622542c087f90d2245cc8b38ba303b6074436581d70b362ec4321917d22ca20e44a3824b195e362c6e78dd51ef62c9406880df027618641ac839902ad459641d916703ae076c41f8b57066e0ce45b68b8122ca0e448bfc3c3080a083c132517d8b36101c1ff8b810672270c4a38487137a32bc1df83d31fea37745925169907e20ec5ab884908b2446c41e8b9322d2224418c87f708ba459a8b4c33708721c2c34881dd08b6459c2ac86cd1746166c41c860912c6130c8b44c878b3638d441c84c50986258c643517b83b645528bcc46922e145de3669175900222428b9c83b112a43943679166a2e3200c4495169866e2c145648a87190e2a441cd9169167d45be18c880ca2db1b348b5c4d10bd145a67568b24a2bf20ec8b4916b11220c6422e915f22cd00e619b859b020a03741ce8c2d12b625846528cf5135216ec3208038983f307c616516b90761afc0ee845b22cd45a641d8893112a1afc36091670ff22f528b3c069003a007c00d8a10a2cb01a441e838f072e0f0c42d8859078a014c607802322c7137c8b0c5010a06152c25d515da2ba30828afc7f717a9457603485fd0d7617ac44885e922b70764629515980a20a6a8abc0510531455618b8dc0a2a704942f54dc180d23702797c0690d9e3cbc00e801b1e56011c0228396a2a3057c202496586922592030c87b00c13bfe1a491509b230cdc6c84d9d8f023bfa405c7b31b39202603481a300f51a26404809f10151a1634280770d1125ee20a897a821b0374086496584d6259209dc02f02754156020905480c30d24030515190f6017a7d5c03f1f5540ae19c902a9b230e746c84663814e198a7daca771f693db624c8f6c9e1f16047874dc38e26370a151c765054541763fa905ca29f1fec3af50958776425281ac4932069081e16882069bc30c3c6f05029819a40a28a6c4a709f5452e28085710a094526034801d0036007c4e651479a3e450a87ec0cd21f9450e034801b003e0074551511b96da20ec5b54d0d80d234326e0c01d1b81444e5c98bdd15122e8a85dc90913713f7632b8caa9d6f222421c8cca9c3f0cfc1c14df7876611641c74ded887e3cd26e2c6950c8e1b8a6c7ce390c6d3596231838e9a1704741db839298fb228c4dd4c4b913e21a252ec40d14b92f8606e839d06b52c2e34e8d2e960f10344354b038baa3772058c337217627da034c069016220ec0344af38736087c7ee8ca11c5d2b9e106822c898322cc260874280d70b0c3d24069960601ac5858e1f16062b9c58380691d522bca57fca2510d52b9e5738b0295a732944f18ad295f709441c74af7879a183c0788ee895d7210c6bc8ed695cf01ac63e8b0a816302c457f4ae38c6a0ffa466c7eb0167114c44940b18eee01ac58580b3016223344174adf914636da56bc59b20b12b4e75b85b8815f009425d40ad866e0e0a051c3ad10a5024e22c8d5a81231fc4685408f8fca316c180913e80d7024c048808f015a3b5c0518b0300d22bcc450866515a6213405680a3160601ac3b0876915ae0f3c6c78dc4815b444c4218b0701462c0c0348af31142195c57f80ad146233644268db710d21d8457d8af6815b028c581806915e622844218b07016202bc056841d15be36042414adf81462c0c0348af311422bfc21c8c5b06ea2b9a056c06910862c1c57980a3160622845718adf17c21f5c50e8aeb015a21325f0c0a3160601a457988a1109a36dc5f08af695c701a457980a3160622845718aff17ea0bdc573c7d715d636dc7ff8af695230cdc6254935804603ca051cae700d22bcc54880a31aca2bdc41d8b07113e37b432b8869144a287c51489b3193e27746fb8aeb0d320dd450e8dcf0dce3e0422583051d6a24d26b2cd65228601a45798091011e024c32b8aff228e0e641e583bf07a20f4c76b8adf15ae2b4c19b821f22361d946fa8c6b227d451e0348af3113e02c4057848b091a10e420391459c1a221a8a1c0b301621f5c57f91418eee20ba89dc65710d1383e34c859b0cae383a6ddd0572096140a5f0c7610ed244ea056c76100d602b45f08b0322822bdc3b28ad7078636ec6c7cd8f046145065f08df716052f863b087690ec62b5c5f08af6815b1d8405880ad107e2c0c3b4876315ae2bdc1da8d60a27f1c2c3a2513184be448611982109bdb2bfc3b58afa9b33230c7f54d8f816202b414d820b0531361614d8299041608c26b2c83b160d2b9e41e8ae69a930c0c5f541558042060a034c06915ce181c0aa4c7791122b6e0e285d88d17198443643678c4a21a428387ad0f4501a6034861502a901a6569806906ce2c1c3458b03113a2c2c6c2896b00d20d9c583868b160622745858aff016239b4466c7eb1a911a2e309815480d331dc5858ad300d22c0c6c2885080d331dc585868b0b362b4c1b38b07016602bc03487050d2244c456d89bd1bba233456f4adb994a365456d4c7782aa35943098c769acb1a2c05980af1aca1c1434881550b3628cc4d988c30bb2175c25e86130b362b4c05980ad1606214442681330ec2363c2de4d6586ce2c1c05880af0c8201a45818d99146233644288d6510d936660348c7796062bfc05880af10a221341cc87610916))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d0e42c848a826320fc41d8b5720f62d64098889f169a47348da419580d21bdc0fc8c03105904c641f883b16ae41ec5ac91cb0d220ddc5a88869143e327c444843902622d348e191dc826320fc41d8b5720f62d6434891cb10d2287c64f8889087204c45a4837716a220f45a386dd032a16745a586c30d8e3b5c3e78b451c76017c5a18bfd84aa356a0cac83f10762d5c8e58869143e327c51489dd144a26cc0ca40c5818a05b20cac83f20f62d64348888511120c148e58ad9107a2d1c54e86e31f021b9c2dc853721b22ff2098c83f10762d5c83d8b5923961a4456c883d168e2a742cd91a5169a227c6258a25143e28a44d988c3193e229c4ee8dcf151228741ba86e7204e07140988305032a3d0a83dc83f06ee2d448dd889318ae1f0483d51419d6a1b9a83dc0690eee077441f837716a220f4229845b1dae15f42b98ef31e1e11d4199802510ba12ec30c907a9f2b166c2ce8b490d8a2d2a62bc1dd107e0ddc5a887a30f4a15e41888ed686ef20fc1bb8c5723961a445a9883b16ae1ebc386883d168e3e545a491410fae1fc42c087f9111e2d3c76b81d122a221bc20384890666121c5948765236d454641f8c5706ee16045a987f91dae1b2c5a5888f0fae20ec5ab87af0e1a289c50f89ff22a2468614e8796a28320fc1bb8c57112607748df8069107e315c5a98781107615f42b991410eee209c175905b00f6154c27d84ff0c320ccc0294f95907e0ddc62b8b530d9a1b3c76b8e038ff23e5262bc83f16a60ddc44891a111290dde41f883b16ae1ebc3c0883d168e2d648ea83771692476c5a68657113e1a648e78e0f0fae12f48d8437786ee475441f8b530c0217ac2f484d11dae073462b8cc91699315e8ea86010bd620fc1bb85e909a23b5c0e98b5917e62d3c3ec883b16ae20f45a38657113e473c701863f0c76141c3208c5918ae01b28efc253052d4266090817d019d0dde1bb883f10762d5c3d78b59107a2d1c8ed8b4d0cae312c50f8c9f14522d4c7138b4f0fb2426450e86011691389e7ff8e271e19426641f8b5906ee20ec5ab87af107a2d1c8ed8b4d0cae312c50f8c9f144e27fc51289f1113e026c8ea87d921e2316450e91cf0872141c5a486950bd217ac5a584cd0c6e18fc0d380cd0d1e4644024807921310dde41f883b16ae1ebc5ac883d168e476c5a686571896287c64f8a2713fe28944f8889f05ea47545a9870d15b2296c54e87d70fea1e5c50e8b4f169243c48e781c90d3a18045f588e50bd224bc25e8dc319e61d9410282471cfa0ddc8ca51db907e2d4c8ea883d234d475e7ff8b52a3ab01a441f8b5916a61e0441d91d523ae1f645a7876b0eae1d548e491db013641746af830f0612477c414882f1d66416c37b807b05e212228efc57d107e2d6441d8b57169a1b6436b889f09b6017c4ef893b1689476e41f91d70fb22d3c8ea8b530ed61d548e5883b16ae1ebc8ee8b4d189628a47ff8e26a3af472c348883f10762d5c8ed91d723bb20fc8d291cd16921ae476b51dba3aa472c348883f10762d5c04d91cf113e46d45a651d984c21d5a8ead1cb0d2220fc41d8b570fae47548ebcb4d113e473a8eac5810fae472c348883f10762d5c3d7870d107a2d1c8d291cd16923b5c358830d06260c645a5859d22a2287c437840707fa12145a283bf16860cfc8e9c43f23a3270c518888ca2a320f441f8b470b3a472c348883b16ae1ebc3868ad914b62a744c18f8522a23de28e5c83f10762d5c41e8b470cae472a8e7cde900d9473641f91a50d7a2d228e5cb4d0c9a46945a586b1169147260ee87570eaa471e2be8d0ca37b20fc41d8b57107a2d1c320864d0c6e2d2a8d8c83f237a46c45a751bd96a21f644488b58a1330af441f889b16b2426410891b9046a093c5a791bd1b694266105909904653046034818102f205fc291851d0a4a3b5c03d89df057e30443d283191e360bb41fe51c58d5a22240e285de982301a4292851d02f2060403d8c11012d470e034883f0f9e2d1471d8b43077e0e3c1878309090a122c0d58a74a38320f441f8b4710762d5c326886900da42043d68b51080e2d4c3d283071052216424251bf88b63b5a8dec765165135be64f89831112221431283050ace35ba8ddc83f16a546e612e8210a35f01b45a887e916a545468a88b44a357160436087f91dad46962e8883f107a46ac8d291b50b023b5c8d791aca36f166c1df83d307a22d0c5878b29047e37746fc8744a35b01a43098b530eee165c7e583d307a2014c6dd51a580d2184c0e891ad16a63fec3bb85971f960f4c8d251b5907e46ce034861316a61ddc7e58e6d07a60f4419580531e5a3b5a8d8c7550ed62d4a77dc70d1df546be3fa8b52a35b07740e88b5307a232da8d5c83f107a469c5a951a993c6329439788610b71469e03487770b2e184c7e586ff07a60f448d2c05320ae140c24f8d4ea34711dc38351a1863220fc3fb919f88ba3b5a8cecb45067e2d0a713c069107e20f45a38b490b3626a425e85d70d221a643498b5916962d4c44888950fe21fdc62984df03aa389a8cdc5470a51466634986e2a32f166c8cad06510d1464e10f8b2ca32318fc31b81a70305463e03a868ea31b03340c1518b80d222548ad8890a31301a400d8ed4a30f1b845c4864d174d461627184e90aad460e15e83fca30345cc31f8637034e45f62a6868ea2e7) (ReplayFast.packedGroup 6 0x2d5441787050666472459484870ed2364a0f7c0691052209c1988595182a2a0443c4131907e20f441d8b5706ee2d440988b5312fa2d6445881ee8243048404a41ef907e2d4c147876b06ee2d443f487571f1a112c417830903de134c76b41ef80d220fc5a9837716a20a3c3f4876b0896209c60187c306061d5c7c6813112fa2d640f78b4b02e618fc31d801509461e7c33781b108062d345a286991692426404a825300bd07be351869516922d342fe81ef0e0d112e0348303107e2d4c147876b06ee2d443f487571f1a04c44be8b590ae230443e18c03198e31741878de11dae05c431f8b4b0d46112a663c069107e0ddc5a88b530f82300c147876b1f1a15c409884a30a4e331c31d817302ee3b5c6af89de998f01a441f8b5306ee2d4460187ad051e1fa441d8b570c8219bc4348b4d1c4e28a2608c069107e2d4c147876b06ee2d447c685710fd21d5c09887a30f4a20a42518543061e083c16f8de10a4e3b5c04a807b182218ec00a81b107fe1e860ec80ce860720fc5a9828f06ee2d443f4830308973ffc5a44303907e04c45a9883d168e20ec5ab83030cae1e82181c83f06ee2d440988b5312fa2d6441d8b57051e1dac7c684bd107a2d1c2cd85d7118628cc4448439110a26f466c8ca50fd22b6452d8a9d1d4e4242147c83f10762d5c1bb8b5102622d4c4be8b5915b2296c41e8b47153a2d3c1818b49198e0a3c32b8dbb06ea28746a887e51e8a2764517844b1182269c2c387b90a72349c4344f45907e0c0c5a4837716a204c45a9897d16b20a3c41d8b57107a2d1c52d8ad9169e331c6dd8a1d0fae0dd421c86990cae166c3858a9d194a33644e18ea79baa373c434886d095a236c3d6840707b62d2c3d18b4518220ffa6ddc6570d32166c5198a31146e26cc4618cd913ba37546e785d710d221b451784af033213143dd8f44999320bc41485850f5a3814371428f80d20c0c41f8b5302620ddc5a88b4d0eee184c2cb885d0dfe1c1c0d68c03104e20c46c187ed1dae07cc6dd8069051e014a663c83f06ee2d440988b5312fa2d6441d8b57234a227c5a64303907e0ddc5a8813116a625f45ac883b16ae20f418188b1913e1e868d38b4c860720fc1bb8b5102622d4c4be8b59169e1c2c41d8b5715b2296c41e8b47153a18043bb85eb0bd203ec26884cd198e1e844588ed7036a04940e9812103b22d0c2028c19168a07fc18148b180d2180441f8b530eee04c42f484d1099a331c3d0837716a21fbc3d287ab0f861f0429388b1168a304400a8402916301a441f837716a218045a98777026217a426884cd198e1e843f787ab0f4a1f042938c0305ea17ac4be8b590e1620ec5ab8ad914b620f45a38a9d199218ec320866f10d22d345128a1f145226cc64f89dd1d823e045f588b103fe0d144ef8123168610fc7b448b19cfa46542dc834711613326034883f02622d4c1bb8b5112fa18043f787a518061eac2f484d1099a1f042938cc90f8617ac06690291832096c108823307863f2a664c83d107e46dc31d8ea7034246c4664805ea36f19bc0d681b100be46c61ea8ee89ed303ec41f837716a204c45a9897d16b21c2c41d8b5715b2296c41e8b47016a033431d86410cde21a48ca8b4d144a287c2cf895d193e0e1c2b68ec3187d1e8609885eb107e0ddc5a88b530f4246c476b82c1057e0c1c5a289df024603345a1833f1ed21e7c41451b1826217ac07d883f06ee2d445a9897d16b21c2c41d8b5715b2296c41e8b47153a06d409281d302422d0c60c81ff05862d14181c43f067e0c0c320864d0c762d2a181c869232a289450f85a10b3e257464f88b3070e221c2b6830311c93da641f81310e1620ec5ab883d168e46f431f91b123291e8609885eb107e0ddc5a88b5312fa2d6441d8b570fae360c3d08ed7237a049409088691686306450f82c3193e2fd45a24cc7826218042f484cd09a217ac41f837716a22d4c4be8b590e1620f45a387ad198e1e8c3d487d71b063b5c09281d302422d0c31f8c1916960b0c2ce8b451ed22fd2663c601107e2d4c8db8cc71f9546de09886010bd213442f580fb107e0ddc5a88b5312fa2d643eb8d830f423b5c09281d303b22d0c2028b45087e0cfc5fa8a3312ba0e041cc8fca998f01a441f837716a21eb43d2883b16ae1eec3dc81310c0217a426684d10bd62d4c3bb897d16b21c2c56c8a5b107a2d1c54e8399104e20a42c9830705be149c03d8ed7031605cc092812103b2235400a8b4318320ffc0ff8b451f9210fc19f89c3198d46d65188bf4a36316745a55151887e0cfc1c3507b90ae1bfa098c83f02622d4a813c3bf18ad04c641f81310b0220ec5ab837716a2360c76b81d703a207748ee8b4d0fae472c34887eb16b2227c4428a3119b221b4203848907fe0ccc02f8b449b071fbc5a94c5783b607741c84131a2a24774813883f02622d4c3d6907b18ae2d1402f87792211315e034883f06ee2d4409887ad0f4615e48a88ed703ae409c2838c570f4a20ec5ab91cb0d2220f45a383ff0576101c4368a1f1306108403d851d1b062d2a8a8d027107e0ddc5a881310f5a1e945a9907b060e0b045a2915100be1de44145151a04e20fc09887ad18ae41ec5ac869106ee2d448d28b4923861ac45188b4b19b24702813c83f10762d5c0988b530f5a315c1bb8b510f4a41ec5ac889f169a477418381951052)) (q (ReplayFast.packedGroup 6 0x1da459f50779776190c5d7406980d241da00ac06900293b560348ed49cab01a472a4da180d236826aac0691aa932d60348cb4803b01a400e401b80d2006a00fc069003d30560348c14980701a46014d5380d2354a546c06915192a160348a849aaf01a46ab4a8180d22a0253ec06914f9319e0348c6680a701a40294c5380d2314a03dc06900f529d60348a748f8f01a43e3520985b6105a903c59f0b4230fa902c06907fa0ffc15d817900f5480e3b687f32403134c3ac51ff80d2370400d801f003a01243ac51fd8e161d8c39751fb80d219d4338807aa26b1c3489a51f985da08c28fbc3c11f4d06de034801f036d38fe03486c90d9638fa8fac89322aa0e5a8f9cb63047e2ed285cc069217147c617882ef06d947be32b806ca3db01a43b884ff09f6186402951eb80d21f1c3d251e98bd217c43018126a3cf227c89d466780d2007c333515b80d20e4c3ad915b0ead47962bd863f193a18dc8f1c1a7231947865e988a317713b76064812692eb077476e42d3873608fc3b2870b043e1ccc4f089eb13da2ffc465824b227e1d1c1bf8383014209e41ac835d0ad60714169819911c225d28eec31704c5476e01180210976475e03c8230a3ab01a433d867f00f547366dc913ea3971ea43d183130589470e034801d0036007c4e351c186220b1229cca3313b61a6450e889f0cae3b0c6a887e50dc6065c436886917d614e416d8c0aa2030f4488051bf8aee128c29351bd804a148416351b780d2147403d866f02e618ea63dc77518f546c60918396a35f201c44d518d83a646328d5c64d10d1467e0bc8402a0fb1d8c5a74a45823a29124bcc6b922d524e63bd915691170144888428f96a6222c18c828f169204c45aa841b109a1d8442889391dae231c8d5493982622d540ee81d90bd624e43018b0e92730e9422b8b429117222c8cf8b4e91170a3c8eb8b4886e30e945a1428f82622d5420d884d10a224e48cf813116aa25e45ac84390fae2d3c1b88b4d051e2d5c62d8a3119b20c645a987f31dae07740e78b57083604c48d788470c82181c2cb8700851f25e45ac828f16a50dc63eb876102622d544bc8b590872106c34c888b1466230c83e8b5710822d1c2cd8a890ed2175c5a98b29097a1fa43ad8b5104b21c345a18371124d41f64bc8b590872106c3eb8699111628c466c8319235e2d4c32086470fe62d2c76b8d1f83ba075431d493982622d5420d8851109a2d4c49c8b4d23561d840988b551a3e3cf41998e6c9a3f1d843ab84571a3e343249cd07d0f5a04c45aa841b12f22d64426876108721a648cf8b4f23921d5c3aa84bd23622d5c4208b470b3624e28d8c97916b210e420d8375146233644348e990c822d2c31d84d303aa34328cfc41b026236dc5aa507d82622d5420d884d10a22d4c3b0907d233e46ae6db8b4ea33f1d5c3aa83150ae23b5c22b813116aa442479e507d82622d5420d90c692f325e422c8b4292f325e4753813116aa106c1b7884d10a21d8479e8b5320e70ccc7794f9597be21327b4c1fb0e0d3d1649e88d49a3f1d8468f4a5b8c5618940e19072883704c45aa844b16b2106c5ab88a316a62d347b4845d08b641f476b441b88962d648d5841b12f3224418c8b531892467a20dd1ab08962d64447897908362d4a4bcc13116aa1d843b191c9169d106e034844b16b246ac22c8b4310822d1c7ca81dd0d2210e442f8ad914b62a74229845b168a3b5c19f86bf0d922d345a58f450c861eb43df8a8516a2062c3868925124e3f1c4f08f9b095e1cc416b8979083546ae2258b5902622d5444a88930b022d4c3fc87f11dae2d3c0e887632356364c62b51ab82622d543b191ab066630428d5c06902622d543b1848910e62a042c98efd182146966c9838ea1c70c944164f6988962d6444a91ab11253d162258b5902622d5422c845d08b63b5c3fb8c490ae620b441383330ec23042753c45d237d389e44a88b18de61222225c13116aa22744508b5716a62d34147c28f169e09b41cc813112ae2d52136c069116204c45aa828f169e1d8c22586911c4e21e43d687bf150a2d440fc87d9091a121c19984391652223451989e513e231a489f826d10a5389e0348c150de6331e198848c889722c42258069150a21c40fc870510461232225c069116204c45aa828f169e1d8c3858841168e2b6452d88790c8219b460a8b4b06621674246844b090a07ec37d86fd08722c3c18188310fae314c18c85e91dae2d242ac86a3111a386451984c30ef626cc46189f1124e2ca42dd90e3227e02ec7d548b180d204c45aa828f169e1d8c43a88731502165466381fb03ea11cc23f847d161e20c44168e270dfe3a9c5a1838f22aa15ec4584ea782622d543b18d749c4f04c45aa858122aa0e3c5a18d75874a214a663c06915021654439887502622d541478b4f0ec61c14663882d0b02364c245844b06323b5a663c0691502165443a87090e0a21cc0988b55169e1d8c195833308f6304462b8ed70b0215e40f788b189e6155a147c06902622d5414787f50fe63b5c0fa88b106620ccc40c881d182a2ca443c87050ed211ec62b8c119e7a214a458c28f0fea1fcc76b81f50eda165c418887310e212240ee8704889701a40fa848d091621d454081dd1db10dde0fc8d74851f1db4147430380d221c46048c14851f01a40f78873150a21c40fc85970262) (ReplayFast.packedGroup 6 0x4cc698e9330a67710e423486b50d8a4ce43b88bd51b52057c980813116fa390c69a897310714ce63b092c8a66f13843af533586160c64278882ca667393c4355331907e4c32898d13117a54cbe7808bdca64b152c4164ac793ca1cba145c28b158e347c992428b958e347c145801ca65b2f4c5ea9131913a2f5a145d3192262026c18a83110422008418592a5030606940d08075108a08cc145848ca65707e403d5329857a0842993c46508ce0072898d131158e35ac31b81dd264b113c00e53239b522f5c4448a3313ca1cbc990ce4f17a94c7e1fb863ca63b4b6c5ea531b80be4bc45bf531986320c443d25131804a12ec6b5807722614c5e4268cb399662f6a97cc9e1193e22244278bdaa26344c497bc1dd03aa18e2898c02125ed2b1e2538ac725f24b1427984e109e244c429187a324ce18da898c09d013e11b401084390ec23c440c1931300ea068442082c9108a20f4147913126321b0c3599316a63300842f48701262f4bbc9748cb3262a09441dd8ee902520e4a98aceff1e762cb2898c77522614c4e0d18182a6232f54987d2db261b017c5be530b80be2e0297dd2e917b64bec5ee5309969a227c5ac530797ba2f3c70b8bc6a60b21345ec4af3867234d20d4cbcb16fa2f5459d8b690f5e103457940f782b2056c0d480f6a6071c4c3a25301971e166c5cf52ff971a1c4c5c551f3a3e62cd297ecb730b362dc297dc8a3177d4be6563809d1ad6008401284bb00ee4bde0c1863ca5a735ac31e4ac7a5a620f49698841158e15e43b084530d664bbc97486910872222451989e510821d8425390f725de4ba497ac84d1df72f3477d8bd8a5d34bd49748bd8a5eb22744508bbc958f2b1c78881790c6e14542bd856f25e7302403d4cb3979a2f145ec90f119663672978cf3d109d408e8118bcca5a72b1c3bb8ac7004a129c3b084bb1ad601e43b6877b25a54b9e51989e50e654b4e87b809f087218f431b83fb0d221acc36492d3042208cc42192ef25ce2f647108bbca5df2efc5ed8ea917b94bb64268bc4a5d721345ed52e7a5ce2274974c89f17754b9e4448a3325cb2794971c84d25b336745e64ac7958e20f496c42d3866e0b4a970cbdd17461a645de52df976a1a645cd52dd97ae2e7c34c8bb8a5b32b1c01284bb1ad601e43b8877d0c7a0fec96c883f04654b6604f92d8a5b72f5c44f8bb8a5b30844969c44d04cd2b1e78892d30c6a15bc27986ff08a62b1c78892d30aee18d427985e90a46210421c84a70ec22f5472792c117ae2e7c5dc869925a14b5e5d0869917754b5659d8bd31e762d4a969cac71082114c25390f70c6e1acc5ea843925821a443b08e4f25a32f5c5e5870d259f2224659872e958f114c01284a7097635ac03b807909e613d456352cd8cae2ee2563d0f70c6e18f436186b307f60fdc563887917aa4b043488b8f08722f5c57e8bc314fe2e7c5dc8dbb11112b1e3b08775158e08cc965c84325934b047d24ac78d222e3c01084390ec2084412f8ac710f24b044238bd525964b241e4815901a216f42e0859b0cae2e62965c9af136a327c61888891e014b2607a836d07322f4c45e8bb8a58f35ac31b52c58d9218dc961c57b11214b068f08bd4a57f210425d52bd87320e7c1c98f2aa57701ec28e8cb4a5731e943e08c032172467a95bc1d903a6101295ac1d3019a04b2959cbc70c9a2ea221ec07700f210da21dc43b087a2faa958c23d0fba1d12934c01d24d14abe2a585510e114ab619392ab88aa122a954c3330ede0a62953ca7d086619e43368a1b089a05fc2428489077a07f2581c9bd12b62c0a952cf111c7218f2951c7ed0fde4622950cdd50b7216745cb529f896613fc94ec5430949477e11391de9a43165c690529b80a218540ae5299868e249294bc7fb11354a56114836c9e73059c79c5293862a098a948cd6b09fd4a3e36786cd1b814a361c6875ea517006c0135289881a2c1c80583eea50f04741de8394a50b1fe444952838bea45aa940c6bf112149fe1938290a4032014900527d84b231ea93dc4db009149e68aa875a98f3049463c525f89ba115c22a925ea4ef136c3af5275889a0ffa939c259077649c63b7926ca4df2a0443c526da2b6397a935c30b105949a600d801f1411499e2c081dd06320072932c1230be1498e22b8d0d07661154930d1890725497e00e9254a4bb1fcc3fa9188a4b7161441752598fe2225a92bc3b51cc1495626d84dd0036012250bc01f0036007450b5253876a3352928c01b249f0074013524d84c239542f845138a26160c2a584a4a49710bc0fe5249876a4592923ccd91d3149163ab8261228d490e1738334a48320144039188a36f1adc8db4d119a221ba220cd0631bea364432b86590caa088420c523f8ec6334a91ec59b1c6948ee1848334a4730f442428487065a06b403d50a58fc2429291bc3bd1a2548d63b78f14a4671174449523191423bfa917ce4d11261fdc8c4522d8c2a342c08e8fa71ca22904686522b8c9a18aa914c42f085a01ea913c63b0c6e05e428e807aa44b29446f04ed388563b4a911c2590125488617182c883bf07cc235811903bd385e3ec8e171b69487e33f8c02a43b014c27e42bf857e007290dc80711254866210841f00f5485e2848c0ca42b11341c75213856e0ff2908c7ed0fde006a907c7a30f520c4c3f68666a41b1d8c3b48b36a417))) (q (q (ReplayFast.packedGroup 6 0x13c49c3828b03ba1e4498c8be70fda007a3c8c1dd08721d848d98791003d4e1e2328467003e1b243fb8582a7070a2c2e4938298fb077463e538597462d5c5b68a9116494e0e6a7828aa7034c6415d87a50f52148c408537f83b246229bec62f0f461604408537b80be470a9bccb7f0f262d5224ec3a309394dde5a08b591a0a2c9a9bac66f00f54dce5c9859b17454dc65c88b7f179a2e845e28b550b3637543898339200d4dbe5ac936d9af22d029afc09d26bd4dae18c8890a6d3084404b536796a61e4c5be5365964222b45a9535997222e845b58b5500722c8a97bc581003d2316462828b25ee18bc9ac81dd0b92353c0128f0f003d4bde14585c925ed4d8e34c8e0aa6c320049284e5392ba213c5bf8b3d178a394c5b548c585161724462526b863249aa99ed2fb26794d7e04f846ca6a3459c71f92e7803e4d82237d32108dd31f604e81d51c7218fa462c28b0aa2129c6b584e109e2353c011828f18fa18fc41d88c503ba19b453e92e7003e16046049350a5cf19b453e876106320c2c416934d0d220c6418a875f1b520c2c188843915020bcc10992eb25ce22229aec59b1c5927a64f48caf225721345c88dd5174131f61458d4f09e235ac3208439094e1d8463e935d03ba4d7c00f91b30d661ddc3b8931d17aa4c84895535f8c821d843c887770ee22f546d4932122564b6c22a86b116fa4c045b4833f1f8d1e4618583190f2220b45ea479186160c643488641087220b4990932d10d21e445eb535d85164bde6b58d4f00460a3c31f512b9b5244aa63ec023051e18fc462c1dd0d92116c00f446f99b221a45ea428f834e07540c1428ba5ee210423792f71a3e0a3c462935d26aa0a2c9b2446fa5ee347c14788c526ba4d54237828b111e1b2435a8be710824d7c63e9166918b4bdc68f828f08de0a2c5168c37244e0aec42088c50f4a282404b809922ce1d848568d8d036d2316145846f051e30dc91382bb145a23143d252f7851e11bc6b587a907f618f2856c7770ee22042687cd0f00350a3e237828b25ee21049ae828b08de4bdc68f9363108a20f42e2828f215a4d9c787801aa15b11b431b85231a1a470c00d918922ce49a40db8393113a0eec8568efea6cf4d74145846f25ee347c9b193658ec212d404c883d262a21340db5363a6ba0a2c23792f71a3e2fec686801b2312211441e828f036e4af44b553619d5240ca9afd05f141531f600f8c7d20654d7698c846ea5ef35ac97b935926b63c3c31b535b9ad64d029acc3190f454d5e50593151099363e61b8d8f0c6d4d5600d8579225d4d265e78b6d178e1d3459f528986724a229a1c5f10bd218148145317873e2da298ad2fb0d6649a400f801b2686459a97ac80f22854b4e5bf8b5506720fba80fd01f14a54b3e97e8b731bba2c4a7b9cb9116fe2f345d08bc516aa0ce42cd87131ee643c2898cb5300c22df269ac05f170511be14584390ec211bc68f8d35254a06044208d8f0c6e113c229883d0d22129c89886b324d2007c96751318d2244c2968c7d9111944c625392f49b1f38e425080989a6b11bc420846f1a3e0a2c21c8d35262a4b4c2368d8f107a1a4499084a70ec22f5489892d0a5a7347c22a931725a64c5c3488439094e20f49a45353a3262d129a4c76125e94c5e98b84f30c6e4d1671c856f0dfd4c5e21c84a70ec24d1441e931d262d4d165be931d0eea4cd6422805ea62b347c69a9315266a11b299fcb6f073e2d6298ad3151a6a11bc68f828b0872129c3b08455107a4cfc34886b324d2007c00d92cfa2ce06dc502889d0e1a1ebc967533f88de41bc98acd35262a11ba97ad2fb25de222451989e525e94c5641e8439094e1d8497d92ef267e32cc422828f0ef64c5299fd2fb0ec21dbc422933ca63f17a48c4812309ae012296ccb7d14ba2d4a6c7c09f1b1d4b1e0668128a587227496c4efb979e1f645e34d3588de0a2c21c84a70ec24a940af81d51df61b2444786b509e24b0c00f801b2386459c50287af0e1a1cbc4f083e3108a0a3c0148d34a58710e41858469105a20f40af92c1108a2d4c7218b7d17aa393c9444efb8c6e4b0c71c446f9ad611bc9638efaa5a71acc97c4cf9983233e2963d31f10f13bee969846f1ad64bdc270828b0872129c3b084531df64cfc9638691089a4d1400f86b30b024c7499190a38ee6428a9a2c691094e1d843b89323263a1acc945533f851611bc96987771df7114c6b592f708721d84226933f094e1d849638691236649a400d9167036e3cac44e8efb0ef60e8c3335343913a282a99fc63723664be600f928aa5a7113c2374efba5f2213c77d446f9ad64bdc278846f268a4d0c9698aa709e64cfc31b8581269220ec9a8c761269f3e949a6cbd717a64d2e4508bb8a4632df45e9923117714d26416847110f14d0e6b592f726854d166b592f708721d849a292d3154e18dc35991b30eee4d1e3be9330a68b35ac9a1cbf9268318f4553c01f00362a9c25d51b38d221acc97792e9111228c466c884d17222f345ec91ef177511be27884e105160c6418a830b09ea46cc416883b08dd4cfe43c84730e1111be3af877f108621e48fc846f05214cf602f933b909a2dfa8d9c09b1ad618f431b8691063210e42538761266a4cec22a933d0ee21df4991931d107e06a60d491b2a67b10e4253876117aa44c498b831506324cda989c0cb2625) (ReplayFast.packedGroup 6 0x1752462c0c9008917569cb8d6b271618da225c061272e217c2ea828b0ec232cc22586b50d661ac471c863d108213c455384f30efe210c4628fa508361c240fd903f27c2214a88dc43f16f92a9e42f8761097613c4553807709e61dd48c6884326361c240fd8c11207f2dfc88d932f17b5112e030939719661754145876108961dfc27a8841097635ac03b863d269e060c420869110be1b243629323108623148ed8fa5083621e44498407064e0c5c1488399079e214c88d8ba117223644591444ba07e01842ea877510864c345eb9231089540fe030939719661b2471c863d10823f445534d838cae2ed2030d3cb18fa018435b863b09e613c481f40618baa4bdc9e593df05161d849d286b300c21dfc27a925117a64cb49e48d6b108a4edc3d28317109e0e641c793171b054ede187830714324edc14853c98f460c4c3d44061a5ee4f2c9ef93a50d6613842ea932d27921dd49f1801b003a470c9348061108a277a9f1c7ff0f4a0c3c3af53a5a74a4f2a9f0c39f07562c429efcc7d0d6a2fec31b863b09e613c428e87010396068499193cf00f54f765b48e3b16f94f6e15a93db012d4e2e6a784bb1ad601dc03c938aa7b7093c10853d996d22d4c1cf835aa7af4e7404b53d597462e4c5ab8ced16494f4e1cc848aa7a30f3c0ac53cf90060ad43d253cd82fa02529e5c5d526714f2673c8d4f097635ac03c87a911c60afc8e552f78baa0a2c97b48c5a78223129e3c7611f494f165f48b06a5ef4bdc9e1c761270d4bde9c8876125ee4e6a9e0c255071e0e5c1e092c6a77f201c9dec2570ebd4ee678d8f18a737226c9088636a6b7166c7e3532b9ad618dc97bc6b5259148462bd8e388bab4bdc9cb85d5108212ec6b580770c6e18f447187a324223c0a729ce5314654bde9c892f70ec24cac4718d6b0ef613cc9cd935783ea3fea995d2f70baa1d8499587ef24221fb400e926922ce470c505935b113a21143bd805f26ae4e82995d2f70baa1d843d1851d1ad61dec2e2884509e24ee499593bba5f6017a9dccb7f165a2e045a28b83276b0ea463753ad881a0fca995cffb18124caa9cec2bf0f494e2e31e8f030042472a7f6c17302fa3fb403d4d338c6e34cc31e4fed9fda02528cece43233938de1c8838f008a096c8c445d5a5ee0a2c3b085d5272e32cc27984f10ef6210425d8d6b00ee18f48c68e370d621c2443c81fb108611f41c893ad18222dfc5b5932f887e4d62864c43f16b938de2ea9397196613cc42084bb1ad618f403b876d25ee36a43bd84e10d220a2c3b08e37275a43244218c1116aa2a0c5628b0116fe2cf45b58bc517422e44721839b087e321a864d18d0bd938de9cb88411ad618f425d80771e0600840eb918d0bda1b6404f90c89a67075c9894cb38c6e21046b545d5a5ee0a2c2538761273a32cc63e86b109e613c43b6877b1a66175471b8bcd167a2f645b58bc52716367271bc5d5109a1c240fd93b88bab36a45c18bdb174a2f749978f0517922d045b7833f13c208fc1d18fc713da2ffc2ea87469a6736a43588c7d0d22129c9da8d330e1207ec9dc8a83158a2c045bf8bcd167a2f645e28ba125861ebc3ec89e11c6e327c4f68c550986131444687170f2e01941f288af0b4e3f1a9dcc89d167e028e0518b249a67129c63e93b50d224ee45e68bd9178a36743ec8d32a77331f435b86b3277212e47fd81f900f630248aa884f07320e548c692a4a77331f435b86b31c7212ec31e8077231a4c8c195882d22aa0e549dbc399109d4ed65ed8b410e124ece0fd80a3164d4ec66dc888ca75f1fd49c153ad97b62d045b7938d8746214a98dc261072d32ce9ce92f705161d8497d84f309ea13843b6877b271a32cc422931a9967129c6ba92fb1a9e12ec6b592ef00ee18f46598f03231a213c065839902b14e369cd938ca757463431e538d9a9e12ec6b5863d00ee3c0c8c681d7004217b436c809f04ca0e541d9933c9aeb4bec6ba938d19654ea621f8b6aa74f2e0421f8b6ca73b4bdc3bd939d274b31f49d053a397a22f749978be900d94e769ce91689aeb2f6c5b78d75164d4e8627984f10dfd4e7e0be801aa73b1d849cdc84526794e662a8863699672dfc5b5843f19654d0610f8b56a5ef0a2c97b9397108222549428d6b0d961b249a053978ce6353a97bc4f309e24bdc1458761112a4d449cac7f927070cac41653518d921b2c9a853238036060a97bc6b50dfe31f63348d4e918b37048c4839687ef2f0c3ec8bca85170a2c2e488c527064bdc63e849f09420fdc1458551094e1d8427887770ee2114c344932300ea20ec347844f003e4e4e3598582a64710e453e807b02f219bc31f931d0d224c8a9c8c5510b9212ea9c7c31106160bca97bc4a10f524c645f383fb0c7e077497b43f785160fdc4628761271e19b4229934ea71f23141fb876108a64e1a9c6cf25109d4e1e9968fa48f234c844f4872e87ef0fdc2e4828a87ef4e0c25088c505160fdc53e879123670aec3d4479187ee23141458a7d08561dec2789383093e12840128c7d089e302400f88430b0208bc31f83fb23650fde14585510eda23149c184a1093e13c49c3877b09e6129c3b0879122d218fc337817f07f60fdc03d8c071b5246cc109844d1ed24e245ed8bcd167a2f145b58733271701743a653899e4a214a8d9c2f324d6206c2c1801e8f2323149c184a1093e)) (q (ReplayFast.packedGroup 6 0x1847428ae32855283e3bb822b80c20a2c1158fb7141e44849075355a65a1ad4960520f90f250649964a0f851601841158fb7141e44869a885452431283e7428879141e30dc5058a11113a13d45044a0f9d0a2b8c89788e31416284404b88a3262a1ad45074fb78456018414591211f6e483c7db828b00c208ac890941528560a2c0308ae322413ede7db828b00c208ac9aa9120a82b43dc31a940aa6ab4d442a293510c6a101415d842100f53ede115806105163a143bd822b00c24bdc14587611f6e4cae2a29204a41f4d442a293510c6a502c20282bb058201ec0d7802726564d527dbd12f11c6483c5058fb713bd4d4631e83f90f514cae0ed80cea5db1b2c0c08a4726a944861158061244e0aec14590b089eb1fac44d422b80c250c4030932b1fb218f40bc88e304564bb427a935125ee0a2c97d86b3003a0af419583fd083e01ec2a5882d22aa1dec890422b845650c4030422ba5da1dec11552e597a250745ee422ba5ee01849958fd90c7a05e4471941526a236a414584a70ec250cc1fe8ea104560adc994807b0d861acc25c941726824b944268a25179a2eec8f78b90a8673f6431e8179083e01ec25c8846a65701849a8828b26554bb627a806125da50c499652eda82a1dfc27a806126a24bdc145876126561a447ec88e3286650d442083fd1d422e3c50c93290d862f5c6ad8b69109a4bb45aa8bcd17420cdc2cd8f92a86b0184145941526a213d49958fd90ec2238c21194338d22129c5ea8f012666101c1fe82bd003a1acc9644f01944a287c4f28c9f1e024e6e1fb8884a65750bc15b90b1883e0ff227ac4f500c24edc0bf9351051642c43649285003942c6145939a89eb01849db817f26a2505414587610efe13d49cd86c9003a0af485893b702fe4e6c364801d057a0ff4203824f0d6a05e425392c1265612e403d822506420a441cc884f179a50745ec535180c24bdc14587611b1e3f6489788e31416277c04b942526a2213ca189314a6a301846c78fd9225e025c3b086b526a250c62118878a85f18dc31d854502f201eaa16cfd9285744bc0135425808a011c1cc839f072a284aa0ac0610516505473c90930eda5094161801d284f05fc2025425a82a01848499425004e060489793551ad6076c2e680cea84b30dc01354158eda018497b828b284a4a940bf8181284e009c3ba9414a85315f42c0875ea82b4a940bc84b900f60adc1fe842b2829509e9cd86c909c2009c00e88070895509603092f705161d8425d8d6b09c201e43ba912f11c618dc119802728461acc2c092c90ebe108c7505423a652097400e5421856e0842a0fcd91142537a61fb8de8a837225444986c91e362032141c28306354d069a08b3ea8333b3c9605415a65a4b52a09c0970132025497a540f93f61e5aa05c2c308094bde4228d4f09e620fc97b53cba6662f5299cc65717194bde42192f70eda4ce497b84bb00f201841458d6b225e502c20e83fd2796025c16353cb883a0ff4a0a8ea1041a4f2c994540b80c235ac3b6940ea5ef0184421828b1ad644bc3b0940b28264bdca0d863711c61b0ca0c541d9b3a2fa46d7541b9086129c897941321ee4bec6d492ef282e00bc42692ed16022e445ec8ba1179a2eec3ec8dbb14394bde14580611ad61d84421912f2816504c5fc92f72833007415e90a8a82f1ccc42689e917222f6432b8bbaa827282c5088ea9141d50464219338a81712ec03c8061051650443bd940b045a0834854540b8ec201841458d6b108644bc25d941109e2502ca0980771ff610740fd93a107fa03d4359836d090220b41898812a82743dc5058a111b1a2822a08c0611ad6505427084f1225e1dfca08802721ee089c3449393282550560bf86b70c71504e994824f24a1504635a8636a81f44bc87b8026a6534ca400e540b8d6a1bfa0d4c7a327922042030c061107606a29d5ca8917351b5604f86d48353018441e81a8a16f09841c741a9a81601843bb877d281e4c44a0780610ee21df43bb84f3097601dc6b584f11a9e502c14584a70ec242dc9d093ab1c221a240d453ab877e4eac1c8540f907e0182a06cd33254a38e404e93129c234f2486f8e10a817502c41d8060a817018441e828b00c23b3c25d807700f21ddc3be883f112a224c21e86cb214e121424483d303f9502610f935ca80f360c5c55405a3b62e8a966cb8f259a2f526c1cd83178d500e08c9188a803041413a53ff9b722fd280acb7f179a2cf45e28b9116d62e8419f874d0e26166c80a53fd92ca2d529fdcdc123120e529fcc39f16a54fde9969130a7eb033402253f397022ddc32b8b70a7df076c9f753f1a5ae2f6a9f7c1d30c713d267a48b94a7db0cb424450df8a46437a9f5c32305e54da615f9368a7d30afc10853e7808a011c13850dd8a4643729f2cb770d322dca9f1c2e9086d4f7e29193cb8d6618da9b4c7a522aa4da440850b78d6e42da9dbc63b0c7a1b2471c53a5838205ba9cbcb9b1bba2c729c5cb8917322d346768b1aa65f0fcc1f782fd055d4c5e0b9807aa61b2dcc8ed8792a5ef1b2c14588949dc3069477052cf9146459a95fc33f1c6940fe81f8b70a463063457851db9732195c5c2503f881a2d1a78cc48509120f3c73f4cb3867e2daa225d1431e322a8a030c061272e112c04e88e31c72147495f4aa78b3637722ead2cf16b5112e22580611082) (ReplayFast.packedGroup 6 0x18fc01184f309e201743c8c18303961c1a02ec22b0aa2296403091690cde01ec6b58641094e1d848d98da91aea0174996879080bb35d4115855114b235ac03091690cde01ec8d984f309e2190414584a70ec21dec90c8f69066212141cc912b1e860ecc7d19389178a2cf45ec8bcd16d61d3402e92c29f474c144f492e29e8736a44298b91167a2e84a048b549aeb018427984e10bd131367d1807a98731bf42444a69965e08fc5ae446f8fee225a192c049008a17ba16ed21905763a14117833124320bca030c0610ee20b74362822b0aa2018423787770c820a2c253876105ba3b3c36486cb112612ec3be801f064a200c4218da914d10c963478075035a06cca0b42dd84561544030846f0eee0b7414583250cde1bcc03d84bb27d60c8c7a1432590764c7216ec061045618c42a8828b05ba0c9435886c50d861b1c23784f309c21df42f69189187220ec9984c399872313453e4c3998721a3a63ecb3b17aa2df45a98b21043e0e9c6844ae3a4321002192c06110760c92534cb9f16762e3ca048b52864b0c9414580611d9e0b74115855108de1a3c03a81ad03665062192c06110760b74030822b0aa20a2c19286d508de12ec34780250efa1dc403a937d058e29a4998446f907a0182192c2dd00c208ac31786910c82129c3b08c7d27d64f243b893a3273611bc51842dd8eee018616e822b15c619b433c8a7d00c2154414583251aea4d34850c6c90d96486c00f4d758efe2f4c9a58bd70d921b2c00f8321150212248508484864b4f1c16ec28b04562b8c53e806105ba5054192866d0cf2127c2a884f3150212242428f1d029617b2626c42b18990b766ba822b15c619b453e855105162a0419884891e020b726bac22b15c629f403086c90d9613c400f87f921c50b4e1698b6a95c71d84909822b0aa2296486e868f036606b457180610c620a2c25391ad0d8a1b1c1ff8d74a35b08ac52c90dd15c6018432092ef0d921b2c8d652ef894e1d8497d930513d21db497150dd8ec24374909d3551f49437611585510de6018435b8a590516484c914884695c70184012822b0c5e0a2c253876117ce301c86e93c90fae4faca0a801f03a2296457191cb05c60b7c244512b90a62f6a571c6cb0d22190415d8a7d25f64bbc4428a33136644aa52cc5c904550186115828b00c2154425d84a18c6241048fd422b84561284571883b0c6e4bdc11584a1141e2b8c011828b27424d1c9db86cb1e06296403a81a128331df4a0bc489214e224a9a3d3a125ee08ac57193470942008c27884f30c7a3c0c0d08708a82b1b0c363801ea7fb160440753eb8d661adc00f53a1a5ee08ac2508ae3051618f4471817927424fac9fe931ca7d708ac250863d02f2238c571828b27d64ff6364801f26561df49fbc025045e12cc89753eb8456128447192f7141e2b8c14593eb10b24c942599218a6734ce45db53eb8d22007c2c0877d004a4fac1df838f0ee209929f5c49f004a428c5eb84a70ec24e6c51989e5264236a439753a18456128447192f715c60a2c35986b12742007a9e5c1fb164d4e8641e84f10d22008c42b885902621c2499281fb080e303c6899369971e2e7c5b4933d9b222c82995c41d07964c961fe8307090944be90c912f00f54c561958488a5ef1ddc571c22b09422b8c31b52e5a7ee2f5a907c3330776120a571c22b0942008c571920f0c7a238c52c8878a41f4b949aa8ae304561284011828b0c7a238c7818a59241e068490992fa9ee72dfc7b993fd16794b963b092e51f4936965ae8da516294b9697286c909e208ac25088e3272a007a972d3c7051608ac57184a1141e18f40118f030342238c52c84a71aeb1d8490984870eda1dec99e83b3079235d2909c6b309120cac00f505f968e087c5974ae395c6108c43c8ae38456128431e817911c6417c907802509664d5498a832b15c60a2c90c83fca41f4d5436491ad803e13c49ca505f8ec2417c7d25183883e44be15993ea85070acc14182f2a243087c59e505f8456128431e88e302f20a2c82f84b300f642e41fe82b305be3c0400f505f8456128431e88e302f20a2c259877b00f64864012822f20be007c159832505e5417e7808fd985be0ff27dbc2b307f93c062b9858110592b8e1598313264a01ea507c8e321be4f2400f422b851608ac571883b141e1ddc44a93a12639283e030822b25ee0a2c8908fd9225e238c50786c920be007415e8e4d241e0ff26c7cb53173e2e3c9668b6920c62c82507c06104562b8c41d91211fb2238c89792f70516129c3b0905f0ee2283c98e86890d661ac400e82bd07fa48649908da909e612e4957847f0636096c8d6930116d20cdc7e34ae384562b8c7db863695c708ac41d80611b1e2b8c7ec88e304564bdc1458f0123061b2400e8e4d241f1dc4a0d82ed0efa08ca8c1c22b1b1e2b8c20387710d22129c3b08a0f25ca0fdc4428a3119b24f2a780cfd9225e417a6c7cae304560184145883b1e02363c909942e9e033f6489788e31e021b2482f918300393c067ec863d02f2238c34884a70ec21ddca168ea107fa0adc15e807b003a15f42c086b30ebe4c8425c8bd51e024b344344ae3845601841458ae3224230dc31b863b244e05fc17688950eee148c030905f28464da2890ca0f05160184a0a942b04563ede41e8d6a95c701841458ae3265618da571ca0f0516)))) (q (q (q (ReplayFast.packedGroup 6 0x4ffc5bf83f1110644b42608ba11b760dd46978885060a5132260c3f10e1651dc32b8b01158a2a0ca3a86c70d8643743f7939d141602d49db8a33146228dc4f88cd913ba3be403388d9134e301c3f1871709814ede4448e3b08722dac1d98ac2a25b2eec1f88b01150644b45d08dbb1a5e5172896cbbb07e21c2ca3b8c5f276e44b43f18d2f146627c46f9913f16d608d4a22512d97760fc438594770cae2c04541945d146228dc66c89dd1df2019c4d3912ca8bb1c2c5dd94770cae2c045628a83110a22243f2944da8ca289451489e513ba51a29dbcbbb0cae2c045418439111228cc5188a3713e233644ee8ef900ce269c89687e31be6498c5b5512d9776301e2c386e2910726ec5e28b3d17b22e4438581b717760fc49ff8b7f0ec251dc5808ac515061a449f886990d3a1a7c44182af00ee147431f918d282d220e34e8b01158a2a0c21c888328ca10fc5128b6b13e20ecc9db913e855f1c2c15787e5225a08f2157cbeb11ca264415743f185461eec60342af927e1e04605818b1df210443478a25143e18ec4f883e302be513415783f0a7ff10749ff945d17ee0ff428e947902fe0b04873801ea7ff439c9c1c44f08a2437262fc7ed0b1a134462f41b78b2e06dc5bf93ff0d6e1acc86e87ef27054ffe2cb945324521d84a2a945906621f5c3f687ef21ba07d46d98b6b27fe37ca0dbc59728a651740db86b325dd51e687b8181141551de3dc944b180f2fa489d41b7a172301c61b8a2d0c6e282c29182c31a82100c0bf81b6980f3b3c15d8c07226e100c505863321ed51d629292ea8f3f05e43cf5473911210e4a379471a4324812a37c7c10a3a164c25c86710aad51b621c92048ccf006c333546b8f7e14742c986770aad51a637386e321b223844d08587095e14ec397546780be2ddaa32cef91eed3af63308ebca8c7300c97954618fde0cac227819509113b4e7698a7ca8a71f040309452a8bf0ecc26884cd24c62b0c71b423d847a1f9489f545da1724812a2dc5410e5d51662cb945528af1f0c604545580f607e48d654538f8214743358556a11333644f187b9211247f2a28c041007e1d1aa27ca7d244d1a2e20a868a9bf71d842538dfb00b92b9e1708ae6a89b004411c84c70e8d512e25787b90e5d51262b290c0a88f210c59f4f9f910a28c44fd8cd9146627948e791351b3a36bc62c853d05ae06742b18f9f2181126e2b485d30936131aa22c3b3071d510e2a9805ca88307ec690543f8b2e50f62fd86fea87719a483754398b2e17ec3588c091d9e1bfa7dec7e31f7950de22683fca86b087c89a543393f63364036913d18b150be19e9054a85b048ca15c4cd009150869318390a83b27fc51a4c1d983a2bcaa0dc1150089506638a8742a82f17c427585eaa6df1d849b7540996da4e9c61553f7881a0ce41f653ed87520eb458753b7846a0e3a279cb3f17022f1c2798b6d274e27dc1d1823f12c63cd29d0c6ad11194df64228b90a6eb2dfc59e8bcd178a2dac19f874d047e10fc4fb896306fe0e1c1cc83a101f62c8c0fd8cfb02b617fc80a4e65887239929b2cb2d07462d6a9adcd7916ad31068ce8bc5179a2cf45aa8b6b16fe0e6c3a6823f087e31029a7d21924e91e7e90c863d0f3e100a9a3c41f05ca0ff2998d1fb0c754cae3fc832b06354c163648c48a5ef1fdc41652efa632077486e41a98a4a12943d1857f0351204687b82c30422148c3d28317102126c64d88886a5d7133425252e38c7618dc0bc851900f544f6320913ca5870e641c75213830230dc82083ff0c7e47ec76781b30a8e1a3a8d9c17f21c7410487151ad9d9e13da8c7c41f1d425082895c07900ea4104897818117e24372871c01507fd13de38284f70e052fc65f88098a1bb006c0db4fa39d9e489a7a1d3191d213b3e33593749aeb17fc7b44d41a6322f9e3f787ce9527113c98a47b788261eda4a4c8e112920c7a52cc7d91c3127a697d884c939b147c00f479180f2463a279c89d269112763b092ea8517284c4e68a0b093a2722115cbc51b862f32030c05d0ee20a2c030889504550a0e00f817f0c7d08ae11582830cda01743b0876d269d0b4e3ba92d4850701743b0876d270d017602e883b00c20a2c44a8a591ad608ac2a884bb00c2017431f867914fa008c14582830306072c169877f15024fb2169ca591ad608ac2a884bb00c2017431f80230cf20a0c0c181cb0136027453e828b05a62f9c603881b05c61222169c4f110263022141ca591ad608ac2a884bb00c2017431f8a7d09e21384145842b236605fc169877f0d12160c00f832105050b4e52c822b00c2017453e842b07b2217c27984e10c820a2c25387610ef6210c2f483fd05be4a9c24283990f22106c4298ac516022f141698b3c8f2327a4426846f978a2cf45498b5480bb2964030828b00ba3b3c8b4405d80ba296411585510976008c27984f11ad601848b4863f0cde1e4202eca590456154402e877d0eee12ec2788d6b09c2018414591690c7e19bc0bf807b23661a242c1801f26564fda02eca590456154425d802309e613c46b5806122d218fc3378791051608ac2a88a59097601848b4805d184219bc03d8d6b0c7e13cc27884a70ec205fc8d98da908de1dfc9909219120e3da41968d3b090a0f1c9b28b6b17422d5419b935a88df11bc6a0801e80bb08ac2a88a59097601848b4866f1ad6) (ReplayFast.packedGroup 6 0x205440d87ed0fde301c86e8ba103ea166c24684891a420e6421c938308ae2c8c5bf911f16d5028e1bb884106ee02c444e80a325f513ce3059002814719a43b0877b0b2e181c59f80a30e110dde05888a109e60ddc819442b8f7e439c9be88790c7a238c9a893c9086a4c8a1bbc4f31822366c0588843083610ac1bb8a8110e61ac42ca80610aae146478486b70d661a443b0877b243a364c6bc8b2e9b273f9430a859500c2155c28c876126b620b4a29848b22aa46946c9535b880e0cac238847b003600744e98a1727f6507a90ec6f503f648721bbcd9b09e61d8443c882106ee2a126c9c77b0c2a0f5a215d0c3085513ce6088691016222743b092fb178e2e4c35886b30d6e1c2c5d191670b360caca1c8efb1c321dec2cb84bd167e51346c9947309e64d6ca21c3b32452122c37a81fb00a6510c27e5473883a4d6aa26c89d08aa113c2794d938ec2364c24254398162304497d86b3113a1adc8b3832b1b361fbc0ca889d0ec21dec7fd944d167d304605888a128723044819c8432066106a963c79518aa2782819c76120653046a1c8d9b28da18ec42187610ef6165c27b94550dfe07ec0fa87c90bf621e4963847d08e60e44608546f8b362d72a36c7cb086621e2a29c59500c2155c416926b0a2a204a051c1fb0145366e05888a10ec2366c3368843169a40ce3bd8d7916693cce00f90329b37514c31780b1113a1d8497d866f0d661adc3358ecf0de60cc48b3877b28d63ccc27984551b353cce60187ef1e6551ae90c844f09113d664f1837b1eb2270aa32c02101e951761e382290521514e05888a10ec21deca1c866d10862cd46bc8b4ca8731dec058889d0ec22cfc97d9439289b185405154398b2e1dec59f87611ed2028aa19d03d1b450ae615c944ea6fb1474215c7bf24dd0bfe21c843f26fa2daa15cc32f0f7e0bfc21582b8a7ff0eec9f3cafb15864f9a9efcb7706722d328f5c2b523d54f1605580a70dd94df654083bb19ed4cd64228b54a2770864997512d9ca6519287bc333078e48a424250c38b2a514a058c77b0161427e4058be9205d3dce32d87b910d136b689f8301110d282e2e085b901be36b215cc2bb226e0ae45054e6381ea0db2729c7bb1cc5373604c85289b731c140d0863a98bf40bc46a49b7a1ce00743f7939c8573089415c82f293470f3c3d0c1fb09191e7e28e90f688df484c3d0801a85ff14948738d41050506c60d8836c836f05e431f40b193762f1459e80b10f5a06dc3df8bcd0fb20bfc4428a3313ca253c6e642ff836e02c43e58a7d150a1efc4dd8691213e0abe0bc863a836f26ec3b0861d17b206dc5bf82af136e1a44237943b26690abe4dd81b716fe2f64058881510421eb459e8bc516022a0c3b087c318061f040c582af0f3e2eec02f82ff03c24df4385913b0cae51dc1f88a1f1452302c64f89dd13461ba469785868f3f2dfc59e8bc51d9e07e47fd861516460bfc24acb55081a448a17fcb7f085e36cc246848916d60e6421c8e531c750abe0c58b7f167a1a4462f869116fe2f643858b01158a2a0c3b08b9105fe2eec34c869d0d3e51dc1f88f77055d0bfe3489458836f26ec5ec8b3d0ec212544dd80b10f86300c3e081b723f61e7a0dbcbc5167a2f640db818b0f5a1c2c5808ac515061d845c882ff177644ec32b947707e2289450f8a29181627c464f89dd134608f469793fe837706ec37442ff9d9e1e7a0dbc17903161eb43858b01158a2a0c3b0869126622e447d18bbb0d3a1a7c89d947707e2289460589f1047a2faa058c9bb036e36e4058884116fe210c02f8f730bf60bfa84fc8410d222dfc421805f1ee619b4a1f40b193762f146dc8bcd036e2cf43b080b11c2e08fc5b5842310f23e7e53e8331254d02c64dd8db9179a06dc59e8bc50ec21a44211884310f22d5453e866d06624fc4953941716d603ec3a6839b047e02c26dcc1b700c251ac4dd8a81108621e48738b5514fa19b477f8db89b9b210c5aa4db985ba2dfa0dbc9bb167a1d8430e8bd9036e26dc348846f092a2dfc62fc84528764eea24ac61d136e1a445e28bcd0fb21c2c1ec943313de1d3424a49b7978a2f343ec8b0115063e7c4428db9045511be5c88bd9179a1ebc59e8bc50ec2317c5bf846f16aa4f144a7446f8d222a0c5628b01178a2f342378b6b0fb20ecca1989ef146236d44db90f098bf1a445418ac516022f1459e8bcd172211bc3ec870b07b250cc24acbcd178a2c0456289ef146208ac95890f10ad2430a237c7af0e161d344f789e319b2425c6ce944b00da12b43308034836f26ec5ec8061167a06dc5aa821f225a317c2378b7f2776103419c86070cd237342e78a3301a225441af446f937606dc59e8b55225a317ca3785af17b22f143858b0115061d849ef9219177651cc5198a3113ca336423782a31d96427c033898b096212544938337240a11345b553df8cd250ec9ef86b71a82437262fd46f00c21a44a1d805f27e22dfc62f921927063a14a3a8a0b190306049098c81080a1b1c160801aa7ff2fac2c393b7a1b21ba2896c1b7108d37364448dcd12ca2dfa6e6c59728a64864a368888980f165c35885fb2872317c38387ef03ea437216ed38305b906de42281b68983019c60589a70981220e3f184c50e8513065f585871b9906de4dd8bd900c22f143858b3d16022b145418761172206dc5dd865728ee)) (q (ReplayFast.packedGroup 6 0x18dc215918d0a862f3415787d906722e443858b0115061d843bd9417167a4b5c5d0821f0b3648f44e18925098a130c4de89ef146225342ec8db5111a0d7c05b8c06855f1d84382847d08e60e446c9422b80ba028c058876110822e44421841b055e1a441bb887908561eb454282b916fe207c19c8bc5179a1f643858b011506253c4f08c9f13da3154492888d045636d43ca85a10b3e110c2b18faa87131a4435881f9174212242cd843923a10ae60bc863d0af20ae21bbc8430ec229f4336862f0c6221c41988f0105720ddc6c383891b271dec6204d8783ba3fa21c4d0dd08aa122424283bd149d0dde9e492ef1fd2437215cd38307fd0abe02e80b101462f1438588411086106c5c88b01158a1d841578b7f06720ae443c842b0c6e1eb45428bcd0a0e062c3ec879513fa27944938ea50e62168409d42b9855e028c058805d10820ddc421841b14fa0cc415c8bc5179a1f643208b7f06722e443858b0115061d843bd8b3d18820e2496b8ba126e248f42cd84ad098a270c49289ef146226bc6da888d1ef6301e2218faa8713505c6a2811d149e12341c484888573017453e82cb0162028c5e2884110e219e4320884308360abc5bf833910be1e0487382b917221c2c5808a830ec21dec59e821f282e2e849ae859b095e248c4928c31135e253c6e787bd01be3ee215cc3311a8a4a8c8f59188855f017415c8879055e2a1215cc0a3178a02c402e884105722f34421841b17221d8453e8331254e2dac16e881f8ef62cf216ec3370e16087c1cd874d1eb227ba15cc8430f7e10ac873944f057219dc16e43778cda21e440f8377150929be8cf8179102b0c441ff43778cda36e202ec0a301624bec5ec805d06ee1adc35990dd0d622e843488407178a1c2c3b0877b0b2e2cf45378bcd0f5e20545bf8d871b2607ec5918c07108a448c5aa4c0796461f643d78ba10e162c045628a831722166c6038e1913fa289451984c50f2e21bc44682a5201d364e5e286b30d6e43742cb877b167a29bc5e6881516fe0cac35884070ec23fec30384eb202a11542459443073243345aa4d87880e1904334866b10de2e449148a1f0b362d5460bc339124920563ec832b0e161d8420f9219083a4e0c7678b55129e27844f68c551b6a1e543cb82350a0e0a7418d881500c2155a537c77b167a165c35b86b321ba0cac20390c30fde065490c922928c620b45bf8b550cde1eb419c8ffb144618541d38b2286ef017405180b106ee4bea24ac507258d0dde2038bd9178a1c2c5808a830ec21deca1d8b3d17220ddc5e687af0fb212545bf8d87174229bc0fd8b23180e27f45128c59227a21ba603c59b0e16279446189f1124e3a944958d891b6a0d1c2568faa94df50ec5c8877b167a101c27b91ad1a4219042168b2316aa0e9c19c837c892b101c20f841d235a2d540fd821f129e2c8c4f580dd074e29ba1bbd43b1722430c90c922928b22dfc5aa88150fda1fbc19c8c0721ba2e840fa859b09ee34844928641164626bc6ca405d81624bec051805d06ee1adc35990dd06561ac45d0866917b22f143b0877b0b2e181c59e870903f6014c5918195179a1ebc60b8b7f092a4dd41d984550909305e5e287d917b21ebc5918b3d0e161d846c9884516aa253c4f083fd18aa46820cac32b0fde06521bbc0b125f650ec02ec0a317b202c497d8bc50ec20ddc5e687af0fb2305c35886b30d6e43743bd859706562cf402e8b7f202a115424283990766366a02ecb910d622e842cd86b30d222f143858761270612240fc8e19097a487402e8553268e01ea60bc0a317b20ddc5e687af01624bec5e287610ef62cf460b8b7f1b0e405473184f703f62c8c24a80a301624bec2cb8bd906ee305c5bf87610ef6361c80a8e6309ee07e40fa86ff09d640cc1d99003090940ce40d832b0662437403d85150b05400e05892fb0b2e028c5ec8377182e2dfc3b0877b1b0e405473186ff09d613dc0fa81f908f2115486e900300f6514c28a9032a0070ecc31b857b105a47c4989863a9cc72e843bd8b3d179a1ebc5e286411d9e0cc473186fb03f607d40298b23092a0cc42cb8b910ec20ecc242845521ba400c27e805d1ad640ce40a8582a0070cc425e857f045620b44f791f1194a3abe0688dce9cc712346d983991b372d5420690cc9b0f2dfc59e859717b22f343d78bc50bf61c1c7b481f500a62c8c24a85fb26ea517c2f44c178ef62cf42cb8bc5179a1f645ec87af17221c2c5808a830ec2305c27b8c370dfe07ec0fc80f50bf62c8c5d08d930b36361c5aa894f13c227b43ae8925045608f438b8d89285d361e3ec87af0e160ff414e879713fa27944f891350e9a084c6c38b6a982f1dec59e8bd9179a1ebc5e287611d9e0cc460b8ba11b3607ec0fa8b231b26398a656ccad129d398e1fe9347056e0b84030912a9b2710e42268b6b0742364a6cdc48d091234841cc8439089a2c8c5b58d938e9a08fc08289f712c60e1260bcecf0cde1dec59e8597178a1d842fd87071ed207d460b8b55129e27844f68eaf0455305e3bd8053182e0b949a382ef226e11dc7314c1780c2302427e84d118a63edc86e437781462e4405892fb178a1c2c86183770d621acc35b8ba121ba166c19587ef032a1dec246848928d62cf41cc843908aa2dfc5b5833f182d30464ad837e86ef02c497d80a317222f1438590c328b2) (ReplayFast.packedGroup 6 0x520a8c5cb7929022f1a83dd19d150e2b245828b6d167e4b845ab870b0736321a776c40d2611042e5c98b7128fe2e52038c10b107601c276ad0070b7137ee5448b3080e34f4c0388bc29ba310e454841a987360e9c5884071821620f408581a900e2505c300918b0bd101c66fd81a927a6042c3be87610e162df46e880709bf734ec0d4c10b0efa51cc9e9810b0ec246c430981a91bf63bdc25e84e70e0e07ec71bc70b291537ee0d49473233a042c9e9813116fa2f5c9808b3b16d21c2c1cd823f087e3e1c60841a9821646c430983bf03523bb48b58cff099a048c0928ed508aa38da0d4c10b27a646c46fd864103522f526fdc3bf0c2602dca2a807520f61c0c31d858b258e463422a83908353042c09893d328e60efc8d88b7d081a0ce4980870b12464d846188dfb03514d86990937f143e21ba0d4c613016e51545c7930116761c2c41c892704962894682886f16421eb40fd81a90e0e162c9b0532ba6562c92a46c5550fa9522e5c78b3b16d22c845a99489843e521e06e8c6ca90b1c2c2cd9006a9072e545d2837d164d4d869b083232632122a9b0d0ad157649443d281f505c612328d8d47327a64c42438c049013221c2538cd57112a2244538845d08b64d82038cb3b16d246c4038548197922ed4a3fc89f00bd51f64d48946a8f7082c0234ff99ff22cc2a3cd2631c6d51ce41f810aa8c72dc45c68b5d165e2d1c3d79126a19343245b8545b974a1f645ce5459971a1f645ca54538cd6145431b53d38eee042e00a810b19a725f44488895100620049b6410b8216334c3bf410b821600543bd8bd3178634ec5b4923f271b210c5a94cd3802a334c44a8d4308ba312486e4cd3802a34ec00a94530216350c6698c49112a11747954cd38ec2210c669841aa2df2e8c4518b9891172db44518b6282170054a29810b111634ec8b7876127a6228ca2c8b35271a2d8aa2cd44127114f4e5b6938d167d4bbe5c088a316ed48be5da88a3178d45be3bd888b8216514c00a8761258245bc69d900f11162da49c68b3a91171d845b4885307320e94590861503f6222a807d3d3201d042e00a8b7f178a2f345ec8bd30ef62cf408587af1a762dac8939334a27b0e6c5aa410b8ef62cf400a913d17422f143898bd916fe1d845c8859b02161f5c3fb92ef16d60cfc648410b8f5e1c4c5808a83245e225c5b58439067e08fc506892312b627bc61883872562348c634810b0212085c82a516fa2de22428f1c63723c618faa29c9bb23d62f4a27bc0df09ed513e22d845d21b9465e32b91969fc33f845d0537f97864c045e5937f16a551362bd8528a8870274011851f030618faa1ccb5d1686362c588542f8a7a516a8b7d1e522de3082a0fc57f0af6129404c53d3813a026c40653cb803e493a9e1d37d27673b3c31b537f8e26305a8f2c57f23c938960668e250c7e151c31d537d8a4629429bac31908ba470c8a4801f003a285c00d8f2b142a0cfc2cd870b12490a1e9fd8119050d4dc61e3822706d946c698091b116d14dbe1968482a6db11749aec01f24a14d6e2aa8636a6572e4c5d18d9516ad48be9178892a5df4bbc44a846b21b94bbe2348894a5af119c9098094a58f072c0d09322a54f05dc00d851500f54a662a3863ea4ff2e2c5348da4a3d726ec00a927f002a26ec22e845b23d5449e19f840d224d439e60190e6a4ff22549428e3ea45f11ac23491eba60a43728d8c33f138546b61d48a9aa343118c91791f4a27b1b1489e519fa6722f3a89ed015282e4c1444a87f926fd371e991801f1b8d44de3fc912b88d2224a891c1f90e09447e1e7848aa18711946aa8096941f1494507503388b64caa80ac6c51121403e22e86cb112d3f5e2339327003e006c50a4c07822e011200ac01505722f5a27bc0d702750ae660382b9002a1dfc5e9934b09ee2c844218fd716a5400e38585bb135e26d44928c31067a3fa63858c6902761cba7dcc59b1b713e463588eec9ea719542e04e63968a0eac5894db99f0e3e426cdc181013113de1e780510cda07ec30a8d3909ee3d4c35986b722224ab48c44d9393e236d2620c8370b75301e00a93c690eb145428c84de90e3166427e45578cca2c8224ec5e9099a0eec5618afb004d0dde127927e857300549e140b78cd6164437f40158ef60052051c423089e3c641ff4015802a2f6c05b80a2845702f407140a38ef600540518bdb168208ac97d849c84571d8435986b724d20cac42983ad07462c9c5b781fb08aa4f4a05bc84326dd028e00a80a3108602da051c01517b61d844f480a3002a1dec11540a3802a2f6c3b080a316b235e43bd8b40814700545ed8761014627a2157cfc9253222aa051c77b1d9e0cc43359229014508ae5ed876116824ecc27b40b796b21dec5ed876126d9028e00a8bdb168225ac1cc83ad2796123202ec7c10f3d005602e822b002a2a0443a887300c2028c2bc80b18ae6155a051c0b101462f14385805d10be00541158841150221d42118b7f0862106c19c842b179a1f6405b887300c210cc3b0877b0b2608cc62085570a320abc36a86d91026315c23d882c855f1b1c86e832b24d620b48aa8f1b2362025a05bcb910d222c0456286dd0d621acc35b88a91742437451d859b247a0bd44e184c514622384221888c802b08ac203805d01462f1405888410862108c5408433086a106c43a8b7f002a))) (q (q (ReplayFast.packedGroup 6 0xa1a1f8c89f07e142268c492bc983f0cdc60f5015913a422268bc59d2455109e213910a84071fec80a90ff1a2e22443678202a7a31fec44886b50d7e224c0ee82039a1a1d7c8a183110f564c642a491be806f1d9401b418d831a080a46dc02d11b510661ce8418a25b227c896453999ae14e201ac7370069235e44f88d69b77227c6dd4cc9913e3322237c18108dd21c630793d081470c9c05143cd808621c2143c3cd050d51de44f9476a57b370495e426d908609b2707c89f1c1d259643d896492171314485521d8dee4872a06c3b328f125260548948a64b113c99253c181364f02797c6cd1e5d023e3b1808e9feb0efc7fa423d8eca08f22e5c5cb28194ac638992b0a45b0edc9164dc5913e37128ccc6432331297619c8a5ca187200c86154958d8242caa2ec32d28b94bb69768c36a9271f2c60453ad86724eb20efc6c103bd4ab61dd92aca02717fc8094a458c06291272ac2611ca951262989448a37b027c8de50c18a62430283ac1cb20e901a6178806892572eec5d0859b29162f6419c8b01158a2a0c5e98f87137a27644f78a31128e248c4958caf18623d84a47949117b64fc41ba88850fca51a432c8f76a9234c14a278894a91f0b2c4058a7d08562f32a45c3390cae41943c94d4992562c045628a830426086410f8221167a302c46a83331156521c2618b230e8e1d0c2ed81031a91521e1e79158a90b037c32c8dcea9071a64743548181724cba7c7ca3311863e3aa16cb4d161e2d0c0828a889f1f4c045cf8b2125ba3e3a9cbd39716c9505e30085eb285a17a29bbd48316b14dd6a0b8bb481eb20ec07a536186b6305c4a651b199ca05ba74ace95170945365c4889f1729378e6f182749b63169c6d850f3897a4532693d407163a1e4c6938d94983f03741ce8c1ea1932e545c48b4716ba432458a889f05ee378c5484e7592b62a42636c177019d31ae3b28c6c81eb31ac07a91a717a938de41f8b5698d703d40388c6b1cea3bdc2fe84bd20f620fc42e83bf07a22f0c59d87651c6d39d66358b7d18d639d45e1507b8c2e3ee61e9885c9ceb03d40388e751ec70efc7464e758e1603d463580710c2621741cc83cb07a246749808b531072092c54d8b3a99fb12f42c284fa98d7469c07a4a718ff2470a07accfd17aa03d444887d71a7633f4538839907960f445be8bc316a62da459d870b15361d946358df294e333f45be8cfd171e03d48b48131081a39d450f8bb90cae29c4990886e9ceb01c4098885d112a10e44488d3b07c62bcc0af863f0af618049ba4cfd81ea22443fc897d199f4c1444a845d093b006c00f9191289a01dc2a390f281eb03d424e8bb898530f2c1e89310893b03d424e8bd489832f745d192e11f71127607a883f262201c42608c2901ea2df498e8b8f0cae12748ce8b5316d22c849b3840d073a03746804c2980e207aa24ec0f5262218042f585e9093a049426884cd08aa4942260cbd703d62e3c32b8b7d263a2e7c34c8b5316424d9c4778eb5144907ae30c805122d2460428240f5898220fc07a839907a20efc1e9918b03d62ef45bb8bbf169a2cd45b191f31536246e21f8ccf1e6907ae0f586010bd640a431d41eb821641ec32b91b081eb20fc038885d19fa03d45de8a73156a2bc45c48b77176a2efc5a68b9927be1034385859b1f0e249448089bd135e253461486610cbe186458d938b01ba3624682835f166a084c110813b06660a6c60580ff0096246c0f5813898532d346ca8c2881eb33f4038883f01ea2de45e38b8b1792501c5a7918b17364b7c19c859b113e0ccc8488cc91462359e3eb8a1c99fb01c473a41a3873a321a07ac07110ba130441f81310c76057c07a93f3280a0ce430c8e7f03462b245828b93164a1c2c32c859b01ba3e1c49289bd135e25348898ced01fe04ec6fa8d67074e0ccc59f41a3a7e60ce432b840d172a042c44f8333091610e47b140f58262217430c8e7f01ea068c5c08ba326560ce4a4241a39cfe04c40d18b83174a3d2459383390e16401c6ca41a382be227c0d18a6315c22dcc34c8dbb11123a1c442843916f61f5c2458ee106624aea0d1c13126ee0ce420687930666287c24583e308720fba07acb9316e22e545c2810b081a227c34c833310da33242458a1f0fae10e467e40cb8196068c07a51938eca44d2260c131107e190403884c107320f441df83d310b6462c9b085e9097a522c085948100be464c5968b1316b61c2c3b29486a9172e2459a8b1b28e62d8aa40d19d0216520444f8b3f26825024385876529133d644ad548196822c9c5b794738e161d94a445361a33a46c45de8b8926c22dda260c83f10ba4dfc199918b0c0204c43c8864126ee298c5708b7316e22e0c5c08aa516ee2cb434c889f0e161d941f88dbb0c3251dc7438a1d1aa22c4c5bd87d70fca365495d8ca503162764260537782620ce49bb8bbd17122e6459a840d0e16166c41c824b0c32341458d5377907e017c0988339021651cc5ee8f49081a1c2c41c824b0c324ddaa39c83f113e2e8c385859b128e32bc30c932aa8ab0cfc832541797122efc5a68b35176e2d8c9e9c76505b94dfe9bf93d30d1d4dfe2aa937ea7a706cc0d6848ca6ff1534418536197322c6c206837ca3634674085907b23624bf45a2935319562c4a8d8d1b100bd41ee5ee8ba3274e41ea8d8d309113e3bb45b78b410736) (ReplayFast.packedGroup 6 0x52465908e4d260a51dc4e9548f96a639349828ed728ef1b2c23388949faf39349828fd722161b2c44a52d783ce1b9a82cc041007a00fc82c4bf987f6291c8b3846721b5291e5fc8181148d436e0bf940b01361b2c96b90c38a4a0a0a5fcc8030582430c29287aa87f71b2486d852310022fe431f8791291a0fec3d34fd788ca3f5aa34c791291945fe1c8917f072d45c6444888508721f5c6aa50f586ea1a642cd890b0e160cdc3048927124a1cf422289db13c251a227bc4f706b106de29181b721cd405e5ca8bbf1e922f745b78f050cae0cdc8ca4cdd8d3243d2499c48d0616121a137c26f178a1c2c137893317b62dfc0258b5519ba4fc45c88bc5202e210c5ec50179742166c4858bbb158a2c0454186571b76221476088890fca23844d09017137a27642eb8a2f0e7a51dc2c35017994a33647b0912c9eeb0cfc7ba4cdd90864bea499c26f11f32f4c1c4d491260a38fca27928485730a6c14b830904d109be0258130821b1b243658ea722e23b5a083c7ad1051012e025800317222f145bf81070e1604320d1c7ef1051043635a8bdb05720ce45d08bc51fc227f4512810d17a61ad45ed86b70d66437419585971cda20c43eb8a8510e60e22086c6b517b61adc35990dd0d222f645e9840d0b363e1c4de8339124a253451889ef05ea2b145808a830656165c73688310fae1fbc3d6888d179a21bc3cb843f0886197c33082a50556237446c8f77126623e42628883021a1d2c1af826f048d041e0018bc50e16000c5dd8b7f06722e445d0859b178a012c34881a317b63e1c4a38925247a26f45188caf13c22a2480b80fb0b361ef42628f61020e1cf43b2888d167a10e421f8cdd16d5405e5dd8bd925d2522a0d1c6c91c7e513c9428bd28007012c0d18003202e1c2c5bc50178d661adc41d870b178e10345e1914917362e2c3488ced06562c746c88b65077e11546d48195091539ce1e88e728007012c0d186b30006518c5e140038096068c359800328c62df2001c83b0005349e3098ffa8007012c0d186b30006518c5ea400386921adc35986b50d22349c30e946306722e7c2cd892313e620e44b98925129a27844a389a9081a184ca4787610efa000ca288afd17ae2cec441821f0546512c79088d51eee339480b83eea91f41ec42e83bf26d1518e67687770c26165c8808dfd80a64432693d10b17262e3c19587770c2639b442e91010fde0efca314cc38eee165c66141a38096068c41d870b17362e2c5da8b7906922f1c6fe8bc92316227c74d8d26a8f335fc54853d587a20ccc77986d903ba3ac2986cb7b2192470a915c45b1126200c5e541a380961a440d18ab9176a2e2c53b8b9b16f2166c19c8dfd17923e1c493894713b228c45128caf0f7a20ec6c1818d178d37f636486cb2292380c5e141a38096068c5cf81a316fa4c3491581a31bfa20ec1a4931d1d36017a6fec83b17aa37f45dc530d83462e3a915c1a316fa068c36486cb171e2e7c5dc915f0b360ce42068657124a287c437935d1c9e432622d91709bfb0ce42cd8925135e195c6ca8b20834720ec34881a316e62e0497e8b7116ee4fcc6fe8b83113e43246768b12a193362c83189af16b6327c3ae83bf06ea29e47f54dfd8d921b2c70191c28347068c676c3d30c323f2a07bc61901ed068e1a4883b0d2248ac86481a319da2e945cc8ba3280a227c98689d100be287c2c283330ef2327c6fe882e99db0ce4348859b27aa2ad45788b1b177a03747c3840d107224944de824b135e3fac1af8ced1b2a03fc330813aa7ab166c19c834928f22c145648b251f0e20e449289bd049626bc88993d50f7a1ddc07f813b1bea409c1d386d920e62cfaa3cc59b0672195ca458925113e26bc95ecd95164d068e0d18ba517322e8c5af889f261a0d5c71d41a383462c6c5de8b63081a36420d1c339257a2a1c5828ac917ba2c949d381a316d94af62cd83392916270c44f89bd24932c9c6ee8b6ea1932e145c990c9229a017c19987791de6409c36c522b8d221b243658e03142e274c885922b1e560efc22c93faa457166c6b8510b8036007c8854e9b8c3201443be8f2d0db2076c0e88e9aa217007450a4e6990762e02495c54f0b3104e62d284c31c69012e07a8bc50e1624ac07a8b7f06722e845c88bc500e2012c09c8bd29a9327fc49141398cda166ca48842b124e2f6c5e6863713fa1f6428385970f2a1c143d6887908fe20c2025c339178a2f642068bd317222e842cd89c3137a248c4f9892511fe25344d794410b2e2c8c06e8d0519da36541ad835f167a12bc32086610732084c3958d4906661c1407f829b03c2012c09c41f38c2a07cc3814a038c2a165c734492b81ea2f1438580f517222dfc5e2807112562eec19c8ba10b362f4c8858c171f0e52444f089af137a28c45ed93f11ec248f454484c50f7a041c39e8765111a2cf417f8333120b164c482410790be2f4c5628b011506523c08347bd81be19642dd41079eee302c033888d14061f643f287bd17d6041c7f4510b97760ce42cd8bd925f6103432b8d43124a3b5469d89af143e25345b58d9510de2c8c3d6910b0e5a31c2885c39907362cf41998ef121ba513c0f8848a92572f145d0859b06722f4ca488bdb27e236e491e873d1255063644f818c91b7167446d4fbd8eca3ef201ac7650069235e3f088d690e301444384287a492)) (q (ReplayFast.packedGroup 6 0x11bc3008be70d221b0c3638131107e29ec676877700a633e4740801d057a113c19583fd2432107c93f8eb299f31b1c36180230302006c8b088150bce466a53dd375263a2e3c9908a7b0cae2f5c6f48c4a97cf03dc300883b08de48148658d010bd217ac676811b097a13442668e2523124c745c78da92642009c22782bd07fa101c20e841f046604c4994823514f62f5c43583f7144a27c43a58bc294f72f1c5ee8b3f179e4f4c5b64a6ba8b22e2a52ad01d1109204653d8abd15f230323e7c049008a17c2237c83b219603dc30087cf19da11bc36186c714aa48c45f38c1888df17ac8b58a6b205211bc871802108a2049a3e7c0f70c0220ec90288110d861b1c918883f26ba113c16087cf28e2455403c851d04661ea4994855328ea33e2408c6010bd217ac26884cd08de0b0c95b883f26ba113c40887cf268e49fe1198f1a88df0c944628c81089e11ba5f3c01d089e2f9a918c6c70d863204227801aa40b03dc8f9c3d11ced466e067842101f145965ab8b6d066e2d5c5b68b2521eb0e746fa4ae3813a026c0bf809505060b1c2a38ae2a197113407b83bf1a2604941c78fa721961b0c9fd8309061e101473f848aa19711341df80f71a260494300941722d6158400e46d5823a0f1436a43298652408612a82988dab1b547d3501d86ae3f8a40ac8150805295629294150fde2952807c7af16a13fd609291889d0330640938e809fc721b443587af233d3f5e9a1863e9f7b0ca414c4d018bd217ac53584d11a013d0e187831507f9350628185010a961662680d02919e318fc8cd863a98370f0c73b4bf988be4592535c5e90bd6128c814863e902320447a18a6985da08ca3cfc2f1189d1b566868392836f0114023839281ef212413780f7293206da1fdc48b090a06ac0fe41b7826203dc5cc8ba50f3e20ec5d1889f280a2e6c3858b85155a2ba4535884904de06dc5ce945b0f5e47bc8e78a25144e287c34f869d136625444ff8c9f19da1b543cb8887162e2d7c17e80dd073a362c5f580191cf906de07b8b99174a1e7c41d8ba3113e2e6c3858b85155a212413783fb16be0cdc0db8b31043e1d941f8839b047e3d6449b89ef146209e489f823d1d861f8c4a4479f81ee2e7a29ccd0110d904368038d8a81ef20fc07b883b109209bc08684531fae380c9828895291e51dc8b386911c563ccc32b906319da5242086c83b109209bc1ec8c1b1b5204345c58bb5169e2f245e08bc7280e227c3d78c4b232e289419b89b316ca33c47fa90ca821b306c07b883b109209bc1ec8d410a72241c5c48b8d17262cbc5ca914d14d21d9408645399b52166c29c8b4d14e62bc45df8bb7177a2d8c3ec8337141a248c41c892512b626f44ff824b135e33b462c938b163614c41ce81051bba2f846168ebf203a176c20990208a73166c6d4879f0cae14e45ac8b6f066e24944d78ced257914e632b859b0d3233b429c8bf90fb2527a6a0cc1b01ee212413786d5889a0efc1c8838f19da43f4871840520821b5470d4cf18b36227c5448cf1137a32947b04c1b81ee20ec424826f0f020fec7f18131036e306c5338ae515523ef45c44c1b909209bc07b883b0f020fec7f181b70262166c60d8ab5177e2ef45b18b3523e61c2c19b821f0eca0e6c4e18923126e256c4f78c3121e9306e2cd884904de03dc41d878107f63f8c0db813107b21e7c32b900f0e16195c2cd81310d32227c676877717f21f5c6648331257601dc2108c1b240906de41d83330ef20f449ea937f036e489c31d80750f86107c0bf8d41091a370449c81fc9fc72ae457a8b8b176a2d3c5e48bc7280e2d942cd889f066e42444ad89bd13b228c45448f81143a3b0c1ba83731fc53ef65c98b2f172a45345ae870b0eca0e6c34c833719da49fc4ad895f12ba278c4f98a33032e0a8c6f98ec31f7943d611e82a304f20dfc44184471291403e5a08b6f043e0e6c19b8cab19da2c9a29ccad9153a2d645a1942d137a230c6528cd90a71306e21c8c1b06ea00b406e8ad11b752fe650e8a331366249c19b94388f3f2d5c54392e119da2fe21fdc84904de11341df838f072251c403b80790f821e7c95d860d25461de49ea90bc81ef20fc424826f01ee0fec2298895201e224c3649155294220ec5c7845311261f5c44a86911b52166c5e1813116d2363c5e583371d5a283459d89ef0eca37ca5fccb0516da106459243fb81ee20ec9908bb9171e4c745ea865710d24e6c50f410d8d32385a07bc84904de20ec87a8453112a0fec5238bf928ee1a4408690db003e3ccc88591891c56195c00d90630086274c1e980f6a1eb20ec5dc8b8f17aa4c74424826f24622f5c5e1865716d22d4c57e8ac114fe36ec87a8a1ca46320ec5dc931d07b20dbc22683bf1a2651c407d852d17ae33c632b8699151226f44618ca519b2276c519819719e2479c43692310dce28741ba920921b20c144bd4419866e166c6ee89bd06f610629cdcc9f17ae1a649cd4c1b8cae1a644448c1b1b9d528e3eb9108a9430efc6b2549f963e418c5b349819366249c2dc834306822602a4ed0350e69526e1a188b2a57322145188cd923ce2f5202ec2c329364ae43f6801d02fe100c02e90b8916b166c45a549b8fde0b0495c50db948e007499390da989f1f54a468c4ea9332e7c726930528ee285a715cdc1231238ac7955497a0820b1aa0cc4c32831) (q (ReplayFast.packedGroup 6 0x184c2818e7300a534d66d28b84995b2e5495e8ba488df148c3fe93c28347049c00181a30ed632b423780251abe00740bf8cf088df000c09381a3195a1dac6cd893108de34d433592190662377c00f84511a8a39ea6efc76b01360acc6aa83fc995b1fa47d1822f85761f0c3d241a3845e00940d18003107e33c40bf801d284632b43b9885904660bb49924cad804a33c40bf801d04ba0af4a11883f22ae3554537830d07fa0bb411983d1053213b442e422f824e20ec0d180031bbe1f343b9883f1b3608bca098d3500f2460c20f92f502fe4d3c6cd94130ee620fc117883b0f9a18fc31d84a31d9e32b4159938f0801377e0d181271076000c8ab883f1b36012423784a30cd63b3c141809b1aaa1f348c19219247208ba0d1c0030ee2377c093883b00063e8c87181a324620bbca114ddf80061dc4093883b0006466c6ef84512185377e6aa92131262149400f87ff153d366e0c08ddf186d049e00181270ed6366c6af90b1013a1fcc8a34d9b8006049c3b590b10fe603d43aa863f09b2366a80bcb5917a21c3480b4f1b8a4646ca093c83b024e42c4001877122d2460400180b704a63c6a8d9c7fd18c92fbe2bd85771b95049e858809f024e000c2268bef0af603d4851c57721452fbe858883b236618fc0c08beea367000c73c852328d218da6efd2991bbd438e2288d54a163049c00184511aaa400e3b880029aab042c6868c530ead2b8e18c880e83d71e54a0e8886824f049c41d921300061dac0f587f3016e03d43aa84d90ae20264750921926b6209a0f5c0030ed6355441d921300061dac0f5893108de1e4457184cf021535566af91b3003924c602380490eb511be31b863b02fe042c251804883d7484c91887e918062a8c0bc8930824f000c41d921303d611bc04e84dd0bd217c43028127077e0e3c42b825f22d2507c3aa446f800620ec0f5883f08de3554871817f25ea508c15e825d07fa107c63d82329aab000c41d81eb24264adc237d21300064cf4a348637145a1e746aa87ce83d7000c41d921303d611bc9518bef20061dc405b5003804a353c75082532432153478dc4d323d92fbe001941322d21a2626c8bee88df07ac001883b242642c49308771000620ec3c8915714de1d4c407830d1e360c4c34483fd080e1074119900308dd498685880031076484ca098771099e455a913c3d104ae0c9c14950b183d6000c41d94690ee248c20f5c003186e07ac9309279282642c431b519f976e2e745e7919f26c542c604f857b01ea14542bb8dcb0ee6486488b875ea15b4b845d18b6d164a36445ab4c29a44e2e320f5c83b186e000c31b863b02fe42b497a8c292162504c294883f07fa508c12e8079080e08cc6ad877303d611ba913cbb7173a383c5e750b1985242c497150ad986e000c5169227083e3a1402380491546025c856875aa67b484c0d190932617007c00e87cea56f49ec2f4885722ad4a8e73c8ed328d149e604f809d139a18da930cc370ffa28b46aa8098a463484c0d19093003e00740248f12a2af1d6c3aa8317101d43463b982570eb5432e6aa87ff00393c4e93c844a995b203c8514a6f8eae0974107942723fd1a263b88f1304be396c1c7880f078a4342237d2dd08dd042e3ad91550ea903d62bd85770ea902de3ab857f0eb5000e00180f70d6a042a001c0f7109204c405b80030d6203d205bc83f107603dc53786b10bfa17ac656916b234e02dc8c4844f0d11400e3be83d522ad32b60bf81d921c529be09880f7246232b434886b30d6e184ca318b8f16d24d745378dfd10b24c9420392190cd61c240fd9002995b48c407b883f1076184c73991a7016e1a24228844f26ba162c8d186ff0e0e21743208ecf03f632b2344d21921c6484c93083fd02fe05e434487cd219549868cd9470a46303dc22683bf1a260e3c93092310d661adc9fd5231877e113407b923103f6185405b927fa432121a930c30f0612101424581fb21f948c687190fd0721481631d863f272215dc27d519b80f219ac9134cad8ec232b43d69381264132b65b48b53066e32b41ce8b209bfb184c739907b1bf929be2c886f7243229ec537807aa197286403d918f2306009c865935ca0074cf45cf4cad971e32b45908b9f17860df406e859b15fa2b0420a9002995b2f1c59f8cad2655462e3898796a197162c26589cd2725430e35b81a2a03b163c359882f066211e476787049f6f22241ab886a9d0343f42024e2585de08c26f4cfb700f534d676792e29a032e545d28b6f16b236445934c29986e0af415992e3012d2f8655d848494f70c8ca35446fa6d22d4a1fdd46f16bd0b7619b8be08347068c0bf9213281602520d1c09b013a430a07bc0f7020e1b14085d06b01e9041e07b846f01ea1a4436186c7107604c441f860107f61ddc53d910123160b740838b8316822f745b79269224e0cac3d681a31e09041e085918b020e2cfc3b28d00820f227c5bb937516c62cd479987ef224e0cac08342dd8216462c9bd930b1a6a017c195946727e62cb45ad876505ba2dec3f78cc887f720fc41d869118522e3c9ae83fb17ae2ee498e93dd146233645ea865726cd0fee36a8455071e0c241fd410b82162e22680ce4316da2cfc9a0870b07365224a044a7b877e1b5453d8dc124c133e65be840d16a52f9e06e835e94f70cac22a83fa88df03dc86592051076) (ReplayFast.packedGroup 6 0xc8441e867123220a3c1e681cb1cb64b543ac938a846720f45e9883d1f2a0c8431d863708de46bc119807900ea0b242509323030651342bb80f5004222643af877504c50b26190863b08de08cc03a918d00f220f431b9173013a07540e585291136133c1648e5f072e3944029874f09fd0b2631d8075231a2fc42e3855b0eb24b52119c3210c7646bc31b823302fa4a9a119c3210c7646bc31b846f0ce6009411988090a52173c5f78984846711bc19086370c7646bc33982c922e601dc28a8183231a4b1c0ea889b1cb608cc5f8c5cf130b183c9c542338b8e156c3ac823304221d3c3a984fa8eb30f3c763467397e2172c03d8dcd02e6007a2e5c0770a3202540c1446f907a2f4c41e832108de19c42e185c91c6647ec90d8f95100a16642e5446f864220f431b863b186e05fc719857b1f2a11bc9e545cb88de319c00e8f2709f9138e67c8bd4864320f45e986cb0d920c849284465a06a26148604321907a0c844038f948643211472586730f9a1b2433885990c6247ec32086cb107a303c00d84652062172c0308f95064211a4130838f019e0eec08a8c7c86433cfc19082570eb2138c6c08298a0633e54818846904c236041c7503196a621449f0860f277d303e36586c921861b1441e903108d23e5498d90b7077a303a818cf9520623cfa9dfcf3f00a226ec2824e4b8d961b2492888451c954a962518f08a33714f429b86e2a0631dd48184e4b9c961b1441e919b277e172c95280cd25aa21c49c5846927814efe8cd8023004220f49bd93bf1f294fee41e8397012643f49c091730c794efe9c58469263609842f288c50eae13ac2e7539b8e1a2f3a8cdc8411c961b2c41e939b096a466c04b8d5d1f294e6e41e8e4b27363e5436586c9107a4f0c29484a3277e4b529e1cd330b9e4e9412ec097089609749d9c4eb0ead4e9626784a4a73701dc781863d0a32025c7ca825d05a61d5a9c9cf0909f613f4028877ea7172d4c9f08850a7031dfc9bec05309fd392e36586c91c9649429bdc0e70c1e173a9bac45b1006225a9b3c39b16d54d8e41e8f94a1b7436c0134fed945a18dc31d851d02e6300c7f6533d9b62270a09cc71502714c9e9d283f2a15b291c86d90aca5f348fc5ab4ccf999e224297ac32f04520a6a6ebc5851bad4b3e0368bc0a57b2f7c96452b79b6e4522951cdb7178d4a6671f928ba59e3cca936c32f05360bbc41542bd803a0af499383fca4c3121c9f1848aa187007486152519f46494291cd21907fd48c60be8cf0a437119c0bf9040a36746cc8f6c7fb252e47ec9be91af08ba450a8d9d2970ff62fec31d91af03aa450a8d7c45b235d466e03092a520b6060a344c6c90d96450a250c689003d119623284a090ef07c443b5185979a1ebc5ec5183a3c614a467880772319438e2518754a1970e7452e50c39f46009a85ace0d004d42c6234931aa15b3e8c94550a388d2486a825d04b1a81428687e83969f471b24365801e9e4f006c00f80429e370ad4190831a9607289466c88c316063c9a77bc6c90d964d7274dc7ad24d539ee3648d149c1b1dac5374da58d9642ca3ffc7ff2061364612c83c324d9357e07a84a30215340631f8637034e510a52ac03928ee295260cc4671575295601c800314aa1dac726930514df1fc48ff4a558072000c229906b24364284364925088df11948d7430984c21d6201cc03906121adc001846f0ed61b1c9ea81dd02fe026c8138a550fd2502c85a4a55800611bc18480390d6e1b1c0bf81dd0ed6409c41f893110761a4455d8a6f12ea1f5c098840719da34046408c1914a932068568b929833453444f8b9916c6364458d4abb813611d249dcd5f00390c26001846f0ed600e4498810b0612135436c4309926224ec00e830892771fd41958d4d1d661e7e37b946a88df00e423786c703ba05fc3cf940b000620ec5fb86b7263a076c348893b012a033c4ba9471208203440d784070a3a313c07c88e30f463a6c3208d4f0a9a1f5c8f684bd157629a45ca88b517492aee5c988b5174529a6706888492771e7c292803908de000c0ee88e3099e12942a894708f3f00e423781dd02fe026c001847501360274407877114dd1be616f82c688df1be441d803900061e7c2378f1b003911be00180390df220ec237893b0f3e4be441d879f0ee650a42bc85811cf24df413187ab1576313c22683bf07f2121249dc9311aaa042c36c84db0bc2320460c879f003911be00187710d66355408590cb0d6611bc18446f99076000c3b88003007224c46aa92f5024e068c085883f0df2508c12e840507fa18c431a92190f9a29a41e8918505311be600180391262355497a81271276042c37c927b07fa000c093893b007241ec6078691080e04c498d9368926315f42c087548f3f424c3ff82c10f5618d43cf88148df31b6493d810a88eb525c202446f8ffe0b043d5893b0a4a0122184c6b727d6006c49841a3861a0c243ab4127861e0c4c3ab4039824e000c0d180390ed61fcc2c780f5105e209c17593b28073000c3b881270006068c6ef883b08de36943e68131016e03d483d825f0416083c31b866b1d9e48648c782f3087211d442e86f9173e2e3c5b480391641377e26e8ef69b4b000c09381a308de027c41d8da50f9a018434494130302484c31f844d0af6428a6d2c00301ea18fc0c0809909b21d542ba8d9ba0f6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x48fc5e144f38d961b247e884f2857b032452a887120d6108c36486cb05160af47d190dd1c56006c8a48843247e277a438ce7b28ee3f4483584531f46006c00e8cdf004d138619f870d2329080e6d2820285a71dcc6c842038406032400182d309c2345434bce0d26b9172e00d8cf12322006c2e585288ce726a42ed420384060e241018bd288df19945a9420389c2080c6248f951cf6080e270846f040619ca12ec11b2011080e12e820308df138412e82d305122254119c1d903aa08cc64e428980364c2a12ec4e101920a2412e846f1a9609ba27bcca506f613dc2dc4689841e098a339c97d1f29097614482d309c211bc8ba90dd08ce42f412e446f851213844be8d4b1f290a2647c84e11a7619cc79486730d1211bc34b859b0511202619989390e9f521c1058268851336dc6d48b6516f2515414446978192399a344c4e120d519ce2708d3b0d2e1a242708cbb08de19cc5b48b9f17722df419f8bcb26421c348cb467389c232ec23782d308a638cc90988050e9e107433993ca8e9f138465d88510d374fe45b4469789c232ec2378bd48d1303242708f7c8ceb36dc5da467382fe119c1ff446f81920b4c270846f20d609bc6678f948c671314319446f85a6138469d88951a2a1174237944e8c6b010401e90e1155918ce34b899a8bcb094c05b428d851a2f4a2e6c023099a47a22e4c33f21210a261448bc68b8f1a6c85545c5a2e64a422e1c70d1c69138606486c90d960b4c7d1801b003a138485a800289c31b2c36482d31c7e138495b446f88de3caa270c2d309c113ce00e8fa30036009c3f8868889c33e8c36586c900360074013849d8fe2450a237c8431b3e3b5a225c03d1c610f363b987fe86e3032400186cb0d921dc46aa4321837238c2169c0c905a63f4400142d391f2116c94282d286371214245921924520bc40d5843685a73f447ca428b88b6108c1fe831311250a266c192ce844b35c4591418397424afc5b54177931a131a064c0c902ee1ad4a1d417781920a243f58177044a0b4c448417781920a243f5883d030605dc33a91fb18060c6a0bbc84505122fec41e822502ee03243f58fed1082459c00e863b02be060c8ff8d0f145a3b5c84e88970872114c14591c322121eb4944431b866220a2169c6cb0d92210441e929885934a2c1c442bf949e1222144c1770192089414488910fee0afc33a86712166371a15fc0c90fee18ec44a81d5093908ce119863e851305dc835425d88ce226a112c0c902ee350a0e5c60f1555060e3b691ea82fb483442741778d961b240648841107a05dc71f916725ce1d843b18a6f229105de70180c882570f0402883288193072c06486b50cd222e45fd812b02ee4bb40be9375264504ae0e580c90d6a22e4420866917f628b40959495249d04ae04d8803051204aa064c83d0192210496040c9908a03240e58183044a17249ba8bfb273e18ea112c183019212e40e5883d0d921b2c00d8803108203ac112825d0faa0bac172831b04ae098479f8bd2851b1da459d425d80c2049c3d242259a1a4cdc6aa4183819220f40c1822501d5096e98b9330844b12d40e591ed252e1fec5fd8d1f1aaa13842254183819212d40e5883d0d8a1b243658183108217242e2825d04b63bdc4018289044a1dfc029904a84b720f40e580c9096a060c42085cd0b8a2f7c36586c90d8a12e4146904b0086014400e82bf10061e943ea82ef17a64fa412d92f0851b12e425a80610efe1f5417793db231221c212ec6c921b5060e36586c90ff6112c3448aa309c23572095c09b148e060a064c0c9107a072c8d980eb97be3e92064c0c903963bdc4018a968193211436586c926ba20f40e586c50592032412e88410d961b2440180eb051a00840118f09025611a4049938127f624ac306412b8d8a04ac63682d28127095404942d39e3a072c401883d0d8a04ac067815f0c6a29449e487ab086e1eb414e8311060e120c1cc885116aa2dfc5ec8b0720164eb2146c2891e06089431e877f00a645cc95284fe851301dc03a8a9f0faa14949eb42259e0618f4292851d012e01ec112824f27d103ae0e58803107a1b1416480c904ba1b2c36485c71a66149428e9173254a13f427d9381051a0a249f4809701d601ec22d8f1a84bb183c2e78d330a4a45cc9c940f3a7c20dc458740c9908a072c3fd868906420b2442086cb0d921b1441e82d3079a18d428e825d0b9e034407980eb019201ec9e787ad21624e2c5aa8b7f17b22dac8658b2281e703cc5518075189e4e7212ec5c704ba033c09585e504c24eca1e6cd330f56173c1878aae864314949d242d38c1e4dec2e793c301de149428e8aa300f60afc9ce82ef23710b2642086cb0d9242b40e5c83d039621049aa92c10cd2181c45c84f30c6e1bfc2c58e390b9e21142ad41cb839619a435a86070c6e4d140e586b50cd222e430385cf0592525498942c983960a3e35a906a8397211441e8bd30396172441e8f95064218dc0e58e390aee210490887cd00c21d520e5c83d03962f4a119c577094633c20e5d363046619c4190883d039618fc8b985c3051e008c164428f8466170c19081cb0c7e45cc41e8671051e0094164c52905a64812147c2330b860c840e5863f22e620f43388dcd099e0b4c27d41cb864220f48d781cb02fa006c40282d3228d072e1198633274a170c33a846f231a) (ReplayFast.packedGroup 6 0x16ea4accb91175e2e8487489592331291e2ce859b172d1f3e2c884fd1a9e1c02096c113028e0144096809d023607c457b87cf004a458a3e7c147079e04b40f88ee90226046402882b986d60ae2096c113028e0f3c028812d1dd22aac0fd883f0f9e46242688f2d099615fc54b8021022a210c1348299066611e444b8bfa8f9f051c5558113079e014419394870532089c12a8a47022e13342f387ce825b044c0a383cf00a203c407280ed028629344628a9f0a02132c2669189025a2ade1939020949b00941138a4d003a2a5c2689160953f2314259922900f60cb455b4113828e0f3c028877519ce044c8c484d31556140c0728575121a0ee409641138eea0f3c02891df028e044c0ec81f1012a3ba426780ed0a0614042a5814da4524dbc03d4147879e014454f877523be051c04e8c7d193a48a20a3c051079e2a7c3ba8ce7028e05348c484d317e248a46678c6d06d9333e914848c97e32a7c3ba805117e2319a64ec113012a133c94f4c7d828e2a7c3ba83cf00a2477c0a6836d155e462408981d9012a120c2678c6d84fe1d6a633c4d3186f162427f4bf1828e2a7c61b8775079e01448ef814d0c06183c30a8619096615440228a05022a03344218bf106da2abc8c48c67016d2fc66b58775080e10745f8829904ae11b42454bf181f60ccc31e8bf0986f2a7c3ba86030c1e051c30a861901f60f3c0648c3706da521c203843106662fc69608bf0986f18643018a9f0eea0f3c02891df029a183c30a8c6d080e10c49148c7d064e09fc61b4c7d8eea0a6412b8c7d08ba122a5f8cbd517e228944618c93975a2ee48748b9e98fb03248c4924109a6162427f84a70aa620ac9608bd5230e2fc45c78a2513664a82636ca9f0eea0f3c02891df029a2abc61b8c6784fe123261bd2012312044c7f38094953f186430a814d153e30da627cbc71b6e2f6261bcd3710864af254fca9f079e053430a86190862303c95e83331a7e24e469e845d1a19303e3b0877b25912fc68c3886c953f186430a8a9f10862fea54fc14d079e0144199877b1272521c1058ab72452089c30a861917e2011442184b317f601443bd8593153e13fa5f8c6150c320f3c028811510862fec3bd8593153e2fc25fdd2fb01d52fc611384ff0aa6210c95e833310560a6418b826897df461c3218bb0956f2abc14c8483071a09a2557c09f01360c9c14c8d0d09052aae1e780511dd2140c28081f70a962a8e914929500f52a7e1e78051153e045c26884cd023601146499188953f0f3c0288a9f0532521c1058a471ca2045412a918909962a5a523c269013e026c5234a9f907e0ccc421932d01d52a5e022812d14df089c128829694bb154c41892bc948f137c011812c94130f3c028877523be291c26984cf141228146739268948f0f3c028877523be1d6c3aa8259148e2824502810b0fe62f5a523c3cf00a2008c94f922906da08a413f807b03ee054c77484830c0607640964a2d83b211b2502c11303e23a8a4efce6104b2456a4c2c9e3226a08644058cd90e1a01b46d7942f069a10544e188d91f82086a47cc5750b021c1a464c349026122662ce8bb2901344045eb46c990762f7235ac5a3119117865bf8a5d16a9172e21c81fb223d0e269a58bd68467032436185e122ad080e06486c309aa455a064c23304061ad406480031cf646bc9e88a551b4a172a119c23304061ad48ba82030d6a08cc4be82030d6a4dd444c42c98f862adc414428f82de4cba144c29d231508ce119838917a608ce14782030d6a08cc73d807105121fdc80e88968513080c35a8d3b046639eca298b6905120e7c1d183a516a62cec590922913464b141968ece85132f7c42942338592080c35a86c9184208cc14446c98592080c40494950d9120261648203130a0a3c10186b511f201c416489df0192224444a8809101a10e42cd94952386370400e91491e560cfc7938a0d12b628b41cc83a3140928b6616944113a5281665f866693bf080c35a8d3a930b525450b48f984060b2435a88910fe22266a4a935c9013525488545cb84061ad42e5428f851e080a365c46311291b2600f801b003a28122e5c01f003a172a362c941133250ca34bc45b09090dc69b58c208593080c35a82bd88b62252145c33f16f9080e064828b0406000c87f87fb06e22242101c2bd0516080c16492c10d9225f2164c28b19a63bdc3df842b0fd618bc3d142bda1920a2e14586c51122225418c82330512114c8f2428b81920a2c0018e7b1fa2369434b428b8516080c96082bd113244dc98282c8857b080c14584f3057a032496088f90d921b2c038826f111648bc4c288a312ae0e641d183a5167e20245924985a5de222c19f922f17122ef45db859b0e2624944f0876312ae44d41cc83a3074a084c59a8b1b06664562495c1f1223d1b2e83586c984061b24365929891f3080c1458e03258113ce8b78ba0857b080c9608fd11cf632ec1c486cb25150a2e06482bd11320a2c0018e7b21461a5a145c2bd113234ec22c86c90516380c8c491f485170af469d86c908b2224c279880d051603241378bdf113245548d248998d96391215ec2bd11f222646a18cce913323e449582bd01922262495ce7b19763f449b6889491f3032410182bd0d921b2c279826f11f2210c20d8e032112255c8a448f9857a0324279889984de21c64218b6916a6)) (q (ReplayFast.packedGroup 6 0xf3c02880eb005a03445518ea303c207c40238c0f022e0ccc49c814702a24bec067826904de061c6898f43025909be2c980230a5a0604137827f0d2245a427f84df10ea15fc9ad882a84ff21343b18af515722e2c5da8b9b17922de413f859b13b2275c66c8c9f114e44b41ba427fa80e1b9c5da4269a5f6313a08bc0f10c322f7c30a92c8808f03c430c8615181e01c41e780eb01a23a8c0f882b91546014408b8227008e0a64199832704d202649ae4269896609fc00f404780e20f3c07580d11d4607c415c8aa300a2011c25982691a1a09fe2658c3684d30f3c07580d1022e09fc0a3848482a303c4301861500e234ac096809f062e0c54089889a828f03ac068811704fe01c41e78ea305722a8c07886190c2a11cc665812d062e3acc95e411780e20f3c751836d08fe521a075c07100a20f3c08b81e102a6039407886190c2a051c25e815125f603ac15c83cf06661dec49c8107290e0094a3d4151822e078407886150c3201c469592bd06661dec0a84147822e0784078860f0c32180c30a8071028e0324695828302a20ccc9608bdf1772313c42686e117222ebc1348ba085071d843bd92c1177221345c88baf174241dc134c69311690546141812c828f180c30786150c32051a08bc0f10c06183c30a861900e2045c25e84eb09ca4af419981471a5639240964147a5f6051c7948ba0828f4bec0a38b9117b22eec9f886571169051e733884d0cea166c0a389bd194a16ec3b19406828f266c6db86991791045e078837702a20ae41488117013e180c30786150c32051c134812d290e0d946d9437785720a4408b80f10c06183c30a8619079e0144551814704d2162452e84fe857301c41e780ed03ee3a8a148c07100a20f3c0f88153013603c4301860f0c2a18640a38269290e04b41b2845710ed09a619992bc825b0f3c028874f0531045e07886030c1e185430c83cf00a2045c072801b15460c9c09681478ef600540a3412d8532455495e85931056154c27f411780a20f3c09680f10c32045c1348015020e4d74141c07100a20f3c0a98327155e0d94a43426981e2180c30786150c3209a43bd814684d301441e7812d01e2180c30786150c32051c083c3cf00a24bd4083807a822f01441e7812d01e2180c30786150c3205445518117028e1dec08341178c2a180c089860f0c32014400a81070b8a009c25986370a9a13fa083c3cf00a20ccc2c9893909fe12cc02340f180e20f3c02881591a721a143ac80d101e203940f081f11086045c141812d052209a421482b90192041c00a8376885309a414180710eb207c402883cf02b203c43ba8ce7003e458215cc2b906ef44342808d410a964bd403d42b98ef61df40a3426980e201441e7815901ca045c3ac81f1050604b4148884303c203c406886851a72012426784a306ee0ae43be8268857301c43ac8051079e0564072828303e204b402484cf003e425415c43778192041c00a863722fa4432148c5ef099a0c92141c11700e2279c148811700a20f3c038815901e21a1469c82830192041c00a8377065a01ec2c48515273214121bbc29100e2014469c83cf02b203c40648107002a03943428299290e082c023822909964a7c03d42918d0a01443ba84d30a06162403d828784520cb4a434283869204c442180710eb2078402883cf02b2039407880d11a7209a40a383cf00a20ccc2c68299290e140c10584cb008d051e9608bb917be051a134c7610ef64b045dc8147909a2e445d78ba120ee29343498cda822f210c03880511a72045c2148f2c822f01c43ac81f100a20f3c0ac80e51a72044c096942b00a201c43ac81f11a72045a096c22706ee007208bc5ed02271b4c06486d880e3210c038811b022e04b43be877b028e0f3c028828302261f34273826925824cb414386bb09e23da2089c0710236045c089812d0efa00540a38685030a04741e780510e021f3c193831505225174113807b008a12cc28d92ea8f9f462423684d1083a100c15d82c300f601142598a208e03116c8b6918889cf04b43be877b278d09a60a3868500e20474089812d0efa00540288025099a139c27e84b3245201ec114945d271e09a2342c3cf01da14ae0fb8ee889cf13c425285430ade14aa141c0710236045c0a383cf00a20a0c14384cd09fa4a740a383cf09ce3ba40fb8aa289cf0f3c076814302990a1e022822706ee462426884fd0ae645aa141c12d0efa1dec3b0828303f64b22141c071025a1df408d877b0ec2051c1e780511dd203b40a684b3118a089c1bb918922da4e1a038c3cf00e2046414180ed0286210c27382870b1616448c4845502990a1e0a3812d00e2210c273877d0ef61d849c38f6908b21afc14344e7825a10a63be8c0e85072114089812d0efa00543bd8761028e03ec1e782831dd101c64228113025a1df400a877b0ec2051c07d83cf00a201c4888828383c207ec42192c11d262ee4960884d175e2e8483b86931b2e43a200ac0c9002901c6096877d256a1dec0898147079e014404e809b03b207c40ed8ee901da1f3c27384df09461c047b48071050610a4342407180e21a144acc431090d1c060ed87610e024b2a3e7c1d9029a1df43bd876101f61f3c46284b309fa16142c8854d0a864fbc42192c112b11f3e0ec814d03b61df43bd80250f9e50424accbb9109a2562526ca4717de) (ReplayFast.packedGroup 6 0x3c4e3898bb69e0b2d345cc906116353c0e367801a9def41445a94e0b913e1a547054ee987fe4d1c0d3807a9dcb0cdc87a4c27984e46aa76bc2c308053b1e323900d1d311c5638a8fae852b117422d82949d47133c749c4b509f539ee26d8e718bd21ae4725c5ed152e17a2722c931021530de3fd8c37229d1e762a491bf0f39390634a8b889b7f411c3268dbe9c7f11441fe4e3da3820c4471cc451003538ce5ed8ba1142e2eba718c70d179538ae59383a516dd38464288e0d96d20e945904dcd83ba38f204cc76f06660a4a04bd26324ad025604a8099012e006a3cec79d0ea936463b787e91aba2dbc6c88bdb19b601c44ea8b269b8f1fa43e0882b0a861e8a6e0c7c10b2a209a6cbc40720a536466c8932d0fd21dbc3ab8d91265a4bec3f4876f2212300c3e183331d6620bc2c782570036365c3aa4da5a43211442444d979b2e31746f0921908a230ea6cbd1b7237d36465eb8d838fd21dbc3df91089b0307ec30a87589abb09643b79004995b0f4c302885c984b139c5d28cad184a49226a0cb910c9a2eba69cc7f50fe6006a699c5970e09347e03293a117d5343e540848699f31fcc6a588cd0af250a49128c5c99b7134c7864cd3890e122c77093e2999f1b3436784d519834ef400d4cbf85be0cd265bc3b71f4d32763f88ffe95ff18540288afe98fb04146168d7f21dd31b62ce9194989f43ac64590ee986f37843d547898c8e20cc66c89ad18961e243124c0f8d463b925fdc03d007e02b45504305910a0c14444495987922562577c3cf196d2baea4a90c900361afc8ba4a598d462962555cb6f14c22d7a1e5c3cb10b928565908ead167528465688ad51d5a2c02235c46b003512762d1862686e33cb46a04027a19245dc00fce41036d007635d83708037007400d801f004e199c9348295093a4522333c0170cce06dc86e801d003e006c50a889d1422210c8478ed6942b06dc55590dc94271da4a1a4749a33616e214ac1b721ba005c33387670036007c00e829515d6284214ac29524d2005c33381b721ba1d9c6c645699a5e1f8c2b4874893a720d419d833d11663eac47287e50e8927262268396852b005c33381b721ba1d9c4298049802e199c0db90dd2312007c00e8dc100360e641d183251425005e0248f33036e437400b9269114227240248f33036e437400b8c9b24d1010e28e87c50cee10ac70840298cc61b9a00bc0491e6606dc86e801d003e006c0218dc101922bbc00b876126ba0ccc14c829507320f1c1e782131dae274c0148bf1142a21049458aaa97e3190c2ce8caa802f46246e080171e5601240db90dd10a621341cf8ed710864a2a57fc5970ef6140a024c01d003e006c024804326ba0ccc2cb877b0a0613fc418860715fd2fbe199877b1cd92bfe2a984ba942f43bc3518f98836f007400d801f036e009a4e3c9b320a10c9622c8394836f007400f801b0092010c3bb81b7142e20f43009160836f0c9441f8ed701922bbc0db8f2b003a007c00d804900862bdc41e8ced1e6628544e986430d26418a192cdc1003e007400d8043138e0c9409849c78ef23302192c9c724d220f401c8aef003a007c00d8a15036e3cac024804315ee33b479986d713a6190c1b18a170c020c924e3c1b71e5649a400f801b003a271c21f86670736012441d9167043e31c44a68bff1e6a08fc57f9148836f007c00e801b077e06da57fc76b1e252bde309877720992b3e2c88ace955f165c27e4aab90a2272642687610732007c00e801b0086370455591490ece4d7465f89c895570e6400f801d0036010c6e08aab13924aa40134aab803e007400d8f3b07463b5ca068a128e33169438c89c2953f2e5432b8bdc952f179c0ed810a94bb1804510c4d50ee217a4498810b03b617b2504c0db0b75236e46d8884940b101c84049e7a3ba1d6a43bc0051ffe046c92e47db8a161f6c3ca48758c2639ca402c57324f11f3e0648b61175a2eac3f5909c8e9f2bb40648b088dc33364652859d210221a42dc82db033214fc46a88bf11e61b84070834f0e0341c44e146e181764242369c6990d262dbc0648b608d0b40e457f45c5880e29a22a6c2a907d9152e5ee8695176113c65cc859b171113ae351899a89cf3d2406482918522291c5c244299e462db21bbcf0517b90ae65d887af17550a465238e70850f068c6a64283a176050213fc86910da14d40c8920884df192496b4269a0ee2e420a9d18717622ef43218b9282a33ecc1c983910d7a1ae468641479f82239208bc34f10d9041e07a852881e3076c089400f9182264c2cd8feb0bae38c400784c881d72e4483b8a470b7501c602883cf19ce0ccc95494871b8207c403882ed091901c6028804706660f3c954948704a6475c0f8807b125612340ec81af02a5011e1e7805100e20ae4023877519ce477c075807b01e20ccc9549487022e37040f8815301ca041c267947a822f164c63387f30aa620aa078c2b901d601ec02880470eea0f3c673811701ca281400d8c670aa201c4078860f0c2a134c2e2861910864b0430189310eaa033c31b87d7100a1ff40c38bb914123cdc99092b9120d045e15c80eb00f6011c1e780510eea477c0a38117099e009a0a3c4b3004d045e02383cf00a21dd48ef802701e2014402387750c1e18542e293a481d7011c3ba8286808f210c07886190c060ae4307861500e2))) (q (q (ReplayFast.packedGroup 6 0x2dba858c33105c6361a856c6cd189142ae5928d8b17252d465a88bb6a1130cdc5f84b5196a22e3278dcf1b172941e62bc87a296a32c7c5d5905116a1413e58e8ba9176a413c5a7502184a631ea711d021101e0274711504b96ea2dc458990511689408694793fc9f3f142c90b4f5d8672251a7a7cf4f0c493cbe3408a809c8339045c34e4b975216745c54d1996661674597468780f201d4343946c933b2e942d18bb292ff11fc0f8891f9f4620b248ec09d0136204a47ecb2d06722ca2067c0cf012923be94288999fce2252402c01b0226350a3dbc45d09111b460d383fe823f2e0c19c8b58808b047c02245b591322e522b5c43f25a11596300877109aa259c290c5811c95132e2b282ad128a267404686a9289112de44a845d003511c62aa82ef18061f4a08ac399022a2c3479283a508e22cd482588a116822cec69d8e0308b23cba238c06108e204547928b3b094344dc826411580c20454238cb41113a511a08ac061022a2cd41cc8b3b07f307ec192c1b91fce34820dcc32b08b6122a08ac8a3288d01861cc8b291e7a0eac5868471166a018482588a1023a2d0459d83251a76380c947406188e22ca41d58b0d1e7a0e6459d8061165a017c22c85b508b217448108d3a8163168c349864711de1e4c5128a1f1186260c8748d190c4d01860308b3308e22cd459483ab161a3cf41cc844d1f4e2cc434985a3016242bc59f8647022a26f47ae90e8822b33644d6886d0c4e101c0af840081633cf4226839916520eac5868b3b0162045485b8e51071e006c69c825f284a13644dd8754822b0e6479e8b2907562c3422680b11f4e2cc40308b33166e0fe408a82c3041e06e208acf3d089a018459d847116520eac5868399022a50921fcc30f058206e61ca8d65167203ec5a087d9142d045659b8b331f4e2cc413283951aca03ec08c8b410da2006c2c684cb142e1f5c3ec85830a422ce2030c47116520eac5868f3d0732032402f8b2d089a0184058c1150721018623880c91e7a2ca402f8b2d089a0e6459d8f9f016249d41fe817902fe0fe483c8449216e06e419882b7003634e4a1284a100c220144154449a41a21321fcc44d268e300c0dc83219b6e2cda0dcd0b7071e097c16340b19f3e11c459a80c916823cf4594805f165a11341cc83ab161a3e9c59886991676101c90c8423167e02c40dc886b143e28a464f89dd109a287437587610fae161441385490c6e238c90681130afa3c320dcc1b90a3a030a0dcc7ad019218dc31e88e30db216041fc87a701871ebc59c40b196520eac1cf8471166a03245a08f3d00be2cb42268399161a3e9c598840708462cfc19092190a5a107c7cf869914ae2b5454c80c3146628c44618cd910d63b2c3d6844911aa22fc48e81e9036a06e42ec8db103fe509428c92e3096e02c436c4449880e21ac3d687b7167214749a840c38d3228741ba830521b211244bf88fd123e02340f4856b032e230c061432196621a6456a8a99165e3fe432b886d144a287c1908a289f3f11c459a80c916823cf4594805f165a11341cc83ab161a3e9c598869916760e7c56a8a990c823e7c59f9089080e48644368671144a287c5148b2f1ff20c864d988c3193e229c4ee8f7b1fd60c1419086e6a11311c4064805f165a3cf459d8f9f109242243388846a1133cf42388b290192017c596844d24ea05e459d8f9f167e190459a8b4107320eac5868fa716621a6403d947106622ce424181e10dce276466c806c9dd315540348ee8a0f33a1450794249fb334ec7288cc79fda224a238cb2907563cf41cc8cc708e1343e2418fd9189f48ec1c7447196762c340fd906120a611c430591d506621234245806908ae006c2c78f010e0d11c658681fb20a610cc59f864120c22cbc687801b0b1e11c407d811d1662313c03c807506621a34246848b0192101c0348439168242246044c4f88662cfc7678b33189e121c20381b3210210dc51288c321de3fac5a086910fee434a627c43908b2313c5a0443388663052238cb0d03f64184687801b0b1e414c3208b29167e11c4243848d08721164226833116822cb476787931666287c64f90eb11122cc43488d7488e32cfc58681fb20c2343c00d858f20a61904203806920f210e422c84711682428e41690898fae451283cc1b3161a07ec83c848a9a1f2c3482981fb08ae04646878487091606cc83cc2e920f1414e30a9052a0f348dc21b505383f63fea663cb2907562c340fd8f3d0732414c5a0889d167e2cec8308d0f0036163c2198c1520f21c12219c433198d41e62c785812926305480e507790f211c47804d0f83f6115c68786810b2a315c382506186564aaa829c1fb08b2122c59d832b209b3f9c69d504b966a22845a08b3b1a7640c622c9021a13a1fdc0788390a03b07ec30a870893cf279c3aa500d94362daa805c43110f135fe08283a11bba35fc13a5009a0f2189a074c0e901293f9e35f8fe69fdb16040894335890e123418583349fcf1b0400d4faf8afa076c00d46738ce6251a7d2c25924e13e8e3f687ef00353e7680688689f3319345d646ef87361bba7bec8af0956302a377c337129e1bbc6154f49867e412479a4f439b6e2f2279fcba7113e2eca799c7a50af61ea264bc7fd192d3cae3d287ab0a92149a793c891112639340ee801a9e470eec6894f1d88be3e7278dc6431765) (ReplayFast.packedGroup 6 0xe240648bad0c861a4c96085d1260204bc5608a7f053e02dc87c85c703d204242ac8c950ac6157425f8bc31fa2006c0f8923308ba1fec4ac8bcb16a6189419b89cb135a249c4d989d90e361ef460086e4853f2b0c30788d317a61b7400783892582174498089a910a61d844218b53066e2f7c7e8829f17961c344a3429f8ff60a16919914683d32b0c3078b8f11a62f4c36e800f071203245d686430d264b042e89301016e43e408484bd03d226bc429876110862d4c19b8bdf0e723c2c4c18bad14fe2f2c31289250e363db20f4c6dd11a6003c960860f171e07a4a42938c83d3234c5e986dd001e0e240648bad0c1e2e3c3218dd5095e234c5e986dd001e0e240648bad0d26183c5c786431baa31d46e780b70212174498085c721f22b0c09781e9050a161c37289db10a60a7c5a980e1008e23b459d898d0ece132214fcbad0d26190c6ea8c75016e04242e390f915fa2b0453f833717be1ce4264898f1326302c45788c104420a7c1208f6b11d10a1614289a083d307a448c8285931a255c26440b78dba174454482851925003e007884316a6234c5e98f3b167601444288ac316d20e644268761180a04645ef825919ce02dc9ae4c0591a633545ef456596d202c622c8fd8801f183c5c788d317a61b742e8812f17aa003c0648bad0aca1a4c4de8feb10a203ec1cc8ac316d234ac68980b116a5003e36e860f259a2f542e89301171e234c5e9812f15fa2b045eb92dd109a21441cc8ac316d2003c4d78a1f13ae16ec43686e701a20d4c20381e116a636cc1b68487008e0c2c921400f993e1d744538a1d11120c144cd8a89038a1cf40074ac391a62f4c1d1839f1676011c5a942db85b63dc20a8c11d02a128560648bac92cf191c70540b181622df2469c6d312ce1b4c5e1812f15862da40988c0511a515a63b2823f126e256c4f78a3104f2071c11e85691291234e19b8afd14fe20ec41e8bd5171e1c2c2ce864d1386249c8ca8937144a1ee43dd868b11b2234c0268a1504f708fc1cd876504f530165618b6902620cdc1e986190da62f0c0978a1510ba0e6c3b0870b043e20ec41e8bd5171e167436c883910c6384a561cc05158604c2602c3d308b20e3c44a88931ca216048aa4ac39d5a0d2430c83d310762f5430e812f17ae2b0c602930f263a344c07d883d17722e7c5c78a890aca26f2602c6d30c320d247568ac3173e2f5c59d83d310762f545e18afd158229fc41e81fb171e30145be844d1a1e0e3c245841f2475301632686a30b46087c3b2870b06723e1c7ae8839124a27bc4d5824b13c208f444186271e420a8ca258ae382d23032561c3d3107604746898151262128166b28463112a224c36086bf22a9259e1458bac8927189c312818f09263012407c3c5202100a634c889f135e32944d98c9f114e27640cb8e59060a00a236cc337043e1f9a36ac77120f51b4e1e990108bcb114c2434565971e2eb45ea8bb90c8e2bf45608a7f194a1b84526451998fe0d62260c3c50c0a3ecc5f185191586130228cc60517c613747d981dd0da913fe92f84570eb639141c6924c89c310bc24144c1a4f6179c72d43d583ba3552193c3d50efa0c9a1eac3d51ced0c9e36e883b259a4c745ea8b21171e2f5c0ea8bc300061c2c5d690510b3a26bc4d9948b193e260c5128b7d140a410a186c739051720f4001428581922f5a119cb630da62d7a118c83d0071080e3588e7b19fe377c8c1403981ea000c3b98cad007107562b283b8807320ec07a81d500061dcc83d8003019220ec01c82d3263a2f549908e3105162e3c5cf919717710756001877320f60f54064803906664dfc9ea86370c7641744fc92c70036075457740f580061dcc41d80c901ea0f44199905d01f221d49ea937f0c7618dc73f89f90916075400d40f98c02440207ac20300061dcc1198875061a03d407c922700361b1c4b340f987a2008441f80030ee647e4118807501f242646aa81fd090503d6260820300061dcc36184dd24ca032441d8bd716d22f5499080030072137407a875526861f5c31c8641223626c2119c32707a2130410180030ee6032401c883b10ba0b4c43a823309c2101c28c91692302179400d84d3016e0a1427f4233804208cc2f2801b24aa03d47eb45e580460274918451992621b640ee81d1090d1306064883b10ea4c72101c0030ee6080c26084cf0ea913060648003040613041868519099e434228cc0030ee61464064803927d6203c04e9190898300943b9927b218643443ad82591c450c3641d80c900064c8441f87730072130425e8bd717aa30a4169931d233a0c3427044c1a63a4c843ad875504b21f5c8ce901709c2467c186939b17262e042608b56861b4c84386903f061a10345a6919716910c365898b4527e64bf40864203800620ec3b980c9007202542f2825318c61d5c407830d15c6026c1018875263a13540948e5b09c2101c1e884831cfe33c2101c09510ea000c3b985e50192094c3ab880f0136080c36c4519819214646af44e1a642432c5e88bbf1706139c5b78bdd153e1382865d2dd27ba28cc51888c319b21754999939b164a2db49b98d711745293e2468485039e293a145c28b16d1357e6af90e3020d430e26d87549abf15ec407944d0136357a85ec8951a2a46bc85dc4670035099e18a826699570cdc65550b5977e2e545d98b272112)) (q (ReplayFast.packedGroup 6 0x3e6458f8f8b01853e6659f8b251f170e9c1d6813123092c7e3d78b1e9efb48a4243848503f20cc403d4f719fce225a76bc6b91dad3dbe1d18e1c9ed71db42c688269e9b1fc40594f3b946628c44f88cd92692213c8c288689e173c2c0e98c7e9e174fd40e980229daf17cc26e85e88f6f07d43db4e8f9ed24e547f3432f865e3bf2693cd2f0fc63dba649d15b071d05462ff8150981b08643994b718fd6224c44887a30af20a525a2c7e9162740141648de094e31dbc88443b594e20ed43b08b7094e329c44218b4509fe2dfc1da8b7d0ef62cb41d4896a94e30ed427f8b7f17024bbc5be889d0eda2e0c5388b78876b13fc5bf83b516f2324c6938b8316264bbc5be8a71a92a29c444988910d7e0a52538c7f714e12c4e6938b83076a2de427f8b7f181a2c4c4ab4d2799260ed45bc84ff16fe22744508b8116fa2ddc4218b450ec6349c6bc8b2c9a4f165c78a8d0f90e6343a649c3b516f213fc6db8b7e96e313fc99d452183f62bba0a8c3bd02a10ee61dc84d50a422fca5adc4d519250ed627f8b7f076a2d6c5c18e8f0dba2c4c5b8889d17022df42cb8d271c3a2cb2693cd2710e648d25b8cb7107692c4e1b784ff16fe0e7c1d28b1326c93a3e5ad8b83076a13fc5bf8b7711422dc627f8b7f1e8e2144596839f074a2c4e5a2804716252d6e5be82859fa21fc414243b5876a2d6c5b88e511cd22df2606cc0d076939a62cb82871a72451a5b8cb5b14c62cb427f8b7f22062c4a531c2591cbe0eec8ad497b877e217227fcb7d098313fc260876b107a2dc44bd883f22022d1442e935307a60efc5898b5b1dca25546578a5d1b2a2dca27fc83d16e225ec5318ae10c2618643008b7716262dcc97e883f168a362c4d78bff09fe106419b839d185a1a4434c8439112a2e0a711c1d9025125ee71185af12f61b7441d93f292f713044bd876b16f925ee4bd8b769c6307e48c6497b8c82130483d887512f62df2302c4d51d1d130641e84c10c0a0ed2260c4c10c0b000c5ba860516e22c4c41f836f16f216743858e311cd22d12769c9af0b7539a68ce810c9c6319347344e23907a2dc2606cc0d16f9382e0fd83bd0915303641d8c0d16fd0d4e0cc83532411377e19984591a56377c69e81cd2495377e22c83bb0909349e5bb8d0f8666165c3bd8bef10621efc3e58a85151a448c0fc85811b0e122418c8016981b210c250919d16b62d140648b7510822dc46068b131a1e2dec3f5928124664c32687c1fb0b3a0e7c3868e1d00e62cb40688d01879e4a6a606c84116e212845ad8843168a0e7c8ce812f162603742d784a116b623bc21c8c0d0d221aec5b994790ba930360648b750b3a32ec4488b790fd62dec3898072940f097c02249cda02a023c606497b8ed6014c57b86130b2e349c26986ff050e07448e144ff876a13065ad897716f90ed65ad8d0f10be0ed45bf883d02622dc49f984ff146626cc2608b731b2a2c4c302cced16f9130641e8b77107e1814260904b10b7297400144ff876a2dfc5ad84ff0c0a215e69d84591126409c7f6460588b24394302839110b617ac36791f48c0b04948e1913716f913fe687885f076a2dfc41e93f316e204c441f8b7716b6298c5708b83113e281c5b984c1162603741df84ff07220e3c3028b7520961a546138ca51366222418287b913b228944368d6512f51816092800304c2097c8e181230d86273468044ff907a10e444486910d2a2dd400184ff24be215c2f444c1907a0f142608605023a3e9c00185ed1f6615f40ee86d6940f2e0c44f883d16e204c45318ae1154a166c34c83750872281c58983c5072203ec54489bd1186329466c902d1ef641a4817819720cd281e34c883d16e204c46ca89af077e1d745034d658d3e44e21dacd0f10be4bbc5ad8d6519fe377c1da866516890ed612c83b524ae456c3b78b7c9bbf2c4c1e0884d1b6e1d844ef8b789acb343c42f92ef1e991b8665286e1208d357e07d90e89a1f2d6c5c0883b10862dfc5a28d0f211e2cb2687cb7d1a1e2e0c6aad137213a0eec22c8d3b0fee0e440ed80169a1f2df45c08b7710762dfc450927319ff36dc5bc4cf1867a035c1ae4ce79f161cc439782191ef915360e181c925a510ee19f88b3115e239421d854c992717ec7384a7b8cf647543798a7a98c717fc7d94283850616ea249c02d092529362d78a4c808703240214a598e26296217fc83b05fd2aee63192c0816f1fec05b47db8e261f6a0c4c0c9101106160bd8aba82eb1fa465a409582ea02520bdc17b0129048e091809481cf039c04a40e581ca02520c0c181012902d605a80948047008c0c240218042062263fc021030904a6010812898eb2ccc3268b2e8bdf134430185ee89c30f1c2704c63a65a30de8bc904c97cb01445f24c2996922e5c58b80dd184d06ae8b28b92834306ac0d08ed6980b234c5904c01a09e2e2a561c64d06c506de8648891112a200422e81b694a33e645c74a41a5662e2a50aca9f177d263632b8d8a92b31ffc2b24919a74e4e1238dc59b114d159600d87fd228d0e262fd8a40853f4e3419c8b7d066e2da4066c44d215e286c2119325090a121c7708cbf05be01ec6898afb019a025416390750f8a3b4c50741ad8aaa121c24281ad05d601ea0f4c5d10dba1a4c50a92dc816f294461b400f8dba17444698bd3001e0e242b2860f171e234c5e986dd001e) (ReplayFast.packedGroup 6 0x37144ed89b320a2404266dc85f044e461407a84ff03a210a441e883f13d2295480782b9066e167466d8b1f073a037482389af1372249412587251be9336e42f8227230a393c3b5907a81eb393c42f8227230a1dac0e8842903460ddc21f80f51fae336c83d8b1e99b7217c11391851c9e20fc807840d107a27a41ec876b03a210a460f839d187a40ac2fe8203057103d642f822701ea46120d1ce4f10be089c8c2876b0f5a209c0d18fd719b60ca207ac0f50261336e85e85731e4d068e727885f044e46143b587ad1052068c5bdcfe71121089e42f8e4f044e1fc41bb889d19b602745bd81d10852214402483a500e22c7a40ec1f5103a16546d2422796f6393c3d682271fae342e2cb8826844f2dec72787ad10be228c884822699c311447734cdb9c9e1eb469c8cdb1ed6006a66dce4f0f5a2dec77d885f1fb20744214832b10a20e6402483a504ae24e458f4cd58b1a006a65cc04910a52dee727885f0ede01244b54a178f5e2dea2bbc57d0aee18da503c64d1169203e15c838b907a2952194c83f098203d4807430b8d721af400d41d19c9e0744184c7f319b507461c5830b1c9e1db442f81d1099e1d5408587f1061220fc194903f09fe1184670432995ee203c029430990be393c267876d0eaa1fc41bb9185113a0c2c113c04910a10746727876d03a2089c69c83090035089e185822700a6217c02480c30652403c5038a171c3a461250bce4f15ee130407a8fd6940f393c3b68dc9030b11840c2432987660e2ca1041d183a2089e1de838b13ea0e420e8c4bd10be0c2c0248b1f03a20ca466a8c3d1fae20fc807883d01ea13fc727885f13d229542cd898d057226bc3ae84eb1e9a0dda0e8c30b00a6393c3d6885f0b2e281c11391851986184c41e801b20ae074495784ba844f393c2cb876d0f5a089a503ce4f0b2e0c2c029885f0eda1eb45039185044f209c42f830b0092393c3f88226940f165c309883d20ae353c37f438b8716133c26980fb19aa30f442f830b0092393c3b687ad13ea281c8c28cb91df6165c0fa81db104e1c1441892590fae0cc41bb8ecf113a285c15c4cb99c9e217c7eb80f124b20ddc44f8850940f27d41df8cb9140e0e3a1c5c0fb19aa30f442f830b0092393c3b687ad1b92342c08c81cd03b2076c02280530eaa1d6c3eb87f107160ddc7c48fd7113e41d27c4c76d0b2e215425984871a6620c47be82e924323e2283aca1710a20ae48c28e61907a3e62685ce4f1a723c3266ace4f0eda13546e48cd5024a342a66ac85f0616135402485ed0bf61804194cfd7117a4612185ce4f0f5a0eec12c92030eda398466a81d9003634e41858329277a13a44154cb788b232dc6ef504f8d8e1b0c00d504b9b52217c36e80f5230a3f6472787ad0cae4314332948b0f26413c2148b1f0b3616745148c3d05722774199811d002a4254825882b0b0a1b8c3488d46a0970324409857f0d8617c22f7c8291de2204a07ace4f0eee217c07a804906921b748258b1f0bde032483a82b8a097217c024903f195a30f442f80c920960ae24e8c7af178117be42f80f506921b7481f40f590be42641bb85ef187a227c72787790f5a0ccc6568831107a16144f480f50cae0ae434a89d0a133393c3bc833910be1eb406482b90c8e0ccc8848ef11c0620f43f8801b13d236a422e859d021a24ac58f45ef8dba227c2f790990cae404284cce4f0ef210343d694a314d141d68159010a09f217c0248fd902f9412e7eb8647201e103419c8e4f19da20f458f837d13d140fe7eb947f06ed409e3b08f1524190a0e06e8282a02f20fc8075011907a27a27ccc0c9107e295401c805f09fd3e2e19891d49df734e48768cb89c8b0efc6894d0b9a72430c0914cb99a72006c1958828844f32e41bb4099844e026267dc5ed0bd2046c72248c99a7220aa44bc7af0f7620422f7c6991fad01262f780c3119246141d184291f16225c67d9321009239441cc90b7003634e4665838f04be506c26c87551a16420c1bb4d0b8ec2363267dc7ad2642225c0248f8b0bde030c4649185074610a47288d391ed6498a024c8970bde030c4649185074610a47c5920d009232dc22c8cfa80933e2c2f780c3119246141d18429073239449908d0b08b23bec8308f9900913f664518fd78f5e2eda77dc45903f636664498fed1a75342e2f788c9230a483467dcd8d06ed31de3568c76987b1ebc5ce48c99192225e2f78f8b2642030c44b900e93d31ebc5c645ef9f164c8459f85ef16ae225e1d48ced230917be59f85ef08520e8c41f91848bdf4c841cc8f8b1192461490588970bde508408c916720c207ec4f449f588aa115c00d4611a4c632da2f7c89726423e2c464918524161eb44fa8611245a342c2f792fb046a1a442c08f6b260d184699088c9230a3f5c30849f5912e3e2c4649185241603ec08e89f48c232e8c990858d06ee0e644648bcf0f5a3dac4138bc7002a0ae435185a30c220e646da8e1713de4bec65281fb203a185467d864102ae30f45c949f597464c842c68377073223248c287ad1fae3dac41389f51df6005411a82b9071e1a8c21c888d108a28cc6cc8b929faf1604a2089e893eb4c842c68bcf0f5a3dac4138015178e0ae46da89f5135243ba44bd32107323e2c3d684591a5639441c78cb7112e3e663fb8892912f45548b3889703724e5437b80f09f17)))) (q (q (q (ReplayFast.packedGroup 6 0x2c245e48765172a2efc0018f1b0b6a2ecc385821f19da3f2c5938601074e3f7406e90511c5a2e9479b833d116a26bc4da89b9136612bc2568197098a27b43ae8c3119d6242403780369ac3133c4f34cdb94ba336c5d28b41107e2d6410f82e9177e2c9c1d3883b107a2f745ca84e71fba263408f8337135e29545b7875d17660efc6afcd5f1a25336e6768bd695ef333c5b7491783ea3692174cf67122e2f2430983cb20f625ec1748b58922f2f5c27cc7710c26165c6768d9b00a639a4267850527224d5a174cb2700a62dbc5a08bd7107a2bdc5ca84bd28e506be83d83d303f6122c243843d05d201ec0d981af0e1213e448b445f87fa118422f801a893f184c2828503093e20f425d4ccf866e249243ec10301fe2fb23c1c99b137a32946ea44e39126472444843f7999e37c2101cfdf07ee21ec66d883d171e20fc5a9878310fa4b6c7b1887b25b6217c4698d61175a295427193690bfa080a6b0cb69180a19341b18a5d173d1e0e41e8b8f180a20fc5a980dd179635845b483371bca29545d6859d184e411c3c190069bcb30141ce833701ba217c27f84e325b232e421f89512031358641f83f71ac20b4c8984d61877e0fdc689844d071e42dc12f83f719b61f5c23a81d3228d355e68990fd24e9336e41d87d70ee21df41fb8bd526422f5c59d8bc319b62da405984ff224e46ea66dc77107ee2f5c3eb909c9973103416e4c4f90923c7c3b18d91179130f668e85f90afa30864fa8fa6957b182c55e8b9e963f1dd46b04abd823a03d42fc90950d72006a528c459077a07ec705848705d2313a447c0e3001a5202403cbad1dee3012401c839049634121e2ca03157a3f9c40188071b520c4c3fc888f0d224574064887b107a20ec098915f09ce4c8457c8a51144a287c493898306720cdc27f83c5080a2d845ae815f0c9a3de2528ca5110dd2be6203840d07fa13fa55eca030c2639cc064883d10762254a4a8d570632006c2c588f90dfe3da40fc80530d1a154427e4a058b464472501c8931122116c7f346c183ea006a1e2c463140a1b2c4498c21078a1b047f386bf0626280a537cfe7148f345400d4a039d0247d24f4c1a9161e0e845a14805963203745c3478f8c8e168c763878f23291b864f194348d771fdc352d0bb11291306518948286ef168c35281030bb10ca632686e08573014453785970c2a280c282849f01ca506c0ac427d899a3a4a0e8c6b9250503d635e91528187217c0e89185107a217c0e89185107e27a442f81d1230a030c00182b90b3a193407a8da91c9e403c13e837706523f5c21484c10f260ce483244299c9a3f9c835432990be07448c2827d06ee403c4f480c300060ae432683291c9e1b7482584ff01663934229906b0fee007c4028c3d01e2075c8bf842920c633b458f427da01e217c0e891851c9e21ec5238fd70eee1aec42f81d1230a030c00182b913d20ca472780f51b5209f43d68cb90fae1f644138abd15f216143268dc513b627644d990510dc132e62ce864d110a29a451989b3124e0d3c8234a4790be07448c28cb910ea291a65cc85f03a246146768e4e948f217c0e891850186393c3d680530eee165c6618613234e209c79688128653393c42f81d1230a030c348832906ee291c00182b90d2a32e2194c329148f217c0e88a468653393c42f81d1230a1a441948cb9a34e3f5a194c85f1c9e07448c2869120d60ca20e8c6bb0ec607425ffc0e702b1072e26684b5039504ae3018051025637940f88fb31e5a006a50bc6cd1e05274619985971df9225e3298ec88d77030c4e84227981247520e8c84d01eb217c07a9185018607449068cb883a3217c07a9185113a0ddc06482b91fb2030c6d48e4f0f5a0ccc0e8845b272a350c2ca86910d761bdca358c3d255a2bbc50b85a3085235c458f41d19c9e217c07a91851fb2165c42f8e4f066603d48c28fd90f5a22741bb8cef003607d422e848b0732030c813885283471d9419b821f06b2254c4a689f317fe37cc43f8c2a81eb20f47278ced01ea2c7a00fce03215a007a07ac9e910be030c00182b90b3a218c4308e4f01ea3f5c44f8377107e403c8258d8b09fe26bc4dc80b31c9a114c835898304961604766862705ba006c0af842903b645fa07ad017018627a442f8003057216744318da91c9e03d44bb842881eb0cdc67482dc8187393c42f81d10852089c8c2876b01ea1fc41bb80c310c2218c44f8fd7107a20fc83d89e9201e2c7c19b839d06fa2d6c61e40c390be393c11391850ed6068c0618b1f20f63982061c85f03a210a41139185107e403c19b8897146625440d182310092030c66d89e9043e37d266dc85f044e291e41e9184912f068c42f81d10852393c07a87f106ee1f5c113918517ea0e2c27f41a390be07442148e4f01ea1fc41bb8d39036a1f5c11391850f720ae441f900f03462c7c5238a251466221444386a7088a225c41e868b13d1291e42f8227230a20f44a889b310be089c8c2883f201e0744214839d066e27a406e864d0b3a37d4407c72d0b7d068e42f81d10852089c8c28e4f0ed60ae441f900f066e03d43f883770fae41ec41e8cad13d2054c61e8a47211a28c453040f590be068c7278227230a1dac3d688270b0a03d427f8cdb101e3ee442f82270c324612407c85f06ee089c8c29017163e3f5c42f8227230a203c42f8227230a) (ReplayFast.packedGroup 6 0x513c85681888c3f217c01c893101920dec66c89e3081a2eec506886f0c3e0884717839f1096222c4058c6908b23c1c87f922e8c3f33642068a0d10de19443298a73156a032400e89fb067223645208f070e1a270c30f8fc105561e62520ca7319b21034506886f0ca2194c00e88d911e223744a288d50c9a00e45dd8ab510be24c4064880912da0dec19c87810fd64274445839f18e20d6c10c888f1f823e0c3804a0d80720324404837b177646b459a87ad01861fac4bec77b221124c6064880900720dec66c840d160e21b464480c31e621fac8d68b350f5a42748848b630ec239aa404c03919b2103442f92c110da3cc45dc8a8f175916d62d18a0c831324c44484039907a009e01c8027031213de404806e8313009c0c4896d06f63364652840d10be0d241e2815310de1eb406184f719fa1fac1d7c89308720ebc9fb44f7971e1fac880909d165e2d741cd8a9a804f062401c8cd9194a103442f85b5078a054c43787ad018613dc5c7897d0fd6009c4f4d23320f2044a27bc339081a007401c8ca5031216d442f83c502a6336443787ad09ee030a498c893087207749fb8113053a15e43d344f7994a186430084e70b7603745908a950fd61ddc27b909d22121e4a2dacbb3172a16d43268d8b1261062601c837b081a0324037828b107a06245ca8bd7019201bc9398b6f05ba24c630c8b2687ab24c41ea4039907a00e23c9c34913d22cac1ce8b0c8dab0e746f18e3a8bfb021c0b741af8cae227c3c9403999b221ec2fe803910be4b3498e879280730ce4206837b035e000c5898cd90daa17f4520889f18ea2cd4880803906661fa47c684e589ca20ba63ac37b081a0ce46828ced16352906206885f07b22c1c7f187ad0fd22902589c5fd035e000c43d8cd9081a217c1ec914d160e1eb47f18b8f0fd21dac520cb130f4917f62fe81af00060dec5c7876b20f621d458a8c75074e2cba2fec1af00060dec20683390bfa3a3436ac76b0ee630146828b3a8bfb0e641e883d318e906be43d8cd9081a217c0d78153148221bc3c9889f229a2ad4539859d198906be2fe837b0daa06bc1cc83d118eb103419c835b18e20d2454d8fc320bd06be2fe8c750b6221ec66c840d171e06bc53f8ac10c9a3462725c76b11a531d61bd8c751eca41ea63acb87081a0ce458c8cb91a0a2d841698b329483217c0a98c748bfb3364206885f0bfa29dc5c58ab9175229047258d1990de33163d787b90f7600744b6837b081a0ce47c3902d0e1e1c9479c932f1e423d122fec87b081a0ce438589c3052206bc5c38bad0bfa03e468c4c759e7e1e4a2fec37b13c6087c3b28f5706bd06be148837b19b2103419c83490b3a2e3c0d78793229a17f4880905f165e38bc1af839b074e03445ae9013162906be2ce829112da0dec206885f06720d241ec81530c4218041f791010872417c63a81af1c5e0e9c58a453f8e4a2b0499e8b9e803b14fc572801d04b720f4580401d99b20ce429f8ae5003a2c1c57e840d10da190406187ad06f646b456a896d13a22bc43238aed0e9e437c12d80171f464c643d2829d061e0fb46ad843f15b9096e4248ee715e20ccc206834911c6147412d8ae9198a1f5c3d28a190cca521c568425b81360f64827825b0c7601d40af918d1cba15dc56e4cc5814e02ac34c8e8914390076040807f00fa016402a8057113a228c584874f15e22bf4a4a8b7b10221c344e185a315d20074856918919892deea4a8fa321922dea547c8a31911201e1d4839f07562b5456e8ad106661164705453f99b2103419c853f10de1e4c4038b01113a1d3c2ce908c900f32941a48f1b15da16745478af1131a201c793cced15a12a3e78d8aed0b3a020403f807d00b2015402b8339151e3d547da4a8f95fa0dec20683390ed641ec5688d05151d3c6e66c853f0f2616bc1bd861d00061d3c44f8af115fa3c6c3b580dd20f62b4229fc5af06f6195c3268af115da14fc58080031e360374568861706f63c9c56a8a9b07362b743b8897a9e3716bc001840d06720d6c1af8f1b15a2087c56a8f278ee641ea78dc5af00060e9c547ccb915aa292e1698adc8a7f19343a78aed0cae2bc41bd840d067222743328ad10a7e166c2d98ae906b643541cf8adc8a7f0ce4206864d0e9e227466c8b0706f6270c29f80d70e4a0d7a29fc339138633643a7889d160e01fc03e805512da14fc487894102de081c9d6453f8672270c5478a4b0e1e40b4459453d8a7e14f44374a5b865607ec3d0848b00d249aa468c07900ea1a3229ac8cf11a2339460585350a7e296c2df4f03845a0db277ec0c916b220ec5ee8a551706103408f806f164e0e7407c93769def01bc5a083a917b53b9e3b780149dc7102c99747118e223b361a289249d9342dca0183908aef0eec84a8391209e27d42bb85f09d271fbc3d282b525753a0630c86c88407080c99091cf233d39863dc91292895379630983ca99fb201c5dc4ac3980a2e3c5d68b6915862e7a66dc357235526d67718b848d93375425386e319fa266a174cf05171101be41e8cdb17921c2c5a08765107e2d6410f82e9177e2c245458acd172a000c5d98f1b0b6a01bc41d8bdd263a33b459383a71fba414419e833b1c5a26d44dc84af095a30c412588b30546376c46c406f99b60ba45a0883f16b21b24001821f17ae01bc6768399077e42d2037cacd1516)) (q (ReplayFast.packedGroup 6 0x10fc9fb82010cce21bc0af8b3d06660d241ec8651175e2024487816f0a9a29944ae8a33111a1f5c7364809958a00bc459870f138622e42d286b11741199e59e85fd8f5a27422dac14706f63364206885f07b2227443683890b6a125c21d45b586920e649f0873300c110ee19c801d002200bc66c840d10da2c1c2a0872513860b6446e89450dba25b41bd835b0b66086c1d7862100122264997438986f646b218dc76106364ed444e803907122a5458683af1dce2c621d7c01119b22c1c16c840d10da1504017801d075d0c6e01c881f056b087c0084147802200e466c840d0ab20ad421d814710de0c6c5d785ad9dce448218dc039158a0044017801d12da103419c86530ca20c6c1f793ad059a3dda18dc03900220ce4310821f167a1dbc7aa8bc4828f163c15a843b0b6a00e45628559013a218418d8baf028e059c3dc85ac828f0044017801d135a25b4206833907de4eb44408443088208040a386268b5b004416c87ad00722b14017801d0b5916d601c8ac50ab20274008802f003a33642068b0710da1eb42a082d906362ebc32985ad9eee20245e68fa3043e20b41998b3c887700440178039003a3364206889d160e21b42a082d906360e2454a8b19075f194c0ef88d887131d841d58c6e86371eb400a8e7901850ad62c78cd9056a227458387ad104e1fb406142b58b1e0044109803906f63364206885f06720d241ec8b23056a2e4406e8d0519720d6c59e8b6b07320ccc149883104b21eb418d886f071a35041c4804a856b00e4591858f013a004400e896d06f633642068339056a2dac72e843f073a057c9fb8201059a0ebc54d8b3d066627e4418882f0f5a1fb469c886f179a190431c843a875f2c8c34886b30d723bcc5d78ba10666168c6bf8b3c856b084c890858f06660eec7798293105e09643f681d1287616d45e64011831200e419c840d06f638bc1af80d1075e00442fe885f25f60e641ec82b516d60e6c1ce8b3d16460ccc0fd848b26be16b40ee94408b5b2c8c0fd83330916343449c42b5867200e40c4840d06f638bc1af80d1075e00442fe8bdb158a217c97d802d073233644f182b5167a0e9c59181fb202641844db81190cce163c4ce901d0ec2190489a886f179a1eb47d18c091d9e47542d649b78c2a055a4cec03903120dec19c840d06be034442f801125f638bc1d785fd056a2cf41d38b2320262b14016839919b2163c29e8331203a190476791d510de16b65d78b910522331229ec1fb0b5a1e8215ac18900720ce4206837b1c5e0d7c06883af002217f442f92fb0dba00b41cc801d12da33644f1834907b20ccc4ce8b2301ba03645c882b50e66163c778882f0f5a0c6c3f68d6910de1cd421c8bcd138614f49fb8af3054a188410d4733866627d418d89d0856b0ccc5ed89e30ec23b9c3b79135175e2f145e68c690e161eb44e187330b46129c5d085f301ea173c7d191d5105a1e942c782b50ccd267601c818900220ebc199840d06f638bc42f92fb07321c0607181fb0f4227d43bd85ac8bfb217c97d839906920ea41d5889d00c24cfc59383332026038c0fd87a113ea16b4773876f133a3d545e445ad8b1e3bc44178ef300d243ea103c349075201841cf8b630a424f82071c3331c1502f6022801a80230dec19c840d06be3364436819b160e15043d683af005a38bc0c48039003a25b40618781040e16cc05e85fd01c60eac1ce8133074e2b145ed8b9116d62cf48178d5d11ba2f144a2801707de4eb49978f77053a004410287e30b5a18747988e330be603d47d187a48b5b1f8c46a8833043616b458584c5146627c43a54017917e2444320815f0c42086c0b78baf0dba06d4507863b1e2226dc0898017024642522feccd9081a21b45838541003a23cc81788be840f0dec19c840d06be3364436819b160e15040168e2f007200744e182070756034c562907118bd081e19c8cd9160e030c3c0837b081a0d7c66c840d10da066c5838541005a00744b68339205e40b445f88dd122223cc4a2888f265e193410343af86f60ce4206835f005a38bc0c48039003a25b466c885f265a2f4c5608b0710da0eac2a0819b018640bc3c088bf11ba23544798945111e16cc06b8700840f3364345840d10da2c1c4b683390b66035c4e1816f03824fdc57985fd040d077e66c840d10da2c1c4b68339075e077a498c27327ed077e39289c28313202c01c8bd3031224c40ef8a03292a200400d41df9016077c5e54931901648ac0efc1891016217c1a483d912620e641d4839f07562cec5b48b2108b207ec7058cd3090e4ab419681df086e3f9c00d8f710aeb06cc2ba870492630324405840d19b22eb453f801d06f631c4498886f0ca2194c506822111b1283640580c9175a29fc560833912da0ebc38689c29263202c3c08e4e91333364583878101850c6e242843d0635212e6a187f70d8243ea405c80b0fee1fe400d845d101606243fc88988b6b16d45d747b5958a2a0c5f6443b93f625b45628a83175e2dac5e28fb102d205ac79c843b0f6a1f6a405ca030311202601c8a83158a00744b693f715e60aa40b38ae28b6b2e842da8bc48c3f2ebc4518ba6875f18847e0820127590626064880919b200e40c48baf174e228c58380c30fd61eb44b683ae831303244048cd9081a24c430f88a30c8e21bc3d680c30fd6224c4b687eb0072) (ReplayFast.packedGroup 6 0x295457642b590762c02100c20104ef210c58287691d523dbc5788add109a227458484a115f9077e33d84b90b9d02a605482cd03be09dc41f884d160109de3b48b01107e02a20efc1df1609080641f8b0083bf20fc1008b0081532bf416c827715b2077c1359005024e083c13182cd160a077c8028235015224dc00e8ae11e9a113493a8b09056a2c041c583bf1a260b8e7708f0a85b309dc56c82e303be40146f082d9119a2c2216cc1df059a2c142039005046a02a449b8cd90fd20ad4580838b15da0b6444f8af11b82486216cd08119610ad61d490be84ef1fa456c82cd160a077c13b82d9056a02a216cc937003a2b842108a7484ef077c3f48ad9059a2c1416c8235015224dc00e8ae1080631743d28c0302f21e72054c21f0152029413b83a9074e3c9c58042d983be4012166cafd03be0a3a15ac23520090a3e3f487bf0f4a1e8c414882705920c1c2b7854300362a0403d8879034e30d45a24201913a228c10042078ed62bf2100cb0927a22bc20efc76d15f906262af86e681c707d437e891e818f0f243d04087989e2f5a037c06f0c2613da037cbd7010e44040374087907a20ec50a8bdd0c322c9c30084e7172a2efc41f8b59131a26bc657808717ae2d6403782d316de309477e8f36810f1d7403783d109ce2e945e480030e163d745d98af71abe2e0a017c5fb0c0900461bd8039031202fc5ed8011235a2d02008c1df01c6062401c80bf17b60044017801d12da3364206885f06722efc97d8a8f160e21b416c8541117e1c9448889c3018e021c0068201264d077e0c480bf17ae0ccc01c8bdb0692077c1cc83ab267e1c0459341df867200e40c48011017e2f5c1bd840d06b6278c66c821317b6034419989d10ef62fbc3d6948710de2c9c32080dd172a181c2e79357094e34e48fe8bc88337274403481478c0e3fea071c189017e2f5c01c896d06f6103442f8339028e4bec19980e306b60f7c0c78b270b960fba071c189017e2f5c01c81470666217c97d8bdb12da0d241cc83ab267e2c9c071843913ea2bcc29e81671dce2eca0a3c189017e2f5c01c8bdb12da0dec66c840d06720d244368ef90326125c5df83ef07564cfc21c80e3164d031e66c840d10da00444b693f715e608043108086817f062401c885f002e02fc06392fb056a00e45e981fb167a2bbc0c483d9028e0c546c0838d1459051e01c8b3d079e2f4c1998938818f02fc00b801112da3364206886d018e051c9fb820119b22c1c206886d0a82004416c802f003a236401c8ac506721c940ef80871385051e008802f19b22c1c206886d0a820b6400e8017017e031c45f896911e600e4097837b067210fc4b2872507620d6c4e185b30455031e01c896d06f6103442f833906920f640c5865d0326125c5dd83ef073207ec21c9260817f005c0088213007225b41bd8cd9081a0ce41a4889d10da02fc063865d0ca6064c24b838907de018421c8333040e382c5d38ee7290d031e66c889d160e1034436854100220b64017801d12da0ce445f88dd122225140a387251386066c1d78087001a08041f683f3088605ba043c01119b22c1c16c840d10da150400e802f11ba251445f891112da0ce46d7932f018e05bc04381c11261066e003808300122ad45478daf051d051e008802f19b22274583840d10da150416c801d117e244446a80bf002e25b419c83490dba07ec1c487250876270c0308aef08724fdc5798201018e188410d816f01063f2205fccd9113a2c1c206801700220dec19c834915820ebc5d680bf1772051c2d7868b08761c941aa89c327b24354980414797722b0442f803907b206241a492e519b22c1c206886d0a82004416c802f003a25b41bd8339171e086c0cd819327b24eb455e820105b200bc4b68cd91b5e1c9499789c3128a169c2d288ba817f227456083af175a217c01c83d903120d249728cd9160e103443685410c82004416c8017025e00bc00e896d06f60ce40d78ecb117e237446a88f3128a08646d7853f111e4f6408e8576802f062401c885f002e4cb42ab8bd2802f00e466c840d10be051c9748017017e0b346448ab5075d0b3601c885f25d2199458c40bf802e3364206803910be051c974886d017e39bc32b8665163502fe66c803910be051c9748b0701861e0400b840d10da150400882d9005e00744b6837b067216bc05f93e106b6125c45f88dd11e62514332888e817f336401c885f028e4ba458387ad081a21b432080c3141e005c77f8ee70666150400882d9005e084c00e833907760a4c12880b50cca2a5458d8ecb04321c9446c88b31386169458b81230aed005e66c803910be051c9748b07081a21b42a0864100220b643d6802f0426062400e896d06722c8c7988bbb0c3a16b40d78ecb11ba25141668b3d0e4a0ccc4e180bf16d60eec1498251230a08646d78a0f265e02d400b40bf802200bc66c8b07081a21b42a082d9003a22fc488803912da0d241ec8e5d018e05bc05f854d0da90b361a4826b2775051e15a80390b6a2c8c0a3885f06920f6459e831b16d60e74166431b87761cca166c5b500722c8c1bd840d06720d6c06e8f831d7e2b1436e8011005e00744b68cd916d6397421f93f704020b34333886f0636236410d88b30c421c3c4e1431b99b2103419c803900220c6c2da837b16463afc7c1835b01ba2e444b68b6b1cba))) (q (q (ReplayFast.packedGroup 6 0x2a043df883b0b2601f45e2804d167a1dec78a404d90762a040538bdb08462dfc0558fd310822e442ce833900fe087c3b2804d124a3182053c7bf16e1013610f807f107621045c88a8101563f4c2ce842316fe0ce429684070f0201345d08925129a0d640539366815719dc21540a79502164c41d842316fe0ce4203884117221efc682835f16460344301897f1f89013600e883b16fe1d9410f873906722e44541885f0ba2166c7f0804b124a3e1c4b78fd313c225344de89ef0d4601343988f211a0a0d7c11e88831f76035c1688feb07da0714225404d803a08fc351859d0eca0cdc1cd821f0db2251c4e18925195e26a44d5893712b62534553827b04f237b41ac835d009a0b540cc85b70a6901fe41d870b0e1a2f145e6807d8eda0a3a01cc153052200e4a1c932b120e0cdc8484017907621d403e825b263a0b4c0a0883d107e04c403787731d5a005c3aa87d700720e2c053403989fe06ac5198a3112ba00e448c40178ee60f4442e8ead107621d403e825b263a0b4c0a0883d107e04c403784ed00fe1f5c3a982970426029c52a84ff015606ac00b8a30814f3cdc6c7407f899e12f441e814110ea20ec03e825b263a1dcc1e68565013a0b4c1e8883f026201bc3ab825300fe0a6c19682b50f5a52343ea85490f56238c71e8de105223cdc0a9890702f60ffc2038c81014e30a47078f04856b1dcc3ab8253099e12f441e814110ea20ec03e825b263a0f342b2809d05a620fc098806f0f461e942838e3d1bc20e2c483817b05223cdc0a983ff080e320443680a7144a287c78289b313062934312880484b70f443b987e91f963e3419984e483572fd4119888482831dcc0ea40aba74e06ac6688886815320f409883271771029e5af8b1116ba2d8406e86a3140d01fe50c8e250f4901f63b980598ff6138a02ac65f1ebd00ae00e802b1492013a00ec055160201f400e828b15d9007618d807f160a050457480a900aa2c0405380ab003a2bc402c86470dd2276c4d9883d15ca4144098401d80aa2c04309807f160a0074326825b15c9007602a8b01003a0d54658401d80aa2c0400e82b515a90d5602a8b01003a2b541aa8add078621721aac31b02822ba402a8b01078a2c241b183cb15b10c6e02a801d1421096e02a825a856b1de457e40a980aa2c0405480551602007456a8afd056a2bc444f8b090e9e20fc00f864715b22ba441e8d5500b22b9456e906314210ad602a8b01003a21d456a407d80aa2c0400e8ad510ea0ad403e805516022bc444f80a8856b015458082b5107e2b6215ac01d15aa01545808a4b00aa2c0441e814115d201fc582807d003a2b5402a8b010ee62b9415a8aed14aa2b8401c840d087e28c460f82f715a241ec57842b582822ba403f8b0500fa007456a805516021dcc05380ab0c9a1a8c1b18ad120f62bc48cc8d1113b61f5c4618e9d1d75050602a8b010c020154580801d15aa440457e407f80aa0ad203ecb0900aa2c0400e8ad50ee60a1457e4055803a2b5403f80550ec21d8c57a8afd00fa050458487f11976337c19992331de63432166c489105e07d416643158b2a48d216cc58f1de61bfa02ac05510a50b362c7801a857319ec7f2407f80fa01fc5788afd02822c2400e8ad505071dec2cb8e491fce2fbc4e883330fee006c0fa87b700d21c1203fc1410e9e015400e8ad511462bf458288431082025403f8ad8812b0ccc04a4141803a2b54450889d15e22c1457e80b19a1e2742052c7c9150102561e789388103025403d407f814a2b4203ec05510a1016634986990e9d015657e814115e2007456a833301622b641d5839f15a22b7402a88a1161234ec22c8e03112624ac02bca171fd901560588ad907562b441cf8add003a2b541998399010201fc03e805900aa015c0288b1f1b6e3ed2058c01d15aa02c456e83a5008e2b42058c2830282007456a8cb70162377a141c01d15aa0a0c56883a515ba0ae457a809784b2480c04b42b9961205046ff8af0850700740238ad482830e6400e8ad502822b741cf83a515b22b440fd8afd066614840638439080e48a4218841d0b2a2c141038b09113a0a0c382869103ba3edc74d846c850719042aa90a2840f16540dc845d1fce006c382855525ed05060a08ad107562b6457e801d15aa020403f807d00b2015402b84a110862c24582889d040e213413b87631f6909de3f98096840f00745f78ad482832bf40a08399003a2b54100c3330a4227d44dd853c82830e640a08ad903f6007456a8afd066614843d0880713ea2c242c7889d160a2a043e4843320ee1c120a0c01d15aa05043bd8afc8283007456a82b915f900760a08b01003a0ea413b8ad8803b0504580807d00fe015c040805500b200746418fb48283050405440a5814a029c572859d0c860a0a0a0cafd003a02940538131107a2b940018aed0b3a19346768ad1074e0a0a00ec20115b200748478b00803b0074054c83b160900761008ad9003a2bc405480570102016403f805500fa20443d781410599007602b808100b201fc02a807d015220443d78207003a2bf2103c141074e2b441668af1040e41ea166ccb10cae38149e2414195fa1dac0a0839907360e9c42e8add15a2185c8418af1113e2c220a0cafd0ed60074578889f050a2c2200ec76b014a029c83d883d15a22b9406e81411202329400e904715c2) (ReplayFast.packedGroup 6 0x296c1854009808e511c01e8047022a00245958845038a066c4de8a31109a1d8459d800b00ba2cca005c047165e2cec03e800a80bb011c01f8b31022a01741058091168243bc1b990ea80bb011c4228b2f07920db40688285208e2d0402e89ae8017011c59d81c501922d040058869143e21dc02ec007165e295c5988ff918ee010c348869928822cd2005cb3b165e030c393871d001601747fc8b2d067e3b520cdc1c5008e2cbc595812f19b206ac0cd88691676030c7e7805d1ff21724596419b83362cba0e2c047064106ae00e8007165e295c1948b32807b011c08a8321008e04544228009079200f44218b3f06da3c0c17381ab01922d044268047165e1d844f384bd09aa031c5988b350d32195c70787270f0506ae00e8007008e2cbc52b812f16662cec19480c7137a2cd44268761241a279c43b84bd21f22cc201ec047022a039442687611ac24832004c0471656211420e8b2d067e011c2188b3f2452101c0048b39007a21320cdcb3b00fb190432b9053166900f63b0920d16761fa42c987c1104d002e9068fcf167500266d7870d109a28949068927167621dc7fc4007807a00241cc800b158a001c55c8a9d07520e7c54c8aa100831dd44ef400980822a6403e8ab515820024303800715720ccc0a0c59717de34e40fa819b012f361c383407d80162b1403e8140808306ac02040859a86006a03ec841001100f64228009958200f40058ac500122a5403e8a99000e2ae43328851153a0e9404b8aa0807b002c562807d153200f40428acc801301f454c803d159a002c56280071572002444e88a115822b2455a833313462a043e4831480132b040038ab900fa2a643b7800b158a0144428804706662a746b1800880fb01f40d5c00b0ed22b120d4ce51010734e4922407d807a2b340058ac5109a214c44e83a9035501060058853158900fe26a860319f500f601e8aad000e2ae464e8ac0807b2aa40058ac500822a8401e83a5073e0e8c0e28a94807b174431a89c512c6001c55c803f007a0e1421c8cdf158101060038ab921062b0201dc4a114a1002e41e807d00161d7431a8aa88017001c55c8771007600f447f800b10ea3794309883d20f62a6454e897b15522a540d48214801726bc0038ab9156a002c064883f15622a7441e8aa920a21b4c54a400b80162ad441e883b003a2aa44d7807d155a166c3de8acd0d32275c50f808314860104564865720d2227c707898d145e21b4373853705b501f60038a5d1571002e41f8a9c800f002c0038aad00fa1d948f98a9880fb1c2c03e425b9126224498c8a1680fb002c0038aad28a227dc465825b04f62a6403e8fad074e32b454a427b84b651444fb89630016001c5568e7707320f0c5fd425b8262002e5628007155a002c5668ac104b609ec143ce03142d09ee00588951599096e5608007155a002c56690ad0529050645e8ac8815b12846ef400b9582002c5508141152a0e9401f80410ec6348c4fb8963015905060058aa102822ad464d839f0746071654e8047153105060058aa10ec600fc01e814112be454455280ad07320e7c1d18a9d1532107465140ad807a00fc63780ad03572b244218a9c828300fc02081aa8017002c0038aad0c062f8c2688141153227d48fb41418016001c5568c8307323082055c6bd03e5002e54a800b1532029e1d68c8280172a540058a9d0cca021644e88a115822b240588ab4801736dc44e8843159100261cf8aa0800f029c55885a3007a010400481410bbe26f46528007159a0f1455a80ab0eca2a6441d883f107a3ab45648a9d1552263454a4009801202aa003c0ab000e00263b18ac4800f010401f80a71562168c01e86a30bbe27044f98cf3137a26b466c8085001600240038a43038a2ad441d8ac9113e191c31286271d3221b43dd87b9032217da0e2c0ab0eca21d454c41ab93e6348a0a0c6a30d2601bc1e28ab48157029c55885a30e164162053c30d158a029c55a80c91bfe2b32053c30d158a1ce401f803d0082029c564866d0ec62b04420842b155236a456b40a781922b341868ac500ff22746db407d8eee2b02026c3412935012e3b68286808700743ae8feb0212327c38d8889060a0de4475402185860aec0bd81710a3601ea00ac7bf107621044218b9116aa01f45e2870b009a21e45b8864117b6005403b80790086151c34085511fa61e8c3d493c9177616743eb87ed1f461a5401082c327060ffc0af817b1ef2129426689cb097a2e8446190f880432dfc16283390042474405393a8802b1efc41d884316aa01f40268879108201fc3d187a91f4602ac53e801519c242c402591e31a8d02ae3df883b10862d5403e804d00fe1e8c7d187d70f522f145b88bdb10f21c2c4208b911fa602ac19886872162038c246848913a2348422b83d6815716743208c1500f62eec0d38695014e2dac19b91d1087210fc1ff8b7e814f286c7288b7f16460ce4086407f80fa20ec5e287bf10862d540268b7117b621e4320870b10822e44283807f1fa646fc2ce80a7182a01ec5dd81a70d2a18944e589ab124e3d7419b900d16fd029e3df883b10862d54026887910820cc434380e30b2e20b42448fa3087207746e684571a424d6203fc7bf1076210c5aa807d009a21e44208a7d0cf2439c74980150c5e0cc400d8d4519c2351c0254015907600548128a7c809b)) (q (ReplayFast.packedGroup 6 0x741a9451b803a001c67344f7800e15a202dc007003a016a277c01d000e2732249c007003a124a014c0070051132e003801d099513b600e80071a3d1396003801d11b5138e00e800713a512ee003801d20cd09fe00e827e8953007400389848833007420c444b803a112a252c0071b6111ce0038980855f001c157443b803a001c896442b803a001c7f44417803a105a1fcc00712910f7e00e80070d5d0f5e00e800714150f36003801d1e710f2e003801d21490f0e00e8007190d0ec600e8dba875f0074904438b803a481a1c4c007003a35ba1bcc007003a3d2a1b9c007003a3e121b5c0071f8104ee003801d027500de00e8007006d00d600e800700690da600e905486cb001c73e4355800e3f2219ac01d1fa90196003801d00c90c9e00e80071eed086e00e821a864b001c3314323800e0074254418d800e0632009c00700250c8600388b6862b001c4574311803a001c7cd430d800e00747d04307800e22ca170c00711550b6e003801d17d50b56003801d11c90b4600e800711c10ad6003801d11810236003801d0119099e00e88be84bb007446e4067803a019a116c01d11b1084600e8c0a841b007446a41f7803a3eaa0dcc01d000e235a0bec007003a35b20aec01d188d056e00e8c3e82af18549be414f8726388c1c741498b461a8c6bf414590762db20a1ccb316fd03963bd84fa81232f6c5bf8bc516d61c2c7ba403d8eea2562004c0e5056a180c00480911092181401e8e1516b503961e482b50122002c421884901ca032499683071f21002e0fd860300163fea072c009056a024442482db007b210c0fd8603108a011c1e4803d11a2002c9968335190a1644914409181ca48a415a88430122180c0048047079221241b48157029221dc0a1920d02ba0514239801b109e4a1497d414990924b040be8e150771050e301859310ee48340a2801b02860cac0a485ed0bd613bc72386d6828b21248b683268287212400d81b9061903960488843056a180c004804707922124106836d01ca13542688143029e05142f5817d02b61b3c186415b803606e436b4143a41a212416a81430bd6056c0f886d700360cac34b41439092046c2f3801b1a860c32072c3c9041a0db40fb8079056a2114421809102a6180c00480471092050c2f485ed0d22046c0a2822d01ca45843b0825d09fa129c2a98545066a1db4243843904ce499c10887a30622285c97d93a31e76222212ec5890b26006c9dc877e845b12cc94e84fc841b07dc03c8047045a0834105825d06d6024442182b50c06002402383c902ae0b4450b903305c2179c0be92410ebd05f642492c102f90b864249033258200140be415783e2046c0ab425d90860ad43018009008e212412e8bf3061a4834424808505ab4b044274085a15a0212168c6d728520c520fbc091056a180c19081f706460b4417081f10dae0b5479642e186460ad430185ed05a20c8c15a8091064207dc4228603008e0f2408d86d71e5a15cc0a284fb06da02bc1e4836d012201d417382e11e16120c201935e85a30c8c16882b486470ad419081f71086002402384d5062907de1e48325142e116c1aa81f700f60c8c2424355942e116c1e48486815f02bc11643258c06211402383c90bd209742e685eb09a2006c6a1845b09761664282814909060c8c853889a86430ad4301804710920c840f8835506ca17a419284d101090d960fb807b0792285c191869686ab1d84421800910920c9e97d884e864b0b4426a877e8287050c1b64321856a180c1e4832109a213bc0ad815d023603b400d807b06461232190c843056a180c1e4884906424bec96085e90372285a190c7610012213a18dc07b01da3c0a18ac849061b4bec0be40e581ca301c0ab4307856a135400482db808e05f216ac1490bd9050e0a185ec85a3180c2f440919086002442480c901210ad6421800900fa21420d5c0c90792107465e845303563b8424281f10662008c63f80e51e0509ee1838cbe842b2e1c3498b88835710742f2419b83362cfa03ec3c9008e002403e81ab07f2071670e8b3a8357214c70e920b0337228c59a40ab906e1a641ba83790bb101f603e800910862124048d2fb10a101f64218009109206ac1e480ab1086066c2c881c500fa024480e85470aaa18540fd92af0e0e01e410a882709f623e47d786db02ae09ec3f48f09004a472a13dc3652442247426787530422039210ac00912d507161e480911086066c2c881fb0c2a1c1c80e8555001210742438451003616044b58826833718549148845015607ec0048047079207142cb8ffb00fa1a34076819a838b21240d5d32d10a102ae42480ab2882210c996800910a1066e1b6815715ce4ad420140ab80120f2442486b30d6e006c0488843015504562278e9081574d5442840918c2a07ec2cb8a5b1ff5002600483a30122210c5b6409180120e8c0488b6311463d1c0044091803a001c00483a30c2a210c5b680ab16de0f2404881fb14be04bc08a8691108a2d745b485971ff6066c2468487066210e4767888916c20ca4518419b8c82101c0348a690fae431a08ac009074651045b440ab80120e8c1e483f916d102460fd889d16de0c945b4407d8c2a07ec7fd8f6914b6121c0058fe726be077436d405d8f5a141c3d3403d83f60f2438180ab203a1ae42c8801b245224ca005c5971ed2) (ReplayFast.packedGroup 6 0x2e4c0ac81150b3a2f1c3858bd50eee32b442e8b25077e16240864361907a2e4c0ac81150b3a0dec7c383611702172e20382e289cb26f44618ca5146637542dd84ad09c9155e5198557146d162619b8b6c82f705ec1ff452b946226b451989b30c9e16ec0c7862689e70b4c001446787960832119c8650b9500be0178002836f0c3c344415997aa457c3b5828481ef188441e80f7009a056443d8f991e6d056603780c90d22013407b8159046503de41e8691036e3cdc02680f714aa13fc41f801700bd0df649f82da857b0694785428b81ae037c2a0415982b213fc09883390f0220f465d8291230e030c6d4919484672edc5ce86990d2601bc064831c82b3225444884670fee0af2026c0a702b23cdc145804d002e08c2026c85f014e056479b931d00de227c41f930917322204348804d107a33b452a914d163613fc9ef83a71dda0df46828641129a0f8c60e41598d2205645cf8cbb1736085644a88910fee0a520acc691112a029c348906b09fe1164119833f036e032418e8693176e168c0ac8bb50e2624944d78bb919da20f410a9187107e31146e741598d22116c22e8a46814f217c348859923c213cc97d88a301922e9c053861719761a4469d888b02b20e7c282c07d169905663488d4302b2214a0cdc45d12550566917876702b2066c14a801b09eb0ccc4954159a45e1d843b38d3f0666066a053c5a31146217c0ac888b08b2496491780a7169a12d61d58956814f04bc6ef80a70335056609783a502b20cfc19b92ef169a32f47a6841d1cfe48bc69b8c830335056608283a51a86056425a843908ba30b400d89610fee26a42ed8853097a1d8439d8755176912d692c84f51e2648ba0acc105074a44744e186730872256c92c838310a61d0491740e781ce301c0ac40ef81de12d2281c5a3138512d61e7852a85cf134c2c68502853317dc263429780a20f0414b8ab70035046608c8be4852f01441e0850500f6452c25a829704a2506c5ff4297852e0b9c14c45058972162428245b197622ccc18e8baf0ed22ecc44e847b863a21345d7431d975a20fc5a5883b176204546768b1908f62e5c18e8bab0f9e23343f584ff1126202c21c8e74863b20fc5a58697166633b458c83a7043e20ec5d88115063a1c34a1a89e113d627b41258c7109fe1a2c7a680b30cce2ea43eb8df316c111ee00f8114863b1a5c5d6811516661d843b28285175104560988bad0e1e2e9c08a87331751045608a84ff10923f4c5d8840d0d2e2ccc5d6870f174e01bc36a897716c104565d6811524321c3c5d38665063a11ec2d846d58e16087c19b839b06b2288c0d1837b0f7613da18ec7c10b2a1ddc4184115907e2d2c3878ba70d2e2ccc5d682e316c204543d6831d08721bbc38d431d85c62eb43878ba70cca045460181f915261a5c88b8489063a208436a9005175104563328753022a1c723a9c70f174e2eb43328fa30fd211440fa8ba909120c7436a471d975a1c3c5d3874f063a1b545d4876b1a151b5641f8b4b0d2e2ccc1718b6107360cdc3878ba7175a1c7410f870b047e09e449b8f590da91d3e416858f0b2a245c00d42e3877e344c22682e324e919960988bab0cca2ec434b8b330e1e2e9c5d6871d286a27844f6806f0e662ea43a68db516c208d41df92148e671a5c27c471d8d2e2ccc3b2871b89f22ea2387c1170da91c0644f8f72822f21247e98bad0e022e5c36e8f370b5e054c08b8b61107e2d2c8318ced16311c0636e811700de2ec444f8bb10b5e054c0378b610d2e2ccc0988337043e0e6c28c841314ba2ea438587651eb213da08bc117077e18047e58bac822f01bc5cb86dd0b5e0a4434b883f026220ec5d88153113e017c27f83bf1a2603ec54489bd194a336484881171499155e4d988c30aad1a5e4248fd3107a1a5c43a81528d2f1a5c36ac83d170d1a5e34b8ead16311a5e34b81308da7473444346af8fca221a34bc12f10762ec434b8407081a13fc3578a2510ea0f443698453090e39fc1ff46d387a22ec479f88690b6a1eb45d687790666442424284511f451abe1e889b31b2a39dc5cb469790762ec434b839d16c21abc51289b31b2a306c5cb46bb98ae3fb234bc83b17620f4406e85af0d2e289435d8ca91cee0a4235dc3370d5f21b443787af0f9e21d479f4697936625442dd883706b51a2e27f8e4d0d762242343ccdf1759199e23188930b0244dc8d081db03ae45fa332c8491fa5198e04f809b022502de6a590ff08a6513c2bc857d016d091e16a892f048d19261d08c2a84df23d44a1826e8c6b3ffc6f886a10eda1fcc54b462f85520a9429a462183d22ee230bcb190d262c6a302c1cd072117de4c882d48bcf07748e345e58246433a2efcae70f55172e1688f5a83d307a45cf42bd82260af400d446b91e208b2234c46908d517264638d3923b2006a2dbd0b9102906760ce821a8b6b030c43445b39b5e2f622a1c393072208d42a145ad828624922cccbbb17424fc434980c9175d15de47a85348ad318b4314836b0c9208b22b2cf3d167a44f45b5455fa36208322abc9dd0d9115360da816c8a8b1c2c5c54543887214f213fc9cb144a28cc31386251c7609fa2a0c2e1041914fe168820c8a7b4ec489f404d967e227c59a4007800e0132021c0070085007600e87b48653001c00e83288a6f001c00e887c8a6b00740038f9e86a7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37f208bc5af003e184c08b8ced0b2e1ddc4bc8e73234e014c35e905705d3127c00d85531985045e00f8875003e184c51081310b5e295418e859d05d2045c171c3bf089a0b8c1c8838f08423c2ca058f1d04c90ba609885af14aa0c742ce8117042b0efc22682e307220e3c20f84211e1610141878e1a822f2da419b8bc311a62c8459d821f0e1633a477240f982ce038419088f2803f20fc00f91f3042900e64c18f78803f04c400f81170072032418e859d05d2195c5b488d3167603e4590401f803e08521e8ce4d215a285c352401f803e00e210ac21519da234a01bc39b006d085609884eb022e11cc07b803901920c742ce82e90cae037482889af137227b43ae89831212092c9cb8627042a1e4c815901f09fe02cc83587d71fda06d41e88aa7116a18cc7fe8b2b098607dc3b2913e87a32d7c19b82dd021a101c3898d8720fe2e743f5827a842b00e4064831d09d60ba482889af0eba03dc2d781170cae0f442ce8473272e217c385810d1b1e390c19982150166114c7588fec89d7045c23980f7007216bc42f8b1d09d61df46c7833307a234fc10a82951d62044a275cb1708e6045c07b803905d2195c064831d0b3a2c4458e8a53161e2c343c98037866e04e43858609043e270c4918839124a3b542628937137a27bc618824b135e12bc2e38cf10f7a00da239c4f3107e297407b8473022e00e42d7885f09d513ce41f84730b5e297407b811710be1dac6c744eb850a363a239c4730072337c46944738072392c1ea8cbb11a50fee94685f0822f00e408b885685a7225462b8cc6822f180401c8d3b077e00e408b81250d9a285c234838f22aa44aa08bc5eb0d9a1b3c23491f4807300e4174806f113e16bc32b811709fe295418e869505a506be64f8983111206bc44243298d2a327c4c18889060a2c2c31381c100b50b4e2d784ff14aa0c742ce836f05c6101c8408a69143e327c4c18889035f0c1431286270382159c02d4117826200e4174806f113e195c2d78027035e28c450f8117040704c419c883f00de017c760892505a613cc6d4831d0f021a543858388822f20fc2d7859d00be13cc08b40ab82be49d2054c0b9031e05b201cc5af0152000c174803901561ddc037831d0d2a227c32b883f19da017c27f8203110a22243eb843919920cc419583fb2102101c19443fb8d2a0c142d7859d144a28a44d989dd180250e46478f810e163b0c23982d48653312c3d688270b26163403d8c3b0035080e34a859d113e195c5198a310a5626cc66c8c8f0b76312c8408701075e037419441d5993e260c82140f98742087c65540ab80de16bc001831d107e2d4c4698b69066e167444f865716421e4c06e810d17e21c9461340a98ee207543b8803905d201bc44f85af0cae03dc05580a9107e44c452a80f909a6133c101888522e21f5c3ab8f2b0582098a101c0ab11a613aa07cc9e70eaa1d6c10787d70ffa45542e28e3e815703dc3b8803905d201bc44f85af0cae20fc676805f09fe295418e829101f23e3406185b51852289450f89b31186327ca1c8b51110a02ac3c740f9897a134c26780f90f5a030c84990050fd2098c1078f2a81f3227c7078c2881530ba444f86570b5e217c101403981520ba403785af07f6295418e86950b3a04c43be889f0cae00e45b48b9f066e0d8c0148b210c32139484889d90d9100e605482e900de16bc1fd8a55063a1a5409883490efa227c42f8657066633b466487d7110a28cc51889b3007102a607c80a887f704c4174806f113e16bc27f802714620fec30b869510b6045a30bc60122024f7403743fb85d204c403781af144a26cc2d78027146227644de83490efa227c32b80f71c760feca1c8e8116bd17de6458aa689d716bc7c743b9958601ba174cbb905d218043bb85af02620ee40018bb50e160c742ce8ced163613ac5b18337124a25347728e73185d13ae17487770c0225ea174c4eb176a16bc0019187107e04c43858ced0b5e13c407b8b9916360ba46ca8b63135e1d744928feb27be03ec72244eb8b5e185c8c3831d09e203dc5cc8ced107e3114174904716c626bc841875d00de13ac2fb90ee8c2f16bc27880f71732295441f84ff169a009c4de8feb133617de07d84bd19da2c6c6ee8b63077e3c341c884571a71176e05983bf0d964854689858122f516261c08dab0279152e1a383e5062a223435482da86c3315449287950f2e0d142868509054a1502118c31500ca22320acc83b002d04561838940802f05645ea883d022a20fc5ab877717262f745438ced164a297406e8ba326e6138c5de92e1002e2cfc9a083a704622db41df854b106a0ce45c08a551a260d8407d89bd2225152e1ae894d0eba24942eb9115273508c66bf8418802f04545ea8a5d02b2138c9708ba319da2c9441e883f16ae2e4c00b82d304622db40a9906289c721d427c411597aa1ddc41e8b93178e1c2c08a8ced0b2e184c592883f02620374880897b1b362cfc9a08b6d097a31aa08ace37107a2e4c2c48ba3000605645de854b02a604542ce8bc70e162f545ee83490bb62cfc9a087651c5a12b46768b93150e2c9485580dd021a26bc45a89ed0eba13146c484e28bb716245d1883d0006054c5de8b9302b204542ce8bc70e162f747568b2521560d8c08689af16da0ce43ae8b81222603ec79145898262180441e800302a6) (ReplayFast.packedGroup 6 0x248218ed19b09610af619e830684d3114c94b40a589ea2ea40528ba7063a2ebc13488a108be2ecc5d682bd0c1e337c5b0845d022616c47b78b328b630ccc3b78ef288133f4450b426989ea2ea418e8baf04d22d2c2d8840907522ccc12c8e5f13ea480c5d645b18b622d82307cfd11a2a12da2d8c31d175e09a46cf8b4a8b27108c229906b11263fb40eb8c2289eb0c745d7876304d22d2c0528ba7109a228422f923f12ae2ecc5d68b6107520eac22c8b33163213d46cc445f814a2e9c18e8baf11422eb40428bb2850f0f2c5fa4085850e42cc0424269908609a20d2c1a518fd09a618e80a517622ebc30f8268857b1164343429788be0af420240a5814a2eb213bc3bd1d91029605282970ace09dc5d84567902e20643e48a8515021a0c0fc84890e0a0c640ee8581003509de052829710320c745d78277113a2ecc3fc87f71fce006c42580690f6d0a5e18e8baf052e2d2c4e8908f1665145e76c926e840f09d453280fd02b5046601087a2814b2eb42cb81191762081c5d680a5063a2ebc28b8851113a214c5d987610b2620ba28bcbad02322ec410380a5063a2ebc413882d0ec20cac7b88c6f176504660528bad08f6145c2b381190dee208c24445678a2e2eb4052831d175e0c0c43c8a8503f2121c2448399066638745994517975a0c745d7829716962a042ca87c9104e20b43b083331af22cca23dc47b15021a042ca87c90e0a11fc416447b8102046454288231d2d04662ca81ef24de209461c4081860621e48918a8480430b0415d80210036145c8de8080814b0c745d78297169611ec08c839f07520eac5d88b6116662c644fa8bad0666163c41680a5064111ee23d831d175e159c7008bac8acf165c5d6453b889e38e223dcbad06662ccc18e8e1d175d0a5e18e8baf052e14ec44e8bb30ace2eb418e8baf052e14ec44e8bb3040e11ec3fc87f7052a006c0fa8d3d0b6111ee5d6831d175e0a5c103847b066616c66418b3288f711ec18e8baf052e081c429456788d62ea229dc277052d124619983c7090912063dc821088f71d847368bac88d73f44a4a8a6e852f210c5d84277863a2ebc134c851040f09dc134811907320c745d7889d175a2ecc2508b61074a0e8c58c8b3303f614841998d37040e48a213bc119063a2ebc13b8b61074a002458c427784d2046418e8baf052e0eb45998bad066613ac23d87610ec620bc13b8ba8852f217c1348b19052e00ec2d842979632011c08c4269863a2ebc30f82691e8e2cca134c11907320c745d782970ec21d8c5d4846b16c2495c134925288d70c745d783a5008e2c6214bc31d175e187c426412b9cfe483a08cc12b169503be30780ef052e07c408c42018e620d44435412b863a2ebc1d58b19073e2d841d48b330402047484a812b082f0c2c631412b863a2ebc30f884d0ec204ac5d64201863a2ebc1cf8b6107522ccc5cb8201174e187c20b8ba900662dd40088a31109a1d84911890d1ace2eca100c31d175e0eac58c839f16c20ea45998399175a11ac18e8201175d11ae0fd831d175e2274956904d1765105e18e861f1b6e2eba204c31d10a22eba1d7d22d001106660cc8416871b2254624846886cf11fc240836c8623049c1634269871a456a0e7c333090a34dc88481cf1a7109063488890832f05145b58841111503fe19e80ff01a640020a2c83d16ba007c0a2418d9b6e2d92084c9db144a28cc0cb86e310d221b40c6853b075d03ae5ec8b6d13aa2c9205bc83319b226b41b3405d97a604245e680b7178a005438580c917b23cc45d7944f02122f348bb8ba10b4611642cc880108a62dfc0a18b6b0872038441c8947124e25cc4d58a2507da1894437829d00b903867988baf1742168c2cc8bbb15061044206840f1386251c5aa89bd195e26ac35a86250c4e05ac4228b9101d64a84070853108d504260648baf08a62dfc22c8143289e10e45418bd3215a2e842cc85a30c2604244208bd91e620904188840d266909060648baf0b46114c22c8143124d04260648baf1742168c22c859908a62dfc0a18b6b289e156421c8bbb15062e4413489c31072251c4938e351daa26f44d58311092217642e3856711ea05f4084840911da23cc16882e104ce090416b88e6881311645b58ba101922ebc2d1859908a6050c5bf89c3137a17640848bbb128e26ac47a8caf01d610e45418269124e0c446b8887b0812038451f840d1149184e3c088fa881309a45c88baf1742168c2cc8bbb1506270c4a389271ae226f465789ab06221764075856711ea0424133840901c1182649383108bdb17ec2f643b783f60edc20e844d090d17b626a876d1b9239ec09185ec8b8b20f45c54593865620647b845678a12192c31244f3879e3bd2275c3b30b2a163c4fa8f7c8773165c1818ffa86430ccc4d142e9860e266208bccdb21d5009e1ae894d12aa249465787230b7d007e00f85af004e00be3bb859719da21d48d3832100a61ae435e82e91fe1009e08b84ff003e16bc41f8027005e0c742ce887514ba2d4c19c840d16762f0c4698b210e16200a013c01f107e045c27f887516a62e7c59d8c050b5e009c4ad801f0c260f1403783a7280240ac5b4831d200625ea08bc01f0b5e295408b8321107e2d4c1dc849f90ea184c4bd82150ee20b8a1dcc01f078a16bc1dc4473843e3b92190c7770b2e138c8d38d9b0afa)) (q (ReplayFast.packedGroup 6 0x1a1e99f85408ce7482c16946679e3e1502030c06108e908ee69c823a8c9744dc50b464580fa015a31bc637014918e631c80a48c7f18fc052446188c20e421e0c11d07820e4a0c6cdb710a206341d28b1c817f38ec05f8a308007000c811405d80060172075c00301d515960018564851b000c1464599800616622d9c0030b6516b600185ac8287000c0a1401d80060072048c003012118be00188fa8c43000c55d461f800636422f0c0030bc1060e00181828c37000c7ca46198006461230bc0031fc11806001944e8b8b000c996456980064bea2a2c00325a514be00193ba8a0b000c9a6450380064d6227fc00326f113e600192c089c7000c8f0449d8006259223ac003167910260018bba87a7000c54143c58006186a1e1c00317990efe0018b6a873f000c42342d380062f6214bc00317410a460018b9084c3000c5aa425b80062c8a12cc0031789070e0018bde832f425422a8ccb00bd0566182844a81c336dc53b40c58c4a18ac0e180c481931ee49238ec713b214bc37140c19e82168c0608ffd128e26ac31340b78b464652053cdb7163901f600180b716f61fac06480a500fa2f6484e808502b22e845e285a30e16029c3d688cd01c105163b286d881c3000c5b58f3102862dfc2d68a1f01c221ba05bc7bf014f2dec3f5889104b627a203ec8cd00062dec3f580c9014a4274042815900fa2ef45da8b6317322ddc3858763067e168c281884d137a029c6ee923f0a0a2c6a03ec15916f601f49778cfe80fb05645bd80850fd6427406480a5028a02dc0cb916f245e228c2d186930e1635c4592807d25f102de0ac80850192029405b85a31e5102de0ac80850192029495180b70d263ca205bc1590fd603240528647016e21344ec8761241a1b8c199925a828b21ec04284e716f605643f5909d246643244498891003610e43488145109a1d84839920c828b45bc917888b11461c2c19f8d71150e2e4c59283c30012051205bc9ad0c4e336405b8c8907c2270a0acc08516f61fac65d8cf902b108960018b6b174208945bf4159822607744494153800603240528ba10b4616645ec8f310c49015e0a98d7b0d96096402b415388c60e5c1c8839902a60984148885102b10a4600184630d96337c7f392c082b3000c231839702a646145ec82611cb611d40af8bd30006032405284290fe22eec79890d31d321a4450b8a1f1742260c24e415388c60e5c0648153041e0564202415384b2118c0a942598136027c23180c91af647d4189829680af076c7f3805682b305640eb86ca8407000c5e941a5937e28920b5c3bd025105661fe81a50809046608c87a482a70e5c7918264828b0e7c5ab413180063dc496040f78ff2006a06dc5b90b76036c25d40b380062a0c5bf8bcd02d6059c284406f949e21e200bc4090c1d000e00183c5002e05141df802f88b2007e16988950ad20e3c18b8a16802f000c41e8259003e005c52e915f010a187a00fc3d31d55005e43d84e7107e0f140ac80b309fe007c07b8b85162a2d1c2e28ddc800720f405984ff0c0200bc03780030522138c43a883b02a604c400b8011081a007c8a68a31171221b41018a1e89c720fc05984ff04b220ec7b1861684b31ddc271406f907e20ec00b801f0ee23d8c5c4914d0c022e1403780b309fe2d1c02f801104b228c466e8d5a805f20f43008145005e20ec00b801f0a8a21d427c8b8e8a8b20f400f8b8500de02cc27f914d17120bdc51880110c3100be0a284e30c02000c148806f016613fc41d802f002e3cdc00f914d0a8a3dd2300c0b309fe1804271883b220220fc0178617802e017c00f914c8bb702240b745c5802226f22b4c8912256285a200c0c9014908262b486450c5106be3cb862f0f2902ce41d8017003e176c104883b002e007c20085c5026206bc0a2839b0c2e20ec00b801f066e100431080b3047e20f452a829125fe270c4ad8ced1a690df61be82ac8c4320ec00b801f0bb6100441e8b8b165e1d9430b883b002e0f44037801f0bb6100405981af028a20f45c68b8b165e1d3441f89ef0dc22d1a30bc83b002e007c80d45db907a192a271c83b0c41100641e8400893f086428444018c2e29740598b8d14aa02940d7814505222e1441f8b47066e2e3c41d8f4d09c633b400b806f1712379c58a8e951bba08543c489bc816702cc0ac801f107a00bc5c740b3907a295405281af028a20ec00b801f14ce2e244838b2f016620fc5a3905f066e0e6c5c788cd00de453436a8415082613dc4f18cd90e2a0a843808067131612c2059c83d14aa20ec00b801f171602cc0378e41229a2e24052849f080201ac8b887ad0b97491c5184401835e051441e8a551076005c00f8b8b0166127c0a9883f168e0cdc4838b2f0736417c8a68519080e100457c82c1036e1d5c42c876b17c102ce3fd80b2893f1fa45c744019076005c00f883d120e295405281af0872114c29d929300de45343fe8c970ebe2e1425e866685c706dc9498400842b168ca3e85d8835f20f452a849f14aa20ec00b801f0bb601bc10a8a5d136a0a44052836f07b2054c8a681af143e172c43642158c96295417182148ccf303c8754665976a4eac5c5464b9076005c00f89068c43005c30fc01f171d186641f8b468c2f007c0ac461389fe2dfa2a0c06f17b5142628685090a8116c6108913289eb134400d445f8026) (ReplayFast.packedGroup 6 0xfa41248e5f052e11d42cd85c3043e3d7441c8caf04961ef41af8327097e00b2124c43905fe11d410f8fa90f661ec420483d304b6092406e8be706aa2544106865903ce237a124c36f0e721ecc20483d304b603745f3895312aa09246758caf066a16f417f892d12961c9c23a824d063e0e9c13c439185561e1c2a087b30f621c34087424992aa32bc6c582379d8a096a06fc0df136625442df872d1e41043e20483d323a222341aa8a33041a26cc4a886591e421cb41eb400d8e7215043d987b10e1a0f4c3d683bf087e210c130800d046e0aa43c391d1111a16842cd836506aa28cc51888f7125a08344a8895d12da102c7ed8e5d05ba0e6c0b08249021e0e1a11bc00d04c20efc21f870d07a608dc44687d70fbe1f8453884750aca087c1c8840b18e63c821c8c211041a0b6c1aa8927107225bc4b18ff307e908de5198a311fde25b484b82e107da102c106400d84c20efc21f870d07a600341558219072216741e08a71077e11d42b28237157e3cd21e0c7d71a7222340da8a33146225444b68f210abe0fd21c8c43f1072474447387d7046e29c423a42398786186410180bb02ba192c2a08259000608e442183bf0e1a15ac5198951087e474451c87b30f620f4c13093d308ea0e441aa820d08163c8416e872904b614f411a809487231c3415582190486239a11cc61907a60f0c204870d0f6602ec2a0815d0f62080c32580030aee0964421826107223d7441c8c171246474465789a9049627844f98439078208e417f84750eca087c150913f1e4208d4018928719e20e9c12d43c188120f4c14b86330f7a0c9a1c8c3d308121c343d985770f62167c2cd8297047200b41b28355131e083432c839108ea0bfc4468a33136625448458f20872319642cd82970b3e1d9410f8f2112a625344aa89f3193e277489f8d25111a08d426384390aba4a1c37281e704b508e638682ab04320e4423a876504721c5c47389f687230aac19982ff111a28cc51888e912da27ec11a879b0a0e0f0217fc3bb066610e417f848b00ee47dc1c8812503f90f061dd83f507da057c20380a50782293a2bbc59d0c86249c8e889cb0882110c2bb86248c970ce4316c84304c115ce32c8a088a7f25cc1fa43f387e60fb40b3832688d30fcc3c6862c88c7050c8e9415d82ba1862138c1690483059c29f40bb8c3202ec0aec841052102ee1e186190406057405d827082bb09040ae8271810a0a5a0aec4090802190c2ce87b30f621c341e987ad0ba2224c44892330cc6006c2b988270ec2210c130873704b21dec23a80370e760efc32584630c2502ee20484010c860f0c10187b30f621c342e8859907a61f5c3fc87f10fee096400d81b5017626f44f7815d1d72030464a847509861d940fb8744817710042d183c307a632944d689c30c96373c2dc8f790c2602ec249815f03fe30620aec2030812100432185a3078618643d9870d0ba216640ae87271baa3b544d789830c4a3de42c98613068a02ca0aec7f104b210042e88599137a3ae426185a30bb203ec64a89ef0fee1f5c38683d30e8a08d40ae83bf08d209c239dc4010ba216644de8eb90986325438684090c8603044f785a307a600dc1df909d0fae3fb43a281b503ed1cde65d8cdf0cc60774370801a8c9726b42c5850d0c4918ae26184ad0f05162e4d689c31ef20d141e6445b92ae2f1a06ac0d5006106de0db82630f4a1eac01287c50af2149a1f5c9fb135a20dc41a879907d618aa176c64b0719012e5a9841b04c221440258261073203cc2b2833300a21dec69f94871b0a3a9c17684848097012c130845916a634ec0428cdf20622d3c1cc83bb19062ca2025cb5309422d4c02582831651012e130845b16a611e439b8767169e165c0258fe724b111e607985210ac9116e130858b01e61cdc5a9876108b63f9c753807d0fee163c417882708f20cc454687048b17116c7f38ea70b1618547b4473790a60982399ca17024a4c7a392c33926c11c8e12f8c928db71b2c00d44e58d4613920d1c39b0345031641b80c4839f1dbc0e7411980d604622c9c0850b25187630e86da8daf187436b468d8c3a1a3231ec61d18fd008e30e80228a4f187429341878c3a061a052c63d014918ee31d80a48e3b4f3405241818302029228fc51f014919c633880a48cf319e4052417382e60292318c631014905e60bc80a482ff05fc05246778cee0292363c6c701491ade35b80a48d671acc05246b18d620292337c66f014919b633680a48cd719ac05246698cd20292291c52301491b0e36180a48a2b145405245258a4a029228ec51d0149136e01284db13cd1b462298f23072e1014107830f04ca286c87f80568193196c06444e58b4613920e7c3c7039d0e8e1d18c828a371cdc28d453790be3f8a21dc701087514ae2ce852a897711646cc41a98eda06a20d9c1b30da10a2e2d18a5881c303841e9402d805a0a2a0abc15709f50006000853686a700b41a940718eea01c20a6c3c7029900c601884ba8e372134169470f88aa2ff22c9c4290b2509de4fa827685cf1db417346f78eea298a142c76d050909f62fa827c8ddf0ecca1046e18fe63daa0d6c06903591b3e1e38aa28d9b181c56746cb8bf625e2010c2c30041021e043854088e32a14238461f80fa187a35ace630c251a9644583be8d2f4bbc309468ba45e0962344d16f052d))) (q (q (ReplayFast.packedGroup 6 0xcc42a08925135e25341c081fb04b603744078ee487030cdc4e1895b152612246d2801b0e9e10e46298f010fae47441c086a3052d07be2118879182a0cc40f788311de2207437e8a9300350f0622282d08323064430c439da45216546ba439b873a096a1c0c5e90be217fc07d825b073a0e02143c4a31205064600682030286184c1c88291077e0f0c3d6862f050e0644200866d0a8221e420384350736166c14b86b10c764634681439b907225cc1f68e5d0f0e057c8e886910c750646143859d03210a1e21c843f11de15020c8c927146620e44b987b30f62217c36e83d30f5a0e6c1fa83ed032205a4203820d042228f445483c1050e15021e0c879182a0cc467786011c4d0e6e41c896310be1b743d6839b0a82210c0428261052e2a4412d85970c2a3a3a1cdc787124e474451986a90d4e1e1c1548bf505a228ec454416792de28cc1f783ed02d2059c3c382a9041a223435382d08723210430c43878c861674086437d93ce042c09286ee820f18fc31d8547020d0b7e00d893b024e0b7a06fc4db01be354a19ac02d0c750bf617e837c82cb19e40b242ff8c96184a16fc18108090ade19b861300ae0efa153c837052e16640ac85d881771a5408440b9906e1a548048884807300e44d7400d88121eb430c80bb0a8205740068613017220dc4218423286209843208337077e286c226815f034e0ff412483bd04b639fc6c58489135e0b7c4c1807b0cee1a547bc4249889a0ff490a9325090a3a8437c42398d223bba0b2c67700f502e630c800d0c2605741e180bb0a82080c38687ad0172000c0b282390b360a5c12484390297210c2119431215e0ffc33c8677143205fc318807b225e463c198801b0302121424484d703fa052c2f8424982ba08e42cd82970f5a0f0c38686190176150400686130172000c0b2820304920efc211943121ae286c22686790cee39fc626424982ba08e405d85410172000c12c800d0c260f0c10186190f6610243d682490d3a22345198a3113e227ec153853d0ec21d9413c8474854f15042cf85a10006096430983c307a608fc1218475060e250481e8c510ac6370c3b082798666028c2f742498b360a5c2cf85a10e1a184c0b287b308120f4c124869f111a28c44fd827904860c1c362427988121a7c4468a3313e225741c38cf301f6040425e8c1304b509261b7859b052e1eb4386816507a60e2c12489f713e6258c51a838706fe223407d839910861a4421194310aca19e433b8cf700f617c429d85710afe524a124c59b0b3e1ec43868cf31b6a1ca4263898f1326265c1b282b50a1e0a9c62888e7140108e605d85410172000c12c8619001a184c0ae83c304061c3420483d30f5a249c4e18925146627bc4d782390d22166434f869d04f243c442186df04923b542dd8261089a1c9c25680d7077e056c89f42798a820f0c3098259000608e42cc86910e1a10e4124c541000605944218423286242bc13083ff0c8219e433b810d02fe01ec12d82b721ae17340c042398e1a05948e884391086108ca18826107fe190433c8677021a01ec12d8331090a3c641de847527a60efa0b2c4090d2a167432191d1124e10e44e5842315663de205cc00d02ba0f0c05d81650812167438690070c8616742a086950f661ec438683d30b76249c4e58f79031e099c488859d124e272c51986251ef21e1405c816d038222320b2c00d0c2605741e182030c321ecc38684090f5a059414b85990b3638d449284bd135e166c421943104c219043de8dd51b2a3dec018825b0eda3c3437081ff03521d6c3fa807104c505961018619001a184c3d6816482df0f2c443416588463ffc3708d390a7605fc1ff40df805a1fd48ec400d82ba0f0c05d8541040618643d987b10e1a10241e987ad0c96003434885990d2a1a7c34e884304c2092417f816512a208e406f82db0552249c38685a10b3e09e40338267133e24446d1816f0a7e280213cc59f0b421c342058f2107da08644b8801313fe267c6d140df92a20cd410880df1e4208641b2423992a21c343f089271fde168411c416584c20f0c1e9896f13fa05941f682790816119a0b2c26107b20f0c1e982a905560b6c108818b081615140af81650c7618fc00e8677091e01ec294944d0ade524a17fc43f049a0efa124c2610b3210242a0869d0d3e0f0c38683d3000609244b789fd072210fc44083bf05fe017a1c8c69d0d3e1a54348827905520aac16d821106ca24944d787bc84f30fd43cd815f0a0e18fa124c3c30e1a150412c895113e2249c7f785a104720bd411e847506661dec2f7423987a60b6c00e821104323c82006c3c30c32080c05d815d0c9608e4006862c805b1b1c361801a801b15043d987b10e1a10241e9802d001a1f7c3f0810f052e166c4938f5d12de32bc4d487bd1fd6084419382db037e0fd2087c7d71ffd0036016800d0a821ecc3d8870d07a6092413c8391073616842cf810f111a08645198a3112a225b44fd8f2107ea019c133899f1222176c6d1439b8a821c348e843918e1a10241e9857684f31ecc20483d30882110c126859d0c863b1412d827920a214d47a742798c86167406f89cb11e909363b685c90d8e049477742498a821c3420483d3052e166c2e189271eba47444fe8caf18a21ef42b18326805b00342a087b30f621c3420483d305520aac1c8843907ba) (ReplayFast.packedGroup 6 0x2b6a1c2c25f029d0b0e3c081d3003a0e1415582c313dd0e161e982d503ee2644197c4c70e950bd641b83e70c4d06be148859d0f02074c1e98923124e47444ff89cb08861e5c0d7864f02f90bce1df84630c250b0e4fd918a822b045412c876d0b2e30543e59024855b1d843b786d908e9045660a87cb0596165c197847505860bfc3b287d90e261e040e983d307b2210c130833b067a253c4f089ed18aa08f46e1879523160ab424c8114858730543e58597065e11d4389866d0cfa0a442ce878103a624944f08843129e09820b3c3390c25008e12c838504b6217c36e87d90f02074c38980b10b2e11d40118167150a159c0fc912307721d940a386910bf60a4414b859b1c3213141618f93138622a44de89ef1476362411e82d085871e040e9838504b6059c54281f9028e159c1dc85fb0b2e448c21a80b108ea1f6417f8a93108625d400d82610d66253c16189e107fa31541444167816211d480588792862059c1308407219a184a011c259070a02c402984750b2e1f6443d878103a61c4c1e986410cda19f460a8f2f06061a0c14882cb06621f2c48e859d10621d841c786fb0046204c17a831906260bcc1098c6913c2327c4f68c55124a370c38b879523161f6c24c854b215e184a011c2910b3a1f643c081d30e260f4c2ac857f09fa129c6a78ea51f8e123c01189e1193e27b462a823d0e9a1c5c8c583bf0a96286c309438f852216742cb878103a60f4c244843924d6006c47c85fb052e0b0c3518613111a47441a38345146214ac28483ea870b1f64389838515020c8423a90530b2e30541c783310f961d84418438f90820a440fd866d086616741de83c9077e37ac13043858b2a1a0480e42fb8a4618da161c29704b6165c21c844d0a76114c28183bf0a82107469b810508ea43bc1d089c512c60e1411a823f240609620b5c44d04be0e3c0b583968343163c6d08c65058606842108579208a1c12012c0251b42319403b852681e7096c1df80f32112098214cc1d30786150412c80031d0e1c4c9818dc31a4e1e548c5869f05f6126414c453d8cd6102c91483310f86038c246450f8f321e5c3ef850e88ef1dec14943a98c9a31b20cdc56508ee0ea418b80f281ef0ccc0cd877b01ed091622287e5048a1b4a294c243122907c600891b4823707c408d44f389463cbc80e85911501136e291853a89970dac745830680d7424c03587a30a46149428e853b003648640bd44bf8d2218da21ec071013a10f2251c9a310f20cb460a447d82fe3e8c08c44798cda21e218bc31712f90fa64428dd70dc50ea62b280f308ee0e64199829a816f021405b829687370ccc1d4429b80a21dec6c282ef053503ce1f480f30736098223bc69b04050fbe0fd83ef0f990ba617490c088d308642654351a32e278c66c89c3205e21ac3808ecb0b4a019c1a8898b09621cd2100c9e319b208021f7c4690fa2153c1f7411b8236180c3ac4469865a0bc44d140f78666442477880f688cf148c359863688ab147431b44318c8218da1f4c3bf0d3615941df80f3062e0e641f4877b00a20ccc5b184310d0e228422a8d84862f02543bd8333062e04b43f9807088ab01443bd926d0b1a01c45b28db7077d10f63bd8333013e1634464812c88630efc079856500a20e6421883330ef602540cd8d3f053645541058e25221110c634d83be87d30efc1f48b6887df305438443e981e6159423c944115fe179c04a43a98f922a1454084f2856705e405242af86920ea403041d3801a080a0c8c3071349059e1d3900b04c1057685b84308103074c1cb40759d9a0aba013c07900ea1a32006c15d07d21eb400688790c3100361f48167001a06441e186410c3219b460a86830b3a0cc41f781f503f61bec37e825b010234e421e848507320eec1d9847504c2037410f80270672184c50d90af0c7a008c159826527ea272221ec1f51a72096438984a10fae150421c844d08ee314c309826d0b3a0ce48e886a30bd20a5a1f7c00d0c323054198866d0b3a064432083e9078612246d9848d089a27d413083bd0c260fbc12d825901ba1c4c60b8ed2881719ac337807a87d3003420583e88863441400d43e987d2059c006861915021654a1e440b9e5e18621f7c00d0b1e1fcc181861887d318bc14b83ef0b360fa21f7c291108a0a4400683ef0cfa18621f7c29107de1eb4205926f0c31102e420843c87e707d469c43ef801a486433d840a87d30fa413084310c310fa61f48613084618621f4c167001a1eb419c8c17129a18642038a810b2a1a0438281fb13a2096c682847482cf00340c883c307a61eb430c862f09421ec43d985411082210c148826108aa0a5c2cd8467080e108c30983391eba20e449389ab12e60fbc0b3801b1ca2315c12d839901ba1c920b3c6910ab21acc1f9816707d211a2233c879182a1bcc3788303066216044fa848888ab210414886b10616167422a832b07de22c443c43ef90860984420829108aa0cac705825b01ba101c2118a810c2616541f792c30e49102e3d694310c310fd628a863687df0cac18b882c87db48642ca844d242a0e5c23e8fe50bc61c121eec38100350f5e0bf86b70c750e062c786b30e0906461c08191001a1eb430c866d28610e4617a82ac8703064406182d307220a442ce83bf001a1eb4211884310f218bc10182610c8230543408593066e)) (q (ReplayFast.packedGroup 6 0x228432184e50cca1dec48280fb1502425467b85ef08720e6c66683c50aad0ace43d927304f104360de8041056606f4020813b0202013c39c810c85671ce443d82798e1e0eec199877b120a17bc540839b19ee12344fa8e7f1de6081e4fc863e837b01041dd833302b63e8c22b86050915056e3df897c82770eec211844d19ed04360868dff173104366d4810d0ec63884539823116ed04366ff8bb68203010400a862f10820434058813b04b20efc02782970522166c02083d30812166408087d714e20e6c421825b04c235c420c4101809e04ec12c8041002a0f0c0068843020204f61cd843c8277013c14b82910b36010400a83c3001a21ec39c87d9004616643bd82f304f2210c1cd8100821b21041488041002a18bc1dd810d1f4a0962086c3bb009e0a5c2cd8041002a0f0c19987390fb2008c2cc877b120a2a0467b8439089a0bfc8e84101877e09840cd829704b6041419b829101ba166c4e18839223a179c4de824b071e10fc0de801906b60b3c17e40598d460852027c84310820104027839b02360c5a027c13d00820214027854116b22c9c25a8bc8809f0104042813d064a12dc0808a8503161f2c199877b120a2a0402c8165040e04341da804f0336326c4ab8bb4809f36a4148804f04b504361dd870f091a00b473f863a809f098419c800304b210241e9826b03360efc086804f0b3e056c09d420782f2028c19a415b866e0374652837b05ba0d7400c82d70e560d547a9820c827710fc4ad8a3106fe081c34e888c82030ccc3bd8905150225f42f78879123a0c6415f404f84d610241e1810d0b42000c12c800d07a6013c30982790f962a142c88165092a0aca027c59f0b420cdc06e843f1886090c1aa88cf009e1624080815b0d3a15ac51989e512a23f6c2154059808212dc199877b120a2a04192813d027601645c48dff1715016609e8da9064a0104199859d09e60eec02c848d19ee078421c850511421a543218e09199914165a693df163631141d5807289e716746d4826b033615bc83e81678ec62ed45b2810d163904ee09e8041096e36a419282610522102412d813b070e01640b344b786661dec4828a810f7e25f478a8fa31a8a361c6a3446f88460922011c02307850dc60fa8457091504f6020876f066613544828a81027a34e441793bd19a904f66a28d871ddd04ee13082910c5e0efc204825b066e0e1a086c0dd066e251c41c810d195e33d412586550cb216f47728221027600ac07e813c864b02c402041e98846071629d848882e707d4336863b0a2e05cc54241b7826e37b202cc3bb0846113450d8bf915f642bc73f936f058d01061018843001f0104025800f055e071200bc60f1fa210043fd9233036e50a400d400f8082003c00b80932099005e1dd802e801f066c2ed804100962da419b819b080211ac00b860f00b22ee40f48b9f1796168c3868e35042a12f4082885316421d84028800f06e105768bb90c9142e12da02cc77500b1018e7c086e30dce08cc0318324819b27d40ae4041908603342828b5300822cec1578fbe808313cc23780cd0a0a186c1de804088df210c0668b210a0a11ba27ac44d215d046e08e855d0236425427a455d8c062f8a0eac59d0c860752021c59b193e3b0c021454b96c62c6c6ec8b9889e7210c06685050ab9128e9f285d487df169c18a4363a7da018214fcb3b055e320a132c6a321de29e444640cd819a0a7c2a5884316a60994429429f8a960d8a0edcef70756076c593426587560abc59081db83f64ab420b40cd97ae0a7c0ed884110e203344219301173e2d4c5e1870b16fa3e1c4de8957055e0eac3878b211ca2006c13290ef01f63602132c66d08cd0336211844d143603348578e85077a0eec160826521410a7e42084a310864c045a9829f055e0eac590861507de13ca251c1db10e10d8e421856e83b7076c421836307322d4c02082ae86c7076c37b81c4853f2e3c5a98bcb0c160a7c1dd81c483b72f5c42081db0cda1a0c797864110862da430087c703362e3c5cf8b5306c62c8425181c48c0307cc0cd8b8f16a62f2c19b860a83e7167476d41db9086066c4208b8f16d24c045a983370c162f2c30c8853051a00f431686011b02076c0f9462d8846114443c83ff02e21f1a30cc853051a00f435b828b0c7649bc0b987c68c1738743868b3b00e6034406e8b2103f63402300cbd716d22df45cf8b21087e31f22f3cd490f2d178e12182b11229176e0e188528b9b20dc84280068b9319543a4454389860da418382a90fba26646d14455976e3a1c5da428b8cee1152118c7630fb21a8c14584c50986255c1cc854301f643bc10a88c3068a0d1c51982308b7f1d8c5cd45918f5a2a14398872f031604ea2afd20d10a514fe2af866d150a21cc0bc88150a7e18ea2bbc76d16b515c604388528adf066c429456592ae2f222afc66d07ad15760cd88508ab722b45934185a3b21d548a384cf0309153e35885e88a9717ec3b081c309aa39c229fc6b3003514ae26a93bd06163c5a1efc6b7003507260e483de8a4f5194065903a857b0cec15e43cd86720dac1e689411dc608b2281c297077e0cdc71a4463811a1c7a21ac51d08fa02921f5d0350f31094637181878d261a545d2414f84a2053a067c187019d0ae60fd860b0571077e303841d2432156c0ef43e7a0a63e2c705438f8392) (ReplayFast.packedGroup 6 0x13c040803780962d62010c005009e21ec010836f033600dc59c8b29165e1c3419b859d0b2e01cc58681fb20a6185401c8f2f0d0630541818a85066223e4409926b091101ce06e807280df14ec00d81f5090d00e630a8038806f00dc010403983f6414c2cb876d077230542b39024806f0dbc0cd8e1c80430014027802103f600dc59583bd0866414a01bc0050042013c3b48037055e214a01bcb43077a09b2010c005009e0d8c0108b3916562ca45978b0d0e1a167406e807311fa286c27a8957166e214c3b081ef024e0c2454281710035008602783631c39005e31a8258800b210c002400f8d2635c2002c8410009003601083c2800b003c14882610812013c23a800d077e0f4c00284010c86167401c801702ba096414b8599006d00e60078261001a0efc19b804f08ea074c1e1862f0db2080c3b08765010a096414b85990fe23a742e14005801e001400a8202800b003c2a0829104c200341df8337009e11d40cd81d3078618bc9e98259040600e4309843f000a0a5c2cc859b1c6a47441568e9e800b0a44002821f0ec221dc26a825b0eb63b9411a891a800b0a4410f83370e623d644f5895b049609d423980fb000a096a01cc00f001a0efc1488261009e11d41e193d304b218bc0e9821f066e10241e9819b00de00e414b85990b3638d41568927107212f44fe824b13ce1d5467881ff0fae3db43ca4039801e09840278475043e00341df8337033600e421c84510a7634e426e88c70ebe1d8411a8f59182101be1ec83bf05220984027847527a6096410f83370c86167407986951daa251c2568caf135226ac2dd86250c4e142c43b82970a06171c26480a91226264a021c8a1173a2d9c34c80428073108c0a583ff02f22a12007c00f001a066c027806f0072157c3078cdf0fe21174089857d12d61d52037c00f010a00e6006819b009e021c01c800d0336326a01cc00d0336013c01c400d90860032010c25900061c4c0d7400d8082013c00680b1004201bc211844d143613d486b80f71cfe28641b18a9309120cc41638ea118f24ca431e81b328622084463855e81630104010806f0846113450d84f508de0ef487e8e7f072e2a4c244820f06620b1a037c00d0082013c03784590096337c157855e81030abc70e4021801a0104027807d0f7e01bc211844d143613d4a188e850042069c83681751f461834040406f809e0ed402f841b055e01bc043ce1d168101be02782af114200e670e8b34801b01040278475002a0984006862f0072150417684591a760a5c66f806f04b227844a74039808210240588695010e035c3098a1b21ae21040af825b05224144321803881af174434a8015001a013c23a833901ae21041488387046d035e19c83c304b2000c4a789e1193e27b462a8925111a08f43ed85ab0b52110c16140878162010400a8409052e021c3098a1b1082057c148846f0c860ef4698825b138e272a043c0b1052e168c2048695008200541e1836f06723e1c60b8f5d137a26bc4d58841052206bc0438643070e2a243f087df01ae34c40b4844a8163010400a800d0812013c23a8841052203dc30980b102020c243b684d50216037c6e486c70e3a041a080c33907860f4c12c80030eca253c4f08c9f13da31544928d250e2e1d143ca85a10b3e0d942b181f700ca1a7c44640f78846113450d846f02f205fc1de8a8503fa50c4244833102c902c6020884105220a5c2cd8599009e11d410f80150786003419c8c170b86278425e894f0e6a1cc412c84a70ec206a402983c50a01021e14b85a308123e5c148406f88b2224c2c084010ba2168c25d80f1182e075c3688612809f0104058806f0082013c043884301ee2e945cc8b5f16921004420807d066e2e147fb8387023e2c5a07bc04100de021c080810d0276012c42080f70336168c199826b0ef6241469f8a81023e04f47e8860f1b0e006a09ecda910a6255c0b38b8a8277013c043804100de040408685a3177e2dbc5e88b59030e0cdc38689471352492408fc39b062d03de020806f010e040408685a3009e15042cc862f0b2608941cd80f6821b013c420884300fa1efc5ca8b59177e190c0c3831718490406043806f009e1004421884103362d645ca84e702022f443868b6f066e1504020807301ba255c593813d1791040620085710a81021e03780410666013c1dd810d174a01bc027804106660eec086854124e62f243b18101177e061c0438da91086010409d92730a820ccc08f8b59042a03ec429909507561dec593839b0bdd04361c684591d6212ea043c333002a210c03e815b16b23e8c04384571256156a080c04124e6100413c83bb0666056c7d1845718ae12141458a8080df0104058806e8147108c29f847880e31adc0b9406f8082043442182b305ae0404199804f108201c4051806f17360c2421181e90a763b7c00d406f8082040408682d710860acc420804f00e2241c2cd819b19362edc386810d16c601044218b4d066e066c0808073188a0e6c1e7806e80e306f40cd82bf00e21c3464d8bb680e321444508b89061201c428241bd833606f216bc10d02020104421819b056602c40208d83057f326c5da42b3821a210c080819b12ad01be199877b120a0c5c540806e837b326c278410d808202c40209273037a21041dd810110f60ccc02782b3021a2ed45c58b9b25be)))) (q (q (q (ReplayFast.packedGroup 6 0x385c518903d281d052e3858339002210340f88a2313de28c43428d271b6a02c47608219048d04ae00285410e1615a4204826105a616bc3c0827307b2093c34a8163248e3a644b389d91462289450f8a2b0fc61f9444489e502961cc4397821903c604ac0cf41e3800a0b4c74c8a1f13060f4c29884ab1d8e08242d581c10039067e00282d307a608b4108836b05b63b0c1614163800a10242a083d90f021c2c2b482d307a61ee41788a25143e28a451589f1193e277469380b105ae04ae095800505a608cc6e2412b800a0b4c20a864703c6058c761819f077e036409542d78d2a327c44489830f721eec323806705d6267c16d8ec303820b5c19442f1800a0b4c3dc87bb0812191c1ec85410ad20f4c765886d05d603161338911045a1a5438580c513b227bc5188d27016206ee44485b103760b6a062c9890e16278c0628715138612c4606836a818b26b41bd89e3018a0d3c1a69035221d093e16480a90a761b0c1274273800a1c2c13082d307a6184c19c8011081a27bc5188d2701623b0416a808d05b623c44a282f105fe21ac2f08685144a287c139892707c64eb40c7822a85ff103419c87bb05d63b2c32e8a1f0a7214641f1818f22750bc600282d304c2184c20683d3058e0bac43585e10d0a2894069822113ca146a175c7bb09010b1e20683390cba036429c41cb93a2487c13c40e781520b2426d80a4812b19a4358906e80a317d41998051079e025407781cb01cd012e16380a9269d003e002800f0096255c345885085bb0cdc385822d04ba0dac4a282190bc506f610c81bc85af16a432385110c510b260549239058f19c43e084348587191c19442bf81520ffc40a853b005a093e291863e825b0eec2268e83099a4f9a073c12d049e039a025c141001e012c4ab8bc30506001403e8bc1178e030c6d48401241a2cdc50989eb049646b45bc80850c8a2e6c5b285a30db10ade66c889d1ca61d8c3858d27202a13bc193908683df17cc38781ee8567165c5f78dd301c90506007814104db09b442842ad86420ae490c429b800a01cc303859717de274408580e50b9e15fc82d893509bd0a3e051828ba43e274213cc60717de4d5c7d1426d913a159211dc69120dd089e2d185a50b4e19a418a906f00ca34b2071c0a323aa19ec3e18331044e038c6d28fa2846f028c90f82278b2e089c0514215a882414c1f391d513ea1f0c1988f008283003c043c00508b5003e0028851001e021c27c807d0ad1021e002800f10a24f442e287e917de003c42893d102ca013644e8086801f0014428807302821004025823709f21fc47a68697042a49cc07983f70d4a1a2400788a3002201344de854a801f00142d1939b177a003c5924215800a214411b84f902823d3434b804b02ca228c5db8215166908de2358140842b2a6c6508a12812f181c04b4141800a214403985690b8a085444e80870666181c0a04215800a21442e2856900e62d5c5ee939b02ca49cc5b6833702e2059c0798ba30cd22c94107c10500b105960028e1d167d025e3b6859702ca05cc8ea82f105d620bc69c81f5012d07fe3f88a7083df0c2c2f441af8be606ba0f4c21905f9075e29287aa80d71eb403580c2838b086439081bd869a12944e141af8ede39ec3f48f8d0ffe329c92a830b024217aa0cac75d193e168c3518a61114e31dc182846282f31dbc3d680c30fd244220b8c76f0c0e165c751902102e214aa0bad461061505ce3b681650b2e40948ea41718d42048469c4167828e0fcc5f7404f8b1e07e402741658eda181c829935700a634e41738e6d0656006a0aec5971ab1056e31781011249052e2098221207105162ba880c827b066c37b82ae827700145ea412ba1ae096a093c12b24e903ce37b80f3087901ae3f4806a823f07ec8308416822b1dec083411386b634a4437410d86662fbc1dd837108ee09548aa830b22d5042e07989d0820f11344e88bef06660eec6ad81ad06e20b648aa4101800a0ce415b40f7889a184a079c333079e0a6a06ec65f1cc1035e20982210d0902c63f28dac815305e4601847c814717ec2cb943f0e12065418540818b3648f48798ed480e700141cf4071807211d2027c421038901063f4876d0b2e39b46e082c9065601ec20581f922460e041ef403986660eec1b8823a804305fc1eb90410815005644e8c26800b210c4208041000a00845bd80150072013c4298014809f00540278761051e483201cc04f055e00e45ac402381c61222010c005009e008423a8261052218bc05484010cda01c42a080230102066c1d3807304b62a0443981fb0b2a4ebc1ee4081800a01c42008541004634e405186130cda013c23a80810b363ffc14b40a98786074c1488261009e11d4002859d0162150408a80a9074e00da058c04f08ea0014250846b077e051412c40a9878616740e9804f08ea001401181150102184c21194310ace2a140fc8a9301520efc15687550eae134c29d91168153108c54281f91526159c2268a1b09ea17b423d81d702d63b42040c21f0672305c4a68df5006f414c12d4021800a013c0108071015200dc0308852806f0204847803681531d84734920c8103001401c8e1c80e719b423c8567150a07e41c089f5091211ec19583de8073013c1cc82af04d90086002804f004200dc157803900e62d0201cc021007101ce235855e8073) (ReplayFast.packedGroup 6 0x3c20482d3002e1004323826100fa074c3178101016d005e00780170405006681787011d96084200bc051001e005c14b859907361504204826105a60f4c03985af00561ce4062861300d604b41e1862f003228cc51889e519b227ec219902f0e023b2c2038067041a262c0e28735011a0efc19b87190961023603985af089a0ff414e83ea8033003c03982d3081215041cd80170b320a5c130805100561ce4062861300d604b431783c307a616bc4448305110a1f5c3ef812b144a289c4f2895113fe03fc1df83371cb2249c3c780fd05aa0ad404685a50b4e23b44cf8945060e086400c873506b2430420984150f3208ac81e8b0281ff184c3b0836f00b606d407f412b8a820e6c2cc88850fae01cc1698409052e1ce4062861304c201ac09683c30ec20f4c0dc81b51cb20efc07fc16b030900ae14b85990736150420482d307a616bc12c870b0056074c1e180032906473c5198a310cb619744f28cd913f610cc8178c59041a019c0e2898b293900ae0b186130eca11d43858761052e16641cd854108120b4c1e985af038e1eec3dc8729025628cc5188a3712a2257466c89ad13ba3b2c133802b11e603fc1df833713860d742d1822b1ba20b2207fc3d3041a339430982970b32102416980ef0096096c323808901fe05b4698412b911210e409582c91d96105432e85a3143e052c28c41638eca11d43b082970b320e6c2a0840905a60f4c19c801103e226f451883bf16162224182888501de10ec39e825b144a177409c8951000208646384051801e080c0078017052e16641cd85410812098416983d300e6014439c80c50c2601ac09683c30c5e022c5128a1f13ca327c89a9435060a221410c84750fbe49cc1df83371cb2249416d85a507dd022e13082d300e60a5c39c806b025a0f0c84f862f07a610cc3808ecb041a022c5198a3113ca06f489a408b85a61c041308073052e1ce4035812d0786427c1e98ecb041a265474c8433080e18bc4448885011610e40dc83bf036a49cc93a816b08ea0ff40c09435053a123c4f08c550a1d04b63c0812d143e327c44484390592191c2d1817a80d70b4c3d681d300d61fa432385a302321e8c2838625135a26ac5188a291112365c43640c58736150413082d3017e0e3493983be80a3098416983d30b5e0964385805107b203140e383c30006520c5188cd902c5071e1ec812d143e327c44484390592191c2d1919502970cdc194412d98963a6432080e6818b0f6438582d307a6074c0628a1f193e222421c812b059219742d18ccf0651031616987b90f761ebc0e983d90e160f4c765820d127a03141df8337048a0ac40968a331462249c25282190a5104b65858e5905a1031676582eb0f721eec1ec85af0096191c062886c82571ebc1ec82c70591014613082d30c2609cc3d787d90295005e0078203001e01cc0958051002d03f61e58eeb05a1022e76181b9110a221c34e83c080a31d841cd85410812098416985af0e721c2c3b284750bea014404581d30786000c12a896707b203f45128a27143e27944ff8c9f231631645858e8721e2119434f8735044207a207ec3d90ba20b4c1e9902f0e023b2c12e8067042225144c980fd146628c44f889fb2316316481e8cf30ac6126426340fd96163a1c878869f025a0b6c22283be8117096c3b284750e161d8413082d307a61e04045825507b2093c34a8e9912ce491c51287e30fca1cfc4ad8a3112a2222421c82e3077e0cdc0e3838305aa0b6c07e84cb127e08644748359059e0ac2171c2d727fe163413e425584b61d9423a83330e16098416983d30c26178419c8011160e034c5188a2516163b044a8892718e2084c10c81f1077e0eec23b825505c61a542d4830500390b8e2e885af08be00b424782e283e300444ad81f10e7e37b2171d3ff250627d20f2c2d3002228c444480bf087207069ff83be81171e043b2847505a60f4c39481c10c26093c0458a25143e254464f8ddb058d022e34a82d30c8e0f4c0e086130f721eec3858ecb05d606ec1638a31146e27740f2855901160b5c1df833705ba249a16bcf230e1e3fd20f2c3d305a616c46e24089811207942d886e8858f0bac34a86470f721eec58583050b620b5c16d89d7276d06ee4ed8a3316160c140dd41c18f721eec00882c714620bac5858ec1064e1abc16d412b801e01cc09582590c6a01ca0bdc983071207043134027a4ea0b8c3af8c9724ee495429d817a800b00140134435800a1a320a9c00502a5015e00280568263001409840eb800a03aa219c0050b6501260028048885700143104423800a4dca20dc005153d1066002939a882f001434b43f7800a1a2a1eec0050f210ee6002871a873f00142e2439b800a15a21cbc00526410e36002852e870f00149d3437f800a13e21bdc0050ce50d6e002905a869f0014543434d800a2f3a19ac00516d90b4e00282d2864b00145ab4317800a2c92181c00517250c060028bc685ff00145ee42f1800a2e8a123c0050d1d0826002843683d700143e941e3800a2cfa0cfc005170104ae00285690a82102413082d307a61ce4385812b03a60f0c001909f0296058c5128a27143e27944f889ff193e36743988c59231602c4234888482c7259c84f870b0e0201b4765864104ba08444a281630d221a7434f863705b6141c0f58c590602364c4fe41639d0e)) (q (ReplayFast.packedGroup 6 0xa4a07ec017017e01ca073c5950f3d038e68d87030dfe07e40fa8595003648646f440d783de113416b84d727fd02fe15685f306662fbc3bd943f05b20c2c29d831307fa077c20240b1866e1c2c3f391d10bce248c1108219088e0bf44ff87da815701cc00b85f3001e1c2c13082d3002210344f78a31056601b425386411b7a3a92036d43f0b2e2fbc3bd8691061609f42b583190381008e00782590e161504013839f00560b4c00b826100e601b423a80ab052e168c058861301ae0efc22680bf1dd2008a06bc70b0daa218c36c40bf8c0e165c0a3935720a641bc0fc80530c3a15f46018acb01fd02c619c8ce9153502ae07e85f308ea096438582d3081a068c1df80f51f4608da036c027073e005c039828b00d9027e04f87ed0e9d00ae00b80730056025c038c01700e619a40b3402b801e005c01583c303a601cc334826105a60964001807108ea087c4a789e113d627b462a824b1b861d348c58c71097a0efc14e8613028e41bc90e84b9243250da038c02b001e005c03880730cd2023430980a180e201cc334814720de274414d81f90d6612e403d853b268d0236199800f04b20a5c1e1801704c20b4c039801112b627bc6da82350c0e414c3bd82d904b60144a0083be80e30254039402b80e6005c334800f0056038c038804104b101c600782d304c2184c2068339002e01cc0388a2304f211d2038c00f0e160b4c1308613002227bc14b8883126e0ce41e980730b5e1ee40368475043e2a6c0508953129a30c41f1892505421694038808d130e12c2046c2d304c2184c206806505b605842a24071953625341f1821f0f721eec008893705d60c9c106894b27ee129418f875080db005c13c807280a30ccc1dd89f51c1611dc1ca848506e204a48fc4027801e1504013829700a2080c03985af001e09841e980170dba0b4c1e184a91462256c0e980d70c5e01b435185a321d6298418287d700061f7c0388613016211d410f94350d0a1f9c4f0841506760cf44c1850906f101b600b80730b5e003c13083d30dba0b4c1e184a91462256c49b81d301ae18bc334808d0156184c1eb8d39016211d410f94350d0a2784618840718aa289c036819d0a661e543cc87e10fbe0a74a1b83bf0db239642d285a707f21d4400e40b1802e003c1308073055a0ccc3b7927314e2096c75983bf03d62a4490c82e50872426c16640ab847601c2046c3c304b208ec7434051801e009c2a08203001e0a5c00b807300a2023435180ab00e2184c04b804f8fd20ccc3b78a71105e013c601407184c20b4c20680bf1f6e0efc24e807081570b4c3d6817902e50236020801680a3005c007829704c20b4c03982590e160144055861301c61a8c2d1808d0ca221a47ce8a250a622b1a046c00f052e01cc00b826104b20144055861301c6168c16980d70e160f4c0468475043e253c36c868513c2105464f89ed0eba249411690eb1aa202c415e805b09864712046c00f052e01cc00b82610f02096402880ab0c26038c16980d707a60ab4199814b04b6300c0c581f90842023424683bb077d038e33480e681570b4c38583d3067200442068b0713de28c43428a2511060864113892680a3003c12c870b0f020a5c00b826105a601cc3d687bb0f72014435185a301c604ac0a58475043e04644a389c309ee14644d583bf080e02ac313411988ea087c14b85a30d460b4c1e9833706760cf41df844d0046046415e822d082a225c5128a1f12a240dc4c184931ae5008e8ea8331083e008a0a5c9d1002d04ae14b85a305a61ee43dd87ad04b21c2c1e9864110ce194c11689d108ea087c08c82bd1c2620e208cc48f01ff181c8378597028e4d5c8298f0903f23e8c02986cd25e5038e2d186a30e16098416983d30c2604ac19c8db90ca644643f1832680a3003c16987b90f761c2c00b86dd04c201cc2d7866901ce184c19c801113de28c444180b101c611d410f8a9b093a34244a6888900a224942e9874681c717f400b405185a60984309840d06720f4c10d8497032625341f18925275a15142d285a7040a110c00e4027801e1504013820300e6003c00b8051016f025c02ec07302e2005a028c5af04c20f4c36e82d3078612a451889ef0be609646e18e87097a3a0a013c00f0a82080c0138073002e003c130802b01fa1e0416983d3081a01443428259043e06bc23a40518e160ce4008840d160e27bc5188685144a287c69380b1044208644f2892707c60144a1780fe804f01cc00b85f3001e098416983d30f5a080c015805d1dae06bc3f48475016e184c8498025023208bc185874f004e475423f8702816f087c0088d09093a24dc51886531112221c2b682eb0d520be416d405d80e6005c00782d3040600ac3dc87bb0f02098412c870b00ba038c095408d841a091419b870b016e0b744ad89ef011904ae13082d307a6184c27f83391a12289450f8219124e0f8c07fc5a90799017612c82d304061ee43dd83d30ca60bac02e80fd81c6184a05bc8391246270c4b189f3011b28c45328d2705a10176385801113de28c469380b1064e421c16d402b8be619a4358824f0e0618ec71885ea802f003c130801700560dfc03e81010c5e074c02e840905a610043238085052e168c4a3815b1356287c698886f02be101c20683ff082d00ae007802b0405014619c919506d60c344a0932e8057) (ReplayFast.packedGroup 6 0x1d8c5e440738c8e02ea035c845001d005e1a4800e802310e44d8400f8022080c035801708d6003a035c01116a6050409e800e80c30e7c428405f9d3221a43268b88805f335c533401780222d4c00b819b001e0abc008837f109a1d84531402781f608e2007c02700222d4c59083ab001d009e0088bc316a60a7c017802703f60f3c0358011073e10ac22c805f1afa4ab4243832d02623f9c030406b8336003a030c1450411017e61b8056809700e415d840a80730f5c233801a805f004430d402b86fe2132013c01100330dfc30d401780220dfc4284011802e066c0088039002e066c0089083003215041cd80170022066c939806104c20e9c12d840905a61ce41b7839900e604fc10f80c50c26435c13b9215246e0a5c3f9825f283601ac26c812d0eaa0f0c3b0913517d2022a00cc0170022066c93981a906c5004600c8011002e12840cd4019802e066c0088399005d004600c804b002202fc12c85410e1601cc130801704b60e9c23a8333052e0f4c169819b0732072c5f789d10c0e1dec01383c30d6a0ce4206802b05b2190433481ad0b461a8c21c86088057005c1cc819b06660dc401540118032012c2a0826105a6005c0cd807301ae184c0088a3107ce510410a84390d22000c446404b81ee006400b83ab055e042c58e8b27002e0eac157810b00fe0c5a00cc0bf0736029c2a08409052e1664025825b04c2005c12c819b00e61c2c2d783d305a6017c30980190786074ca418a3119b20d441a5843280bf1c2c19c8011081a04e44ec8a31111234bc032843b130e289418e89e512a2249c2d3831504321cd41af80d905d5012e05f80a704b2166414b870b00e610242a0826107a60b4c1cd80170336034c030805f0eca184c00c80490786080426040198e160dbc02581c70c8e168c16187b90f76287c765801910da06ec1a58926814f029c06f8b4e81cf39447d140a7802e0abc1d5839b033601cc05380d38ef603ba05fc0bf01a6098400b83990336047c12d83a708ea039c03940d381a603de5a78b5900fe0c92073c5f30b2e0a3c4e880e3021a03942a982ef03d5034e00b80bf0336076c1cc811f07560c5c44e80a6817f02fc204854104c20e6c00b819b00e6039c12d83a708ea03f434a80f70ef6038c2fa827d191a17a42c680d281ef4ffc0f280f681fb098400b825b074e11d40cd80f381c617d42f4870f0059039e1cc85f91a3a15f40738c570dad039e2fc802d023a0e6c86b81970c25038e26684d113ea4ffa06fc39b1b6d034e09286d6817f02fc1928b4d15be2d3a05fc073017e005c1cd83ab014d02fe00b819b073230f205bc647171102c63f88a02815707ec2cb861520a6510474780690d7e3f9c14a931481432aac5308bf516e5026e17f8387113a0bc418b8c7d0669025e66d8884812b0494230408da88207ec549830a80e307d42cb86bd1c5101b612b8fbc80431144010405d870227d42454051a0ba00b4028405b918e037c29d82df01361b1c028c8c70a76006c0bf863f0c7606cc2a38246809f113486b812680470e6c4284017801e008c00b804f08d60962027c00f004601f40e9862f04c2005c027828308e9013e03e810108020b4c10f8a230eca1f9c20685a30c260f4414b40238046003c2a08017001e0984039809724e60efc19b80510c26013c156808d0c5e01c412d820f052d01460079273077e02c402e82968047008c3b0800f0a82005c13082d307a601cc12c870b0eca11d45f789d102161f5c3d6825b00a20efc19b805b0c26072c1e180a1123a01b432091d50596025420a80ab052e1a8c2d18a05124e111c22289cb0a6a1892055d1d5268e074429d409590de044c5128a2701a603644a889ff06b2127c62c406d8666165c30380bf0dfe0b6430e405b84c20cdc4e887ad17de1f5c1698011081a10fc4ad8a31111a30b4348829720de025414786410c460f0a028c01713a21eb45f787d70666003c385826105a601cc1dd802706e2184c7d18339002210341e18a3100a2190433481ad0c4637ba028c00f05a609840398017004e184c0088a3117de0eec19983711f460f0c303806d05b200ae8aa8050804f181c0834023801e150400b826100e6009c1cf802b0046016c14b80b701560efc04b83370c26168c1698179009e0ab41e1862f04b628143f3892310fe111c110821913fe1e5c17e850b18b102ae013839f0156008a06bc44d03f60ae41de927e816f003c02d8297002e01cc05583bf012e02c600782d304c200444ad940101e6096a055c017007301cc01c8096811b01cc76b853b0be649cc156808d01c617ac8ea9029208102363b783330616039c6a6405b80e602dc00b4023801e1504013839f0056005c13082d300e6096401181d30786000c0468475043e50d44f089eb193e27b462a875d049636d46e1874d25621f6c8c58c71046a12f41df829d0c2602ac14b86a30b4622341c7805a815711342f985e9061629ec1f683fc811b003c2a0802300060f0c0e98259004e0e7c015801704c201cc05582970d46168c046861301620efc3038114811b003c14b85a30d46000c1e181d304b21c2c13083d3067202347ae85e70c8226ac0be40ab801e150401180030786074c12c8027073e005c13080730be602ac30980d7077e0cdc07e91d50cfe0ccc2cb89d10ef611c49a384390a76310c35c82352346))) (q (q (ReplayFast.packedGroup 6 0xcc402e840b00f634cc089847f0036145431c80ff01963c0a063c00f09d607ec830805d0e0a19ac20592290662031a02ec6b307bd0046008804d00ba38ac44e8db7024b2c741d28b64816b003c91490f71a6e4d7c18c86c080bb003c0048011801e0ccc05d802f009a0e6405f83710022046402e8bc915162e0c5d28b270e16168c3b1806b172a21345f789d10fae3e8c5e8835b016a1b3c29680db137a27bc1bb87430e8a08d423b82130fce1cc41a3834513c20da462a82a90f2d02d6068910728ca411c6df80b5135e10441b0405d866602fc44e806b1b1a1d8473687d71b6e2e2c5cd86a3012d0046007804d073200bc092833300d603dc3bd89d1002219ac03481ad0d9e34dc4fa80cb0de6081a008c02f01760044199804d07320dc45f78fa317a21f5c4e880bf179201ac5ca84e7024a2c9c3b1870b17062a2c02e80790a5a154c2a48f4301b627bc15986f50c6d036e65289fb2352270c3cb84ad068e0d1415282e101b500460268399066602fc44e806b17de27443eb81290c8200440d64129801e2fbc3eb89d1024a01e42a48129092227d4359808a8253101c4358a1f193e12fc4424079801e03dc87b80790d6627d2092c00f066607ec651805d0cd648a205dc00f009a02ec092812780123c92092c0bb005e01340a880ef81c20392057c00f02a2014c03585fb00e2517c55780ef000a15449148435015e06c2077c00f0bf601c4a2f815100a62abca1f8d1b061627d42b08f7d09661792072cb41075a2c9a070c89d089102ee017804d0732038407780e51c562274035811f0c9a0ccc2cb8bef00e2274405d87d7012e26c43488439035a50fa08fcb5d074a2c52072c00f0bfe07ec2908ca301ca077423692290b2a296c7f240ef81c200bc0268399001e1ac407280ef00e250fc4e88edd23e2102a072c00f073a328a070c333005e01341cc8371017b1c3c36d408b81ee0fd403cc00f0d9e032c31d402f801e00bc004811c805f023c1cd8f43002e00bc03c81190736013433a81870c8e01ac070810901ca07cc045811f1366230c4f8826f21de04d409986e7208e27644eb8b8b193e0ada03cc08f073619d41cd8f43005e0464026839900d60f143bd80bd01ca049428e8078824b1a641cd8129144a287c51489b31186327c4ee8a1d14d6195c364407980f21f040a791ca81cb2b7c5cd40bd801e1dec017839b023201341cc806b078a0ccc91480bd0252287c5148c9f13ba049c1438d6b01ca16142c689f5024a120a093c06b06660e6c093864107ba091c0d381eb0c7e1a441f441298186479c73341278736003c052863721fa1a4475b40bd80d6049c2928523001e1c3c0a780bd0ddd049e007814f024e029431b90fd1e1e1bba093c70f07ba091c0d382c50c7e1aec3d5412583c21bac376869923b5047e56f8b788233011c007402f805e046408ec39b0319046e5b183a516350466007802f001103c636185230c7e0bec0d38cb4805f00bc047c39b0891018659a83ad163500be1da804d0e1e03cc199839b07321dec017806b00c219d40478da9018616d450f8c9f1306047466689670d2a0bd41d48a6a811f03c43d685cb011d03ce0078ff50ddd03c62c687ed1055023e00787ad18063a642178a2913ba0474666869508721b9c0f0848681172c746ff8b26805f046c071877b0e1e0e6c1cc80f3005a17c4092801b0ab2163404380f10fae15ec0178a1f086216d2017c5d10736327c4f6802f176a2efc22a808f0392316a017cc9f1b520e6c0458a25136604740178118823b2b7c5e44119801e31544f68c9f0ba23b0462d8439088201949f3944505aa265c24782351322131c3a58bc11716368c1f282ab06ca2492078c00f010e0ccc415858306b6152428f86cf28ca231204dc837068e0d146208f610b7204dc25681910311022e061839b1df216d4435841b0cae4ce432d840f1d82299c08c40878fda022a026c04d027603c4007804d023a21441cf839b010e01ac21182f105fe067c08f8335070e002419f8317013644740208418823f1bdc0b2411d90a20e6c1cf8577010d0466106832702dd040632981008217003c1d98393199617c422b8e54816f497c1fd40618c9a02da026c061009a021c428846b09c50186030804d8216021c235800f0216021c035804d001215dc428889d17062e942738b2716de003c19f857117a23dbc3868b41223a0f1c5f78333087229b469c41158eda34e477d8e6d06b60cac198807b0036154c633411383ea1adc699410d801e2fbc1f98d36809b021c37b804d10a1042e01180f1850a021a02fc00f010606a408383c50eda16d4061864100be298c02982e70dde43f4078863a8107003c3b683b30e463e341848083099e01143774107801e1db41d9872309aa49f400788c706f903d61cd8b2716362c4417b8b16810f021c2ed403b801e0024023803a810f021c00780f500fa36a4061840100d6214c9068283008e02b44ab8b7917160fdc5b2833f07510406208886e81ff027435981550c7103f64e78a6681ef003c1d9807703f219bc7be838113e901ce00b807281b7083433080da81eb09b404340ef8d62340a06cc0172102066482340d7801e1ac40fd83c90bfe14f438140d383864834062c70f00e21b6a05fc00f09d60ecc1b880bb8f5a247c06140a7801e17ec07a945f0a9d022e291858280ff) (ReplayFast.packedGroup 6 0x134072811f08d600aa08fc0e5009a3d3400840e58252213444e839b073e0134004806b023e03945a0411f802201b4004876f023e012c199835b0a4e4c9403780e10fe63aca094c84d073e227402680090c3e04a2012c1a1004904c6004801124ea50dc05080cb15ce024a093c01100da00240508d56809b00240268011024e21340988057271104c603e842b17862cec1d18b6881cb039470e412d85d60b6a093c04d0012049c44e812981ca214a093c449009b01ac0938011001201b402580e908a6032c07e80db012601340948e57112504a603e8aeb0055049e004801100da213444e839f02422f242268e2b12ad027e05d833300de07e4601809e824b113c16080fc801f14f4007412386ce003a090c491001d047e0e7800e821351140074017802e0422087c4eb001d042e1db800e820f005c13f40fda152003a07cc31b001d03d60d5800e81df184400740ed9efa003a074ccbd001d02b6056800e81c31b3c00740dba6e2003a067c427001d02f6695800e817734dc00740a18766003a04ec0ed001d026e5fb800e8133005c111409386da003a047c425001d01b620e800e80c310b4007404d8452003a025c3c7001d010e1e4800e8073102c01c800e807702a440a804b080500e605480a5007214742db4009801e00ec08c80110012003c1e4841d089a121413d94368077003c0088119035600240d483b7011d00d60078333083a32f42298f18803f003c20e82be803319342ce810110de101c207801f068e0d1400c80311f9a272a00fc00f0fce249410989af1d5e0db200cc40f068e0d141f085091a2d00563b18b8a8023004400a804d00323c9400f84a10085007e026801500320044792803500c2010c00784010c8e228c69580fb00fa0bb42da8a25118643a47bf4019802200ec0078009002211640268399003d00560268015023238340088283001e013408c80150022100404b806b023e193408d88a31c1a01f419985b5109a28943b087631366049482381ff0fe203441ad8eb30d9d00560078011023202b409d800f00d60044200801503e6046491180ad038637dc11a809308b200645e18b7d085604c45e58a7f171e2c841cb8da90fae4c0c32689ef15a612bc06d4019801e04640089223015a186a00ac00f0022024c695804d0732116457d87332446046405685fb003100460088015073e0a34426404396420eb459d4015801e0054008839f0012384200ac6f700220e7c30d4011801e004405d81270099004600a80bb0022013402181191c56025c44e800f02f204344e88bef080e48a42aa87d71a7221ac08983570141010e0078011002a02ec0268399001201ac1e280430fd201b2021c04d0176046c04b811f0cae38ac1cd80c30b6a289450f8a291366230c64f89dd01fa128c02180f50e1a0e9404d919716bd01b63b7806d0132133c7c64099801e0ccc3b78dc724520264786900509d20a04415836d01d2300a036c00f06661dbc6e3922900da4bd4173801b00f607b469b4015801e02ec0268127002215dc1cd804d017604640088e2b0c6a003c026811f1f9e135404b839901320ccc3b7801501f60c2404e81d90242073486184e1193231ec3eb814d080e08d42598537274a2894513850712ba27fc62c83b522a22d9a00ac0151ddd025e19a83a5062d00563488fcf09aa1dbc0618015013a1b1c0878096813b34e466040159f9e030c04e87f30b1a1b0c861882b002a0d6c06880ce8133003c1298098817700440268399017602dc93980bd01bf0e140298045801e020c08a809d08ae1bbc7be80450966133c42a40b7801e03343f984dd0d72372c08580b70246144c7be40bb8022013493980bb0352039205dc01124e60e6c05d8f4703c502ee0358011017649cc1cd804d017a01841e28053001e49cc02f82e7144a1bbc46180fb1e8e37ec59740bd8352004205dc107002100d60f183ad062d00be7d18c03105900460088301009a00bc18b83ad03c61c2c3b183a5066a0ccc17f819f069e0e6401a837113a22fbc3d687d71f460d340358303017a0bc4211823100eb1c2c02486ab0d5a011c4f78d25227e08d423b82130fce31a41a3834513c231542a1404793c630cc02340498e16386426284c3008e26f44f78a310bb244fc732888c808f278c4fd89c30e5e1e541a3834505d100d600880df060100be008819f009a0e64007812f05fe0c041a78009008e0dbc0f1870b005e21140fd83af2882414c063830305e2108c34886410c5600d44de89ef192a0304877823d01f6112c4db81bf01a23d4201ac017194a26b44e18dcf1ef20d1c1a280f8805f003c023920d07360ee2008c00f009a0044093804d002203bc0078129017600bc42281f303f6004402683991a42414c348920d0c8203845e48a8b17062d045d28b950e1618ac024812d0a5a04dc208840f0b1608344de80750182278401a41378e1621bc6df8a25143e279446189830e220a8c8fe80c1092504b600781fb245210d407689b706da03ec1098f41224a1cc2024c00f009a0e6409690530c8207ec69086910c2a13ac3d680490f761ee4095858b255e151c4de899b097a055c40d87a2825b414c0fd8d2120c20dc43d0801b00d23c02095c00f108a48a47be843513ea03b47998ae706d904a60078011009a049c0268011073200bc06380ee81ff003c06380f70656)) (q (ReplayFast.packedGroup 6 0x184c03582910b3a02447ba801308ea008c097802b052e0ec4272890b1512030476081588047002400a80110522167430984090d2a191c385825b004601cc534892707c202e2015ca4501dd004e004801500221504204839b0522167434a86470e16046403980c904b626cc493801304de411c3c58347068a12b406a83070e1e1eec4cc80f31d8e156428840238012004430986950c8e1f8c3f28023002200543f287e30eca1a54323870b1d32491c5128a1f146227944c18ec1111231a417a804d05a9008e00880150f761ee40118a31146e33644ee8ef9011204b2011c011002a1ee43dd8ec1111208cc21d83271452079c6bb401f801200442a083c30006473a009c009002200542a084090d2a191c1cd870b052e168c039890b1186249c75c80c1068a130c1708315134201942c383751a0e0942007c0090022005412c870b0a82007c0358291001e00e41e181d30006008c1df802b08ea1d943a689ef13e6278c4fd9097146a464c6ce87950f2e085c256829d002603f44cf843928922232015c03900da012c19980bb0642048499281f90a7601743bd89d113f2149c31b866b01c1008e01c806d01420922007c00900d60a4400f82590e1615043098023077e050c21f802b08ea1d9411f802d052e166c6488f4900060e641d0800f006d00b60048259047e1d9421f802d0786000c621800b87320e84005825a805b00243b2843f0e16035c12d864912be27cc6f987d70b2e028ca2b840a805700242a0861300460efc21f814300d60a4412c870b04d600ac1e181d3000600b414b86170b3627f451985ad0bce47443ca89e1054a0aac15486ab09da24a44cb809921821cd2016c023003e1ac45f7943f0cd602d2015c04b003e003c0898fa317dd008e00a80090022184c0358291003e096438585410142008c1e181d3000600ac23a8765014e0a5c2cd80490d5a1aac02389ef146208f46da941909da07dc4cb83470c2e3f1c4fe944918b100ae00a80090142031c30982910666029c14b859b00ea1d844e8802b00f21524016909521fa0292016c0a106660dc4063805d0116006a015c9d117de02841998371018e043c07b866b035a01a40708c530176441c9c886fb09f5008e050810f01ee003c089802f066603fa00fc015001200442a0825908120e6c011806b0522195c0158a310762336414b801f0b6900ae004806d005602a400f809b19ba0a5a015c009002209641e181d3000616d48788a27087227fc14483fc8047002400880150736102412c870b0a82184c01183bf028601ac148803308ea1d9411f802d146628c41d889f1124e33646f987470b3e00ac3f1817680670024008801508120a4432b870b0232096c019803b146628c451b89b312ba249c66c89dd1d7a479c3808e530056019c3938355134e170412181b7031100ee0088657087e3b0458588870fca1cfc15a82d1134e00ac5128a29136625744ee8ded22a204cc09a85c1095e0622015c0110e0200aa019c011002a195c385824501ba00b45198a31146e27c44938cd913ba00ac6b2835502220b42016c011002a1c2c06e8245087e3b04585888905a20ad44c9802b144a27c4493838b0936348a015c011002a3af4729820c8047004400a80090c260e6c20482590e1615041b7806b0522195c011847507e200ac14b85990b360ec400b892712163b0418289b311860d1c1a283230ae60a9a015c0090022096401184750eca102403582910cae0e6c2e8802b0b6a28945138a1f13e227fc64f82988057028401580f313ea1fbc0848561061e075c2f24023801201ac011861280571fb407840238012005400884090522195c1cd82590e16150408c825b00460a5c2cc859b0762005c49388891d6a0f6c703402380120044050839b0812096438585410ba2038c387802d01e615642c680870786074c00185b5239e26c4512869f087211044f893e71ab60ad4247823513260cba00ac00907a500461698009804604ec0118011002a3d34036800900560dec019810d073603aa011c023002a00ac008828d1e9a008c015806b0012199c44e803b002201b4098403b9e4a2142011c02300d600ec00a801100561d84004806d009603a4229846b019639fc07e80db26de0c4201dc015002200f4036897504d1008e0118009002a0e7c00880331c21008e00a80111e9a004400a803300d6241c0368009021a0e6c01d864d004616d44288a1f1c56075408d40238c9a16741cd8015001200441ec861f0046046c0ea8695135e287c4eb85c9208e42041a988688077004400a830920ba14ec00d817f01350056015920d0386004400a828300690056015920d03860ccc008806d007601ac00a8761009e030c04785bf024e025473681210fae10e429d85810af601fc44e8117086226c203fc07f0055023e015920d002201b40e1808f012a0484365853a812b002408e408f80564834025801100da070c00480cf089a025406981fd19c5013e015920d03860024008809f0736013c093818c809f0024008802b241a070c04f839b00da013c0c6403b80561d8c18040398072023c01d402b81ca00ac004806b023e025c42940518ede014208fc01100da00cc09840e580d604a4072802b0602002408f4129805604ea08fc09712ad027e092806d0096027a072c01100da04c42268120809b085c1b589248057) (q (ReplayFast.packedGroup 6 0x3414b86a3000e002c1df806b052219342ce8001001e18bc002825b044a2a9c0828d7100da26f402c810d194a26b484b8053208e17343138115031e243c2a6400580220024007862f000e165c000876d0006003414b86a3001601ac148864d0086414c30a800514b6020454681430dc201b4037400f80220024000876d0006003414b86a3000e002c1df806b052219342ce87e917de39b423a832b001e096c5538149137a184c4d680250c4e098c0af92030a76026a007c0010fd21db46e0804328820f5407640078012002c006806b0522000c2ce80010b32001c3f8807d1e9a18bc3098183097a3c32003c0090022003403585990812002c14b8007077e0a44001864d0b3a15041cd811709ca491c1c78445154e27645188062801b00042bb801100121024003800b077e01ac14880030c9a16740008fcf010a0f0c3178541073647bc1d4869512ce287c1a183411f3a1f843ef8c9f0a1a3b0c00e4007801200043d681d30fd205740048011002a002c0e9807d0a821ee43dd87af077e01ac14880030c9a1674000873908120e6c34a810713663f3c14b8007032a0f6450f80d88017002c05080010eda06a484187230736011437b8052801700240058003000200348418540801b0044004806b052219344348a1f193e289446180a10002003414b8ebb04ca12f43eb8f0c801b028400083090199002e00480010106074a001c009001e096c0358291001a0a5c2cd800b00060efc200854100020104317801308ea014c1d081150042184c0a1843f2239004e0058001008204345f789d100c234e45468112801f002c02185972882414c52d805c801b002c2bb800080170024008801500d60a44204865708020e6c00183bf0a82002c12d800d052e166455388c3002d003600880090006002c12d80010eda01ac14884090cae10041cd83bf0a823f3c2da8a25143e257464f800d08ea0e84007805b0c25003e0008e3b004e09d2006c011001210041cd80030a8201ac14884090cae00047e785b5143e327c1df84d50eda01443098da717e9002e0048015002200043b6806b0522102432b840107360efc2a0812f0086046401f82970b32166c00b80291186373c2eb80d1097a001c03680930eb6082c4f34007801200442cd8657077e184c0a182f7212228c2001c0010142000c05b80c724e6037a001c011001201ac14884090cae10041cd800100be06a45128a2904b6277400182970b324502001c24d0003002412c800100fa0f0c389840100060a5c2d1800709420efc055828304b611d4082823f074210a400483bf0c26050c8248e1e800f00440048003052e0964000807d07861c4c20084090b32191c0358291001611d43b2800700ae03d407483bf04b6057c0168aa6800f002400880150b320a5c0e983c30802184c00380a1017a006407d81a4801700240008401000601f412c8599052e168c1e18713006a04640568224800f004400484010812191c14b85a303a6050c49387e71396087410b8d310166054a001c085000300242a08259001e004c000800b08ea1d940358291000e0a5c351801b0786000c00f825b001a0efc3a68df9154d007e004847500da010c0fd810b090e0efc21c93b10e99006e0048011052e1a8c148864d0b3a11d43b2870b001a0efc00d825b154e041402c89bd09ca0d041a189e3194a26b48d482a32896124c2dd401b824a165c0368043203a510403780050b0215e40128cb500ee03e2006c06d01421134085943724ea12142438ae70196048a003c009001e01ac0098001001615040048011002a0a442ce825908ea1d9403683d90e16165c038808d0bf6014c00683c303a6000c01183bf0e9a32444f7834113c627ec1518d9d0f2e129c25684fd000e13444a08391003500362fd80710b2e01b409281750146006c383800509a207e403d8551155d002e004806d0a82027c19081210006096c21c844d0a760efc03582910d960a5c35185f7111900060048011002a004c00782590e161504309806b052219342ce801f08ea1d9400582970d460034000802b028616b4179861713c21f8c3f289cb0546512c1388f78800300440048541052e1a8c12c876505221674326870b04b618ac0188e19098a00cc017892300b227cc38b8000806711049d8823c80630024008801504b20a5c2a086a30c9a18ac2ce870b0fc61f940178617124a016476a89cb13c2040c2578f7905460902017c01100121a8c3268347068a000400e90ef02d200b64de89ad1ef100ae2cb901d00565102006c009002a004412c876505221674326870b0a820f0c0e9800d00060dcc1a3834513c2287c1518d9d020200c2015c0e7014200ac60181ad00d202744fa80930af2177a015c0a10256151c3d1400b8012007c23a800f00d60a442ce861300260964385854100460efc21f823f00163d22011c0a1015d007e00480150022003c03582910b3a1934309801304b21c2c2a0804b0666008c14b86a3003e02fc1b88bef0fae3e8c31583c3001a0dcc1a38345135e287c183805510de0404207822c804700241488541018a007c3488bef13a250fc2aa80b4803f00242ce870b05e61f5c5f7401380220054004800f0a8210241cd801307b201b4035829103aa26bc50f91e70e021eec06c40138012004400a839b001e102432385410d2a007c3c082590e16) (ReplayFast.packedGroup 0 0x8009040500060048001000e000c05885408007002400a80110006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h50 h56 h58 h59 h61 h96 h100 h122 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2846,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3809,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),(R u100 Z2257 100)⟩,⟨⟨(R u7 Z287 7),Z3221,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,(R Z3932 u56 56),Z980,Z980⟩,(R u96 Z1630 96),Z2369⟩,⟨⟨Z480,Z3433,Z480,Z480⟩,⟨(R u7 Z1127 7),Z4009,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1849 100),Z2483⟩,⟨⟨Z625,Z3613,Z625,Z625⟩,⟨(R Z1345 u59 59),Z4088,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),Z2700⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2898,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z863 50),Z3874,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1510 96),Z2283⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3270,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1006,Z3949,Z1006,Z1006⟩,(R u65 Z1673 65),Z2393⟩,⟨⟨Z513,Z3479,Z513,Z513⟩,⟨Z1190,(R Z4028 u56 56),Z1190,Z1190⟩,Z1890,(R u50 Z2545 50)⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1383,Z4129,Z1383,Z1383⟩,(R u57 Z2074 57),Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 (R u121 Z2978 121) 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z3891,Z909,Z909⟩,Z1549,Z2329⟩,⟨⟨(R u1 Z382 1),Z3328,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,(R Z3971 u56 56),Z1045,Z1045⟩,Z1758,Z2418⟩,⟨⟨(R Z553 u44 44),Z3521,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1231 57),Z4047,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1925 6),Z2604⟩,⟨⟨(R u7 Z700 7),Z3721,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1409,Z4153,Z1409,Z1409⟩,(R (R Z2143 u44 44) u58 58),Z2782⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3172,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z942,Z3910,Z942,Z942⟩,Z1572,Z2348⟩,⟨⟨Z442,Z3382,Z442,Z442⟩,⟨(R u70 Z1089 70),Z3987,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1828 100),Z2439⟩,⟨⟨Z583,Z3578,Z583,Z583⟩,⟨(R Z1295 u58 58),Z4068,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1968 7),Z2647⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,Z1434,Z2201,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2853,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3830,Z814,Z814⟩,Z1486,Z2261⟩,⟨⟨(R u7 Z296 7),(R (R Z3234 u59 59) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z3936,Z987,Z987⟩,(R (R u96 Z1637 96) u128 128),Z2378⟩,⟨⟨Z490,Z3439,Z490,Z490⟩,⟨(R u71 Z1142 71),Z4013,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,(R Z2487 u128 128)⟩,⟨⟨(R Z631 u69 69),Z3635,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1354,Z4115,Z1354,Z1354⟩,(R u100 Z2038 100),Z2706⟩⟩,⟨⟨⟨Z35,(R Z2907 u128 128),Z35,Z35⟩,⟨Z882,Z3878,Z882,Z882⟩,Z1514,(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3290 u32 32) u56 56),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z3957,Z1019,Z1019⟩,Z1698,Z2398⟩,⟨⟨Z522,Z3489,Z522,Z522⟩,⟨Z1196,Z4032,Z1196,Z1196⟩,(R Z1901 u69 69),(R u50 Z2554 50)⟩,⟨⟨(R u70 Z670 70),Z3697,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,Z4134,Z1390,Z1390⟩,(R u57 Z2081 57),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3898,Z921,Z921⟩,(R Z1555 u32 32),Z2333⟩,⟨⟨(R u65 Z396 65),Z3337,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z3975,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1769 u36 36),Z2422⟩,⟨⟨Z558,Z3545,Z558,Z558⟩,⟨Z1269,Z4053,Z1269,Z1269⟩,(R u70 Z1941 70),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3735,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 Z1413 96),Z4157,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u122 Z2160 122),Z2793⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3179 u58 58) u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z3918,Z950,Z950⟩,Z1578,Z2356⟩,⟨⟨Z453,Z3388,Z453,Z453⟩,⟨(R u70 Z1097 70),Z3995,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1832 100),Z2459⟩,⟨⟨Z596,Z3585,Z596,Z596⟩,⟨(R u122 Z1314 122),(R Z4073 u56 56),(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u7 Z1976 7),(R u50 Z2662 50)⟩,⟨⟨(R Z760 u32 32),Z3782,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1442,(R (R Z2217 u105 105) u123 123),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2857,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3839,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1491,Z2265⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z3940,Z998,Z998⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z500,Z3446,Z500,Z500⟩,⟨(R u71 Z1150 71),Z4017,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1875 u5 5),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u6 Z641 6),Z3645,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4120,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u100 Z2048 100),Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2911 u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z896 u114 114),Z3882,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1520 96),Z2306⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3320,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1028 u5 5),Z3961,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1715 u36 36),Z2409⟩,⟨⟨Z528,Z3503,Z528,Z528⟩,⟨(R u96 Z1204 96),Z4038,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1912 6),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u70 Z677 70),Z3708,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1400 u32 32),Z4138,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2122,(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u188 188),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z926,Z3902,Z926,Z926⟩,(R u96 Z1563 96),Z2337⟩,⟨⟨Z421,Z3352,Z421,Z421⟩,⟨(R u6 Z1067 6),Z3979,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1777 100),Z2429⟩,⟨⟨Z566,Z3566,Z566,Z566⟩,⟨Z1280,Z4058,Z1280,Z1280⟩,(R u70 Z1949 70),Z2630⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u96 Z1419 96),Z4161,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2170,(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 Z3201 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z958,Z3922,Z958,Z958⟩,(R u96 Z1615 96),Z2360⟩,⟨⟨Z463,Z3415,Z463,Z463⟩,⟨(R u70 Z1103 70),Z3999,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1837 100),Z2463⟩,⟨⟨Z609,Z3594,Z609,Z609⟩,⟨Z1325,Z4079,Z1325,Z1325⟩,(R u71 Z1991 71),(R u100 Z2681 100)⟩,⟨⟨(R u96 Z771 96),Z3787,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1452 u61 61),(R (R Z2222 u105 105) u123 123),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2889,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 Z854 50),Z3861,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1505 u32 32),(R u100 Z2269 100)⟩,⟨⟨(R u71 Z310 71),(R (R Z3262 u123 123) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z3945,Z1002,Z1002⟩,(R u1 Z1653 1),Z2388⟩,⟨⟨Z506,Z3469,Z506,Z506⟩,⟨(R u71 Z1156 71),Z4023,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z650 6),Z3665,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4124,Z1375,Z1375⟩,Z2061,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3886,Z902,Z902⟩,Z1534,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z373 1),Z3324,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z3967,Z1037,Z1037⟩,(R u100 Z1730 100),Z2413⟩,⟨⟨(R Z549 u44 44),Z3512,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1223 57),Z4043,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨(R u7 Z691 7),Z3715,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1405,(R Z4143 u56 56),Z1405,Z1405⟩,(R (R Z2138 u44 44) u58 58),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 Z3093 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,Z3906,Z933,Z933⟩,(R u96 Z1567 96),Z2342⟩,⟨⟨Z433,Z3375,Z433,Z433⟩,⟨(R u6 Z1076 6),Z3983,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,Z2433⟩,⟨⟨Z577,Z3572,Z577,Z577⟩,⟨(R Z1291 u58 58),Z4062,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1958,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z729 71),Z3759,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1428,Z4165,Z1428,Z1428⟩,(R (R Z2193 u44 44) u59 59),Z2817⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3208 u125 125) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3928,Z973,Z973⟩,(R u96 Z1621 96),Z2365⟩,⟨⟨Z473,Z3425,Z473,Z473⟩,⟨(R u7 Z1120 7),Z4005,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1844 100),Z2472⟩,⟨⟨Z616,Z3602,Z616,Z616⟩,⟨Z1334,Z4084,Z1334,Z1334⟩,(R u71 Z1999 71),Z2691⟩,⟨⟨(R u96 Z781 96),Z3801,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1462,Z2253,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2847,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3817,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1479 u89 89) u125 125),(R u100 Z2258 100)⟩,⟨⟨(R u7 Z292 7),Z3231,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,Z3933,Z981,Z981⟩,(R u96 Z1634 96),Z2371⟩,⟨⟨Z481,Z3434,Z481,Z481⟩,⟨(R u7 Z1129 7),Z4010,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1850 100),(R Z2484 u128 128)⟩,⟨⟨(R Z627 u69 69),Z3620,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1346 u59 59),Z4089,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,Z2701⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2901,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3875,Z866,Z866⟩,(R u96 Z1511 96),Z2287⟩,⟨⟨Z315,Z3276,Z315,Z315⟩,⟨Z1009,Z3950,Z1009,Z1009⟩,(R u65 Z1679 65),Z2394⟩,⟨⟨Z516,Z3481,Z516,Z516⟩,⟨(R u96 Z1191 96),Z4029,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1892,(R u50 Z2547 50)⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1384,Z4130,Z1384,Z1384⟩,(R u57 Z2076 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 (R u121 Z2979 121) 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z3895,Z913,Z913⟩,Z1550,Z2330⟩,⟨⟨(R u1 Z383 1),Z3331,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,(R Z3972 u56 56),Z1048,Z1048⟩,Z1760,Z2419⟩,⟨⟨Z554,Z3522,Z554,Z554⟩,⟨(R u57 Z1232 57),Z4048,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1935 70),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3722,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1410,(R Z4154 u56 56),Z1410,Z1410⟩,(R u122 Z2155 122),Z2783⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3173,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z945,Z3911,Z945,Z945⟩,Z1573,Z2351⟩,⟨⟨Z443,Z3384,Z443,Z443⟩,⟨(R u70 Z1091 70),Z3988,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1829 100),(R Z2456 u44 44)⟩,⟨⟨Z584,Z3579,Z584,Z584⟩,⟨(R u122 Z1308 122),Z4069,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u7 Z1971 7),(R u50 Z2649 50)⟩,⟨⟨Z743,Z3776,Z743,Z743⟩,Z1436,Z2203,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z821 65),Z3833,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,Z2262⟩,⟨⟨(R u7 Z297 7),(R Z3236 u59 59),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z3937,Z992,Z992⟩,(R (R u96 Z1638 96) u128 128),Z2379⟩,⟨⟨Z493,Z3441,Z493,Z493⟩,⟨(R u71 Z1144 71),Z4014,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1866,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z633,Z3641,Z633,Z633⟩,⟨Z1356,Z4117,Z1356,Z1356⟩,(R u100 Z2042 100),Z2707⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2908,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3879,Z892,Z892⟩,Z1516,(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3317,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z3958,Z1022,Z1022⟩,(R u50 Z1699 50),Z2399⟩,⟨⟨Z525,Z3498,Z525,Z525⟩,⟨(R u96 Z1198 96),Z4033,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1902 u69 69),(R u50 Z2557 50)⟩,⟨⟨(R u70 Z673 70),Z3701,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1391,Z4135,Z1391,Z1391⟩,(R u57 Z2083 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,Z3070,Z141,Z141⟩,⟨Z922,Z3899,Z922,Z922⟩,(R Z1559 u32 32),Z2334⟩,⟨⟨(R u65 Z399 65),Z3339,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z3976,Z1057,Z1057⟩,(R u100 Z1773 100),Z2424⟩,⟨⟨Z559,Z3546,Z559,Z559⟩,⟨Z1270,Z4054,Z1270,Z1270⟩,(R u70 Z1944 70),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3737,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1414 96),(R Z4158 u56 56),(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2161,Z2794⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3180 u58 58) u61 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3919,Z951,Z951⟩,Z1579,Z2357⟩,⟨⟨Z454,Z3390,Z454,Z454⟩,⟨(R u70 Z1099 70),Z3996,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1833 100),(R Z2460 u44 44)⟩,⟨⟨Z599,Z3589,Z599,Z599⟩,⟨(R u122 Z1315 122),Z4074,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u7 Z1977 7),Z2678⟩,⟨⟨(R Z763 u32 32),Z3783,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1445,(R (R Z2219 u105 105) u123 123),Z2834⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3840,Z845,Z845⟩,Z1499,(R u100 Z2266 100)⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z3942,Z999,Z999⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨Z501,Z3449,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4018,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z642 6),Z3651,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4121,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u100 Z2049 100),Z2719⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z897 u114 114),Z3883,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1522 96),Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3321,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,(R u100 Z1720 100),Z2410⟩,⟨⟨Z530,Z3505,Z530,Z530⟩,⟨(R u96 Z1207 96),Z4039,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1914 6),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u70 Z679 70),Z3710,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1402 96),Z4139,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2124,(R u50 Z2760 50)⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z188,Z188⟩,⟨Z928,Z3903,Z928,Z928⟩,(R u96 Z1564 96),Z2339⟩,⟨⟨Z424,Z3353,Z424,Z424⟩,⟨(R u6 Z1071 6),Z3980,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1778 100),Z2430⟩,⟨⟨Z574,Z3568,Z574,Z574⟩,⟨Z1281,(R Z4059 u56 56),Z1281,Z1281⟩,(R u70 Z1950 70),Z2639⟩,⟨⟨(R u71 Z723 71),Z3756,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u96 Z1420 96),(R Z4162 u56 56),(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2181,(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3202 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z959,Z3923,Z959,Z959⟩,(R u96 Z1616 96),Z2361⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨Z1105,Z4000,Z1105,Z1105⟩,(R u100 Z1839 100),Z2465⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨Z1328,Z4080,Z1328,Z1328⟩,(R u71 Z1993 71),Z2682⟩,⟨⟨Z772,Z3789,Z772,Z772⟩,(R Z1453 u61 61),Z2250,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3866,Z856,Z856⟩,(R Z1507 u32 32),Z2272⟩,⟨⟨(R u71 Z311 71),(R (R Z3263 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z3946,Z1003,Z1003⟩,(R u1 Z1655 1),Z2389⟩,⟨⟨Z507,Z3470,Z507,Z507⟩,⟨Z1158,Z4024,Z1158,Z1158⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z651 6),Z3666,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,Z4126,Z1377,Z1377⟩,(R u57 Z2067 57),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 (R u121 Z2973 121) 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3887,Z903,Z903⟩,Z1545,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3325,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z3968,Z1039,Z1039⟩,(R Z1744 u114 114),Z2414⟩,⟨⟨(R Z550 u44 44),Z3515,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1225 57),(R Z4044 u56 56),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1921 6),Z2597⟩,⟨⟨(R u7 Z694 7),Z3716,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1406 96),Z4144,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R (R Z2140 u44 44) u58 58),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u122 Z3094 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z935,Z3907,Z935,Z935⟩,(R u96 Z1569 96),Z2343⟩,⟨⟨Z434,Z3376,Z434,Z434⟩,⟨(R u6 Z1077 6),Z3984,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1786,Z2434⟩,⟨⟨Z578,Z3574,Z578,Z578⟩,⟨(R Z1292 u58 58),Z4063,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1962 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3760,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1429,Z4166,Z1429,Z1429⟩,(R (R Z2194 u44 44) u59 59),Z2818⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3211,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z975,Z3929,Z975,Z975⟩,(R u96 Z1624 96),Z2366⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨(R u7 Z1122 7),Z4006,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1846 100),Z2474⟩,⟨⟨Z618,Z3606,Z618,Z618⟩,⟨Z1336,Z4085,Z1336,Z1336⟩,(R u71 Z2000 71),(R u100 Z2692 100)⟩,⟨⟨(R u96 Z784 96),Z3803,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1468,(R u100 Z2254 100),Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2849,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1480 u89 89) u125 125),Z2259⟩,⟨⟨(R u7 Z294 7),(R (R Z3232 u59 59) u61 61),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z983,Z3934,Z983,Z983⟩,(R (R u96 Z1635 96) u128 128),Z2376⟩,⟨⟨Z484,Z3436,Z484,Z484⟩,⟨(R u7 Z1130 7),Z4011,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1851 100),(R Z2485 u128 128)⟩,⟨⟨(R Z628 u69 69),Z3632,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1347 u59 59),Z4113,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,Z2703⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2904,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3876,Z872,Z872⟩,Z1512,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3286 u32 32) u56 56),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z3951,Z1013,Z1013⟩,(R (R Z1687 u105 105) u113 113),Z2395⟩,⟨⟨Z519,Z3483,Z519,Z519⟩,⟨Z1193,Z4030,Z1193,Z1193⟩,Z1895,(R u50 Z2548 50)⟩,⟨⟨(R u70 Z667 70),Z3691,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1385,Z4131,Z1385,Z1385⟩,(R u57 Z2078 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 (R u121 Z2982 121) 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z3896,Z916,Z916⟩,Z1552,Z2331⟩,⟨⟨(R u1 Z385 1),Z3333,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1051 u69 69),Z3973,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1763,Z2420⟩,⟨⟨Z555,Z3524,Z555,Z555⟩,⟨(R u57 Z1234 57),Z4049,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1938 70),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3724,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1411,Z4155,Z1411,Z1411⟩,(R u122 Z2157 122),Z2787⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3174,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z947,Z3912,Z947,Z947⟩,Z1575,Z2353⟩,⟨⟨Z450,Z3385,Z450,Z450⟩,⟨(R u70 Z1093 70),Z3993,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1830 100),(R Z2457 u44 44)⟩,⟨⟨Z586,Z3581,Z586,Z586⟩,⟨Z1312,Z4071,Z1312,Z1312⟩,(R u7 Z1973 7),(R u50 Z2651 50)⟩,⟨⟨Z746,Z3778,Z746,Z746⟩,Z1439,Z2205,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2855,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3835,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R u100 Z2263 100)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,Z3938,Z993,Z993⟩,(R (R u96 Z1639 96) u128 128),Z2380⟩,⟨⟨Z495,Z3443,Z495,Z495⟩,⟨(R u71 Z1146 71),Z4015,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1869,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u6 Z635 6),Z3642,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1365,Z4118,Z1365,Z1365⟩,(R u100 Z2043 100),Z2710⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2909 u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z894 u114 114),Z3880,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1518 96),(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3318,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z3959,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u50 Z1701 50),Z2401⟩,⟨⟨Z526,Z3500,Z526,Z526⟩,⟨(R u96 Z1200 96),Z4034,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1905,(R u50 Z2560 50)⟩,⟨⟨(R u70 Z674 70),Z3706,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1395,(R Z4136 u56 56),Z1395,Z1395⟩,Z2086,Z2753⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z924,Z3900,Z924,Z924⟩,(R u96 Z1561 96),Z2335⟩,⟨⟨(R u65 Z405 65),Z3341,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z3977,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1774 100),Z2425⟩,⟨⟨Z560,Z3563,Z560,Z560⟩,⟨Z1274,Z4055,Z1274,Z1274⟩,(R u70 Z1946 70),Z2626⟩,⟨⟨(R u71 Z717 71),Z3739,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1415,Z4159,Z1415,Z1415⟩,(R u122 Z2163 122),(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3181 u58 58) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z953,Z3920,Z953,Z953⟩,Z1586,Z2358⟩,⟨⟨Z459,Z3412,Z459,Z459⟩,⟨(R u70 Z1100 70),Z3997,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1834 100),(R Z2461 u44 44)⟩,⟨⟨(R Z601 u5 5),Z3591,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1316 u89 89),Z4075,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1978 7),(R u100 Z2679 100)⟩,⟨⟨(R u96 Z768 96),Z3784,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1450 u61 61),(R (R Z2220 u105 105) u123 123),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3841,Z847,Z847⟩,Z1500,(R u100 Z2267 100)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z3943,Z1000,Z1000⟩,(R u1 Z1649 1),Z2385⟩,⟨⟨Z503,Z3454,Z503,Z503⟩,⟨(R u71 Z1153 71),Z4021,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1373 u123 123),Z4122,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2051,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3884,Z898,Z898⟩,(R u96 Z1523 96),Z2317⟩,⟨⟨Z368,Z3322,Z368,Z368⟩,⟨Z1034,Z3963,Z1034,Z1034⟩,(R u100 Z1721 100),Z2411⟩,⟨⟨Z533,Z3508,Z533,Z533⟩,⟨Z1212,Z4040,Z1212,Z1212⟩,(R u6 Z1915 6),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z686,Z3712,Z686,Z686⟩,⟨Z1403,Z4141,Z1403,Z1403⟩,Z2126,Z2761⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3078 u44 44) u58 58) u188 188),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z3904,Z929,Z929⟩,(R u96 Z1565 96),Z2340⟩,⟨⟨Z425,Z3372,Z425,Z425⟩,⟨(R u6 Z1073 6),Z3981,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1780 100),Z2431⟩,⟨⟨Z575,Z3569,Z575,Z575⟩,⟨Z1283,Z4060,Z1283,Z1283⟩,(R u70 Z1951 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3757,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1421,(R Z4163 u56 56),Z1421,Z1421⟩,Z2185,(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3203 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z965,Z3924,Z965,Z965⟩,(R u96 Z1618 96),Z2362⟩,⟨⟨Z469,Z3422,Z469,Z469⟩,⟨Z1110,Z4003,Z1110,Z1110⟩,(R u100 Z1841 100),Z2468⟩,⟨⟨Z612,Z3598,Z612,Z612⟩,⟨Z1330,Z4081,Z1330,Z1330⟩,(R u71 Z1994 71),(R u100 Z2683 100)⟩,⟨⟨(R u96 Z775 96),Z3791,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1454 u61 61),(R u100 Z2251 100),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2895,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u50 Z858 50),Z3868,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1508 96),Z2276⟩,⟨⟨(R u71 Z312 71),Z3265,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3947,Z1004,Z1004⟩,(R u1 Z1659 1),Z2390⟩,⟨⟨Z510,Z3472,Z510,Z510⟩,⟨Z1163,Z4026,Z1163,Z1163⟩,Z1886,(R u50 Z2542 50)⟩,⟨⟨(R u6 Z653 6),Z3668,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1378,Z4127,Z1378,Z1378⟩,(R u57 Z2070 57),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 (R u121 Z2975 121) 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3888,Z905,Z905⟩,Z1546,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3326,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z3969,Z1041,Z1041⟩,Z1746,Z2415⟩,⟨⟨(R Z551 u44 44),Z3517,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1226 57),Z4045,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1923 6),Z2600⟩,⟨⟨(R u7 Z695 7),Z3718,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1407 96),Z4145,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R (R Z2141 u44 44) u58 58),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3103 u123 123) u128 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3908,Z937,Z937⟩,(R u96 Z1570 96),Z2345⟩,⟨⟨Z437,Z3378,Z437,Z437⟩,⟨Z1079,Z3985,Z1079,Z1079⟩,Z1789,Z2435⟩,⟨⟨Z579,Z3575,Z579,Z579⟩,⟨(R Z1293 u58 58),Z4066,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3762,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1430,Z4167,Z1430,Z1430⟩,(R (R Z2195 u44 44) u59 59),Z2819⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3219,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z3930,Z977,Z977⟩,(R u96 Z1625 96),Z2367⟩,⟨⟨Z477,Z3428,Z477,Z477⟩,⟨(R u7 Z1124 7),(R Z4007 u56 56),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1847 100),Z2476⟩,⟨⟨Z619,Z3610,Z619,Z619⟩,⟨Z1339,(R Z4086 u56 56),Z1339,Z1339⟩,(R u71 Z2002 71),(R u100 Z2693 100)⟩,⟨⟨Z787,Z3805,Z787,Z787⟩,(R (R Z1476 u89 89) u125 125),Z2255,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2850,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3824,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1481,(R u100 Z2260 100)⟩,⟨⟨(R u7 Z295 7),(R (R Z3233 u59 59) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z3935,Z986,Z986⟩,(R (R u96 Z1636 96) u128 128),Z2377⟩,⟨⟨Z487,Z3437,Z487,Z487⟩,⟨(R u71 Z1139 71),Z4012,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,(R Z2486 u128 128)⟩,⟨⟨(R Z630 u69 69),Z3633,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1348 u59 59),Z4114,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R (R Z2034 u36 36) u56 56),Z2704⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2906 u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3877,Z873,Z873⟩,Z1513,(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3288 u32 32) u56 56),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1017,Z3952,Z1017,Z1017⟩,Z1693,Z2396⟩,⟨⟨Z521,Z3486,Z521,Z521⟩,⟨(R u96 Z1194 96),Z4031,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1900 u69 69),(R u50 Z2553 50)⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,Z4132,Z1389,Z1389⟩,(R u57 Z2080 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 (R Z2998 u114 114) 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3897,Z919,Z919⟩,Z1553,Z2332⟩,⟨⟨(R u1 Z386 1),Z3335,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1053 u69 69),Z3974,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1768 u36 36),Z2421⟩,⟨⟨Z557,Z3531,Z557,Z557⟩,⟨(R u57 Z1235 57),Z4052,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1940 70),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3733,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u96 Z1412 96),Z4156,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u122 Z2159 122),Z2788⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3178,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,Z3917,Z949,Z949⟩,Z1576,Z2355⟩,⟨⟨Z451,Z3386,Z451,Z451⟩,⟨(R u70 Z1095 70),Z3994,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1831 100),(R Z2458 u44 44)⟩,⟨⟨Z590,Z3582,Z590,Z590⟩,⟨(R u122 Z1313 122),Z4072,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u7 Z1974 7),Z2656⟩,⟨⟨Z752,Z3780,Z752,Z752⟩,Z1440,Z2214,(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2856,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3837,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R u100 Z2264 100)⟩,⟨⟨(R u71 Z301 71),Z3257,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z994,Z3939,Z994,Z994⟩,Z1640,Z2381⟩,⟨⟨Z496,Z3445,Z496,Z496⟩,⟨(R u71 Z1148 71),Z4016,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u6 Z638 6),Z3644,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4119 u56 56),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2045,Z2712⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2910 u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z895 u114 114),Z3881,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1519 96),Z2304⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3319,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z3960,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u50 Z1710 50),Z2404⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,⟨Z1202,Z4037,Z1202,Z1202⟩,(R u6 Z1909 6),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u70 Z676 70),Z3707,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1398 u32 32),Z4137,(R Z1398 u32 32),(R Z1398 u32 32)⟩,Z2117,(R u50 Z2758 50)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z3074 u58 58) u59 59) u188 188),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z925,Z3901,Z925,Z925⟩,(R u96 Z1562 96),Z2336⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3351,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1065 6),Z3978,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1775 100),Z2427⟩,⟨⟨Z564,Z3564,Z564,Z564⟩,⟨Z1275,Z4057,Z1275,Z1275⟩,(R u70 Z1947 70),Z2627⟩,⟨⟨(R u71 Z720 71),Z3743,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u96 Z1418 96),Z4160,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R Z2165 u105 105),(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3183 u58 58) u61 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z955,Z3921,Z955,Z955⟩,(R u96 Z1614 96),Z2359⟩,⟨⟨Z460,Z3413,Z460,Z460⟩,⟨(R u70 Z1102 70),Z3998,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1835 100),Z2462⟩,⟨⟨(R Z602 u5 5),Z3593,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1322,Z4076,Z1322,Z1322⟩,(R u71 Z1988 71),Z2680⟩,⟨⟨Z769,Z3786,Z769,Z769⟩,(R Z1451 u61 61),(R Z2221 u123 123),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2888,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 Z849 50),Z3854,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1502 u32 32),Z2268⟩,⟨⟨(R u71 Z309 71),(R (R Z3261 u125 125) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z3944,Z1001,Z1001⟩,(R u1 Z1650 1),Z2387⟩,⟨⟨Z504,Z3458,Z504,Z504⟩,⟨(R u71 Z1155 71),Z4022,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4123,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u100 Z2054 100),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3885,Z900,Z900⟩,Z1532,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z3964,Z1035,Z1035⟩,Z1724,Z2412⟩,⟨⟨Z539,Z3509,Z539,Z539⟩,⟨(R u57 Z1220 57),Z4042,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1918 6),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u7 Z688 7),Z3713,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1404,Z4142,Z1404,Z1404⟩,Z2135,Z2762⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 Z3092 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3905,Z931,Z931⟩,(R u96 Z1566 96),Z2341⟩,⟨⟨Z431,Z3373,Z431,Z431⟩,⟨(R u6 Z1074 6),Z3982,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1783,Z2432⟩,⟨⟨Z576,Z3570,Z576,Z576⟩,⟨Z1290,Z4061,Z1290,Z1290⟩,Z1952,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3758,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1425,(R Z4164 u56 56),Z1425,Z1425⟩,(R (R Z2191 u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3204,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3927,Z972,Z972⟩,(R u96 Z1619 96),Z2363⟩,⟨⟨Z472,Z3424,Z472,Z472⟩,⟨(R u7 Z1118 7),Z4004,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1842 100),Z2470⟩,⟨⟨Z613,Z3599,Z613,Z613⟩,⟨Z1333,Z4082,Z1333,Z1333⟩,(R u71 Z1997 71),(R u100 Z2690 100)⟩,⟨⟨(R u96 Z777 96),Z3792,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1457,Z2252,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2897,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z860 50),Z3873,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1509 96),Z2281⟩,⟨⟨(R u71 Z313 71),Z3267,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1005,Z3948,Z1005,Z1005⟩,(R u65 Z1670 65),Z2392⟩,⟨⟨Z512,Z3473,Z512,Z512⟩,⟨(R (R Z1187 u32 32) u56 56),Z4027,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1889,(R u50 Z2544 50)⟩,⟨⟨Z656,Z3670,Z656,Z656⟩,⟨Z1379,(R Z4128 u56 56),Z1379,Z1379⟩,(R u57 Z2072 57),Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 (R u121 Z2976 121) 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3890,Z907,Z907⟩,Z1547,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3327,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3970,Z1043,Z1043⟩,Z1757,Z2416⟩,⟨⟨(R Z552 u44 44),Z3519,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1229 57),Z4046,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1924 6),Z2601⟩,⟨⟨(R u7 Z697 7),Z3719,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 Z1408 96),Z4146,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R Z2142 u58 58),Z2781⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3158,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z939,Z3909,Z939,Z939⟩,Z1571,Z2346⟩,⟨⟨Z440,Z3380,Z440,Z440⟩,⟨(R u70 Z1086 70),Z3986,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1798,Z2438⟩,⟨⟨Z580,Z3577,Z580,Z580⟩,⟨(R Z1294 u58 58),Z4067,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z735,Z3763,Z735,Z735⟩,Z1431,(R Z2196 u59 59),Z2820⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3220,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,(R Z3931 u56 56),Z978,Z978⟩,(R u96 Z1627 96),Z2368⟩,⟨⟨Z478,Z3432,Z478,Z478⟩,⟨(R u7 Z1126 7),(R Z4008 u56 56),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1848 100),(R Z2482 u128 128)⟩,⟨⟨Z622,Z3611,Z622,Z622⟩,⟨(R Z1344 u59 59),Z4087,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),(R Z2695 u114 114)⟩,⟨⟨Z792,Z3806,Z792,Z792⟩,(R (R Z1477 u89 89) u125 125),Z2256,Z2845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
