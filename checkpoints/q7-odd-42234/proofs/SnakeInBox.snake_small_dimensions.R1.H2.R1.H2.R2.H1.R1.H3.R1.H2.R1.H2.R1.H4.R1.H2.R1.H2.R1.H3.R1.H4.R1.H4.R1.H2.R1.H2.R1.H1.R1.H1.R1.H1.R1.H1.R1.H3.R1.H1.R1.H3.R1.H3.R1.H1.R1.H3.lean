import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2467308 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (lf 15503581351) (lf 56630687948871) (lf 16712016073)) (node (node (lf 1433745) (lf 1089543) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 5436465223) (lf 3080313)) (node (node (lf 14429659287) (lf 12080021521) (lf 14429659287) (lf 14429659287)) (lf 16711622809) (lf 1540282755446259734) (lf 3227907)) (node (node (lf 6375612447) (lf 138551887888456) (lf 6375612447) (lf 6375612447)) (lf 140200551866527) (lf 69825364418591) (lf 3244331))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 1044936279761125512) (lf 1477224663142154308) (lf 68726792429645)) (node (node (lf 1450129) (lf 14362001413) (lf 1450129) (lf 1450129)) (lf 97318457409680) (lf 14966972615) (lf 8389615707)) (node (node (lf 119307280507017) (lf 1916945) (lf 119307280507017) (lf 119307280507017)) (lf 105015911211163) (lf 119311307448473) (lf 3178765)) (node (node (lf 14966841503) (lf 139652339056726) (lf 14966841503) (lf 14966841503)) (lf 1441184869865881632) (lf 193520355377184) (lf 3178813))) (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 1663051) (lf 7449927727)) (node (node (lf 1220629) (lf 139271) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 114912791167120) (lf 140754468831452)) (node (node (lf 120407194837147) (lf 15704719384) (lf 120407194837147) (lf 120407194837147)) (lf 4094074909) (lf 14832853147) (lf 3227925)) (node (node (lf 3422871587) (lf 16644915320) (lf 3422871587) (lf 3422871587)) (lf 46734143692867) (lf 130307766132933) (lf 3342661))) (node (node (node (lf 1286289) (lf 3375485) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 5436448837) (lf 1144045712696787118)) (node (node (lf 117110136316053) (lf 14630469639) (lf 117110136316053) (lf 117110136316053)) (lf 12752044182) (lf 186922681532436) (lf 141304358887647)) (node (node (lf 10478020867438799962132) (lf 116560715481146) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1135011022429913244) (lf 1826911) (lf 3277083)) (node (lf 12148056227) (lf 125907840344261) (lf 131407277777063) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (lf 15503515811) (lf 127007083520195) (lf 130307900137643)) (node (node (lf 1695879) (lf 1089553) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 6375989323) (lf 25233924152)) (node (node (lf 7895918115861830975622) (lf 13422362641) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33539064487963) (lf 14564384919) (lf 3326211)) (node (node (lf 4228112407) (lf 125358553464916) (lf 4228112407) (lf 4228112407)) (lf 4228358201) (lf 140202699612319) (lf 3457327))) (node (node (node (lf 565253) (lf 3342703) (lf 565253) (lf 565253)) (lf 32438747504683) (lf 1477224663142137864) (lf 130307900350669)) (node (node (lf 1812111379) (lf 15301640197) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 1712209) (lf 8255135803)) (node (node (lf 7969822190145161576596) (lf 16912449553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466155389082) (lf 977398781112287384) (lf 3293453)) (node (node (lf 2214846489) (lf 136354072559706) (lf 2214846489) (lf 2214846489)) (lf 6644342851) (lf 6778806307) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1417261) (lf 129206509478091) (lf 69826438291503)) (node (node (lf 46732801122323) (lf 10200743943) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 1745091) (lf 1153060608667254972)) (node (node (lf 120407194820755) (lf 102266661453876) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810925) (lf 14698504347) (lf 3227927)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (lf 55531042021443) (lf 129757943210148) (lf 3342663))) (node (node (node (lf 1417349) (lf 3473789) (lf 1417349) (lf 1417349)) (lf 15906250925) (lf 13758980293) (lf 7449747505)) (node (node (lf 7822230218758660702340) (lf 15435874311) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 66524279119897) (lf 14564368533) (lf 140754603065566)) (node (node (lf 14832345243) (lf 126456320278586) (lf 14832345243) (lf 14832345243)) (lf 4228341807) (lf 6376087583) (lf 3359011)) (node (lf 125906229436579) (lf 8412634141899923931268) (lf 127558852591782) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (lf 15637733541) (lf 127007486173379) (lf 129758144315562)) (node (node (lf 927837191354318982) (lf 12080021509) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 7449862223) (lf 136904835801273)) (node (node (lf 31337759301653) (lf 14362001425) (lf 31337759301653) (lf 31337759301653)) (lf 94905178124558541550665770) (lf 999917878962077846) (lf 3482023)) (node (node (lf 10805829783) (lf 138552693194836) (lf 10805829783) (lf 10805829783)) (lf 4228259873) (lf 1004422578034032798) (lf 3473717))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (lf 1342104577746755618) (lf 119310502109321) (lf 139104127590605)) (node (node (lf 3422773267) (lf 1916933) (lf 3422773267) (lf 3422773267)) (lf 33538661834789) (lf 5436465225) (lf 1711436586065690684)) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (lf 4094124061) (lf 1558297154224209946) (lf 3244303)) (node (node (lf 270365) (lf 15705342052) (lf 270365) (lf 270365)) (lf 11880144576919061954627) (lf 59930162520133) (lf 3506497))) (node (node (node (lf 368657) (lf 3539321) (lf 368657) (lf 368657)) (lf 3288703013) (lf 129207314800843) (lf 131407411994799)) (node (node (lf 46732801187861) (lf 12482723847) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 1761427) (lf 69827243532351)) (node (node (lf 981871590655615122) (lf 119858847760436) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 139103053766813) (lf 3408153)) (node (lf 1351717) (lf 55531042086981) (lf 1892455) (lf 3457353))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 14832771277) (lf 1657385143260282928)) (node (node (lf 47830836387863) (lf 16643981319) (lf 47830836387863) (lf 47830836387863)) (lf 12416622745) (lf 121510330671253) (lf 141304359002361)) (node (node (lf 12684861589) (lf 139650460008506) (lf 12684861589) (lf 12684861589)) (lf 8523341855) (lf 8523604047) (lf 3195173)) (node (lf 125906229502117) (lf 1630279) (lf 128108608659657) (lf 3473751)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 15637717129) (lf 8486466154191170060422) (lf 7315693645)) (node (node (lf 401425) (lf 13422362629) (lf 401425) (lf 401425)) (lf 16040583343) (lf 16040730831) (lf 136904768684216)) (node (node (lf 10330428900450345598984) (lf 15301640209) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 94905178124557991190806554) (lf 136903762043081) (lf 3178761)) (node (node (lf 12819095707) (lf 126458199326806) (lf 12819095707) (lf 12819095707)) (lf 1441185969646010416) (lf 6376005665) (lf 3359035))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 8560226109437932765320) (lf 1135037413527748780)) (node (node (lf 1220755) (lf 16912449541) (lf 1220755) (lf 1220755)) (lf 33538661720085) (lf 663629) (lf 141304224653533)) (node (node (lf 50031738707987) (lf 117657945423896) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860085) (lf 14967087323) (lf 3490067)) (node (node (lf 1335331) (lf 15705358438) (lf 1335331) (lf 1335331)) (lf 13624729795) (lf 1603340847750594628) (lf 3490115))) (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (lf 7315234853) (lf 1679437) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 14227767303) (lf 99516339626131) (lf 99516339626131)) (lf 12752191654) (lf 1744981) (lf 1720444884831944766)) (node (node (lf 4093878299) (lf 136351522422836) (lf 4093878299) (lf 4093878299)) (lf 139100905971885) (lf 995415378645057692) (lf 3522841)) (node (lf 55528894341157) (lf 125907571876035) (lf 13208364209366475784230) (lf 3244363))) (node (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (lf 4228259887) (lf 15906611405) (lf 1007667)) (node (node (lf 10256777027746147745798) (lf 17046683655) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 16711622809) (lf 188022797295686) (lf 3162371)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 12819325103) (lf 52232909938719) (lf 3227943)) (node (lf 1324083581831888902) (lf 56630151028807) (lf 15638257865) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (lf 1892519) (lf 98530627489893313900199942) (lf 1117020816129425608)) (node (node (lf 1695889) (lf 1106053) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 6376005711) (lf 25233924152)) (node (node (lf 10671546515) (lf 12080783412) (lf 10671546515) (lf 10671546515)) (lf 1531963) (lf 1540282755446259734) (lf 3260675)) (node (node (lf 2080595991) (lf 139651399532616) (lf 2080595991) (lf 2080595991)) (lf 17114325167) (lf 122610245099727) (lf 3260715))) (node (node (node (lf 73733) (lf 3506535) (lf 73733) (lf 73733)) (lf 1044936280432230536) (lf 12101424440460528091144) (lf 68726792429613)) (node (node (lf 1712273) (lf 14362386518) (lf 1712273) (lf 1712273)) (lf 3959857203) (lf 16040714439) (lf 8389615675)) (node (node (lf 119307280490633) (lf 1917073) (lf 119307280490633) (lf 119307280490633)) (lf 104466222637226) (lf 136903762026649) (lf 3195149)) (node (node (lf 8191210140627843104918) (lf 125358956118106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1597507) (lf 23622975520) (lf 3277117))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 1486230763086635074) (lf 8523735119)) (node (node (lf 29138736029715) (lf 1187847) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608667668) (lf 114912656949392) (lf 140754468831420)) (node (node (lf 102814874558611) (lf 136349643374616) (lf 102814874558611) (lf 102814874558611)) (lf 8389107765) (lf 121510733373595) (lf 3277077)) (node (node (lf 3422904355) (lf 16913350780) (lf 3422904355) (lf 3422904355)) (lf 55530236715075) (lf 130307766132901) (lf 3162439))) (node (node (node (lf 1417361) (lf 3391869) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 7315529805) (lf 1144045712428351662)) (node (node (lf 117110136348821) (lf 14630838362) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 186922681532436) (lf 141304358887615)) (node (node (lf 10805813403) (lf 117660227125306) (lf 10805813403) (lf 10805813403)) (lf 1135011022429847708) (lf 6376087639) (lf 3440925)) (node (lf 15369281699) (lf 125908377215173) (lf 128108608413863) (lf 3424597)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503581351) (lf 118211393167559) (lf 131407411765419)) (node (node (lf 1433759) (lf 1187973) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 7449731147) (lf 141303956185305)) (node (node (lf 1253401) (lf 13422960712) (lf 1253401) (lf 1253401)) (lf 67624059232283) (lf 14967038103) (lf 3350935)) (node (node (lf 6375596055) (lf 126458065109076) (lf 6375596055) (lf 6375596055)) (lf 4228358177) (lf 140202699579599) (lf 3375413))) (node (node (node (lf 1122437) (lf 3375473) (lf 1122437) (lf 1122437)) (lf 32438613270563) (lf 128106595147973) (lf 130307900350637)) (node (node (lf 3422724115) (lf 15301910628) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 5436465229) (lf 13946306041455445753914)) (node (node (lf 7969822186296669536392) (lf 16912621692) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1548349) (lf 1117012018962530456) (lf 3326221)) (node (node (lf 270367) (lf 138553095848026) (lf 270367) (lf 270367)) (lf 5033746499) (lf 6913024067) (lf 3375425))) (node (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (lf 3288703019) (lf 129206375243971) (lf 13503584176538181550126)) (node (node (lf 29139004497941) (lf 10201653272) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524836) (lf 1745043) (lf 2089087)) (node (node (lf 120409073901723) (lf 109963242962996) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810909) (lf 999920078253801626) (lf 3277079)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (lf 46734412161093) (lf 127558718357668) (lf 3375433))) (node (node (node (lf 1679493) (lf 3506557) (lf 1679493) (lf 1679493)) (lf 12684992677) (lf 14832738507) (lf 7315529777)) (node (node (lf 7822230220957683957892) (lf 15436144742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120639513) (lf 14832804037) (lf 140754603065534)) (node (node (lf 10805813397) (lf 15704997946) (lf 10805813397) (lf 10805813397)) (lf 4228341791) (lf 6376054863) (lf 3391779)) (node (lf 12148121765) (lf 8412670170696942895236) (lf 1071984270166769830) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 15637880999) (lf 127008023044291) (lf 130857655943338)) (node (node (lf 1187857) (lf 12080685108) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 14027448523) (lf 140754200363224)) (node (node (lf 18143619751945) (lf 14362484822) (lf 18143619751945) (lf 18143619751945)) (lf 94905178124558541550665754) (lf 119311441764553) (lf 3514795)) (node (node (lf 12819112095) (lf 139652204838996) (lf 12819112095) (lf 12819112095)) (lf 4094107697) (lf 1144036915530088606) (lf 3506485))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 119311039013001) (lf 139104127590573)) (node (node (lf 10109040946669330530323) (lf 1917061) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 33538661834773) (lf 663631) (lf 208915598884924)) (node (node (lf 32437539397651) (lf 102264782405656) (lf 32437539397651) (lf 32437539397651)) (lf 8389107771) (lf 1558312547588464666) (lf 3260687)) (node (node (lf 270361) (lf 136354743648356) (lf 270361) (lf 270361)) (lf 13356277955) (lf 59930162520101) (lf 3522881))) (node (node (node (lf 630801) (lf 3162491) (lf 630801) (lf 630801)) (lf 4094042157) (lf 129207314768067) (lf 140203773485263)) (node (node (lf 83417800140907063963435012) (lf 12483354682) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 1794243) (lf 69826438225983)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021045) (lf 139103053717709) (lf 3424537)) (node (lf 29140078338083) (lf 97926090784102505085681668) (lf 61029808365639) (lf 3490121))) (node (node (node (lf 918828892453732484) (lf 3408255) (lf 918828892453732484) (lf 918828892453732484)) (lf 1433647) (lf 15906513101) (lf 202317522141232)) (node (node (lf 47830836371475) (lf 16644104312) (lf 47830836371475) (lf 47830836371475)) (lf 16711622837) (lf 990910679573102740) (lf 17249059068)) (node (node (lf 14832345237) (lf 116561655005256) (lf 14832345237) (lf 14832345237)) (lf 69823216705583) (lf 8523603999) (lf 3227941)) (node (lf 8412526040113556504708) (lf 47833655337027) (lf 15638257893) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 828759099600830600) (lf 8486466157489704943750) (lf 7315693613)) (node (node (lf 663569) (lf 13422862408) (lf 663569) (lf 663569)) (lf 1450033) (lf 13893198023) (lf 1153058409375531192)) (node (node (lf 10330428900450345582600) (lf 15302008932) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105016045559979) (lf 119311441666201) (lf 3211529)) (node (node (lf 14966579355) (lf 15705227350) (lf 14966579355) (lf 14966579355)) (lf 1441185969646010400) (lf 23623090256) (lf 3391803))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 10403111059) (lf 16912523388) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782372) (lf 663625) (lf 141304224653501)) (node (node (lf 10404224882845128286226) (lf 119856968712216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860077) (lf 122610379350219) (lf 3522835)) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (lf 1630403) (lf 1603340847750594596) (lf 3178821))) (node (node (node (lf 630813) (lf 3277179) (lf 630813) (lf 630813)) (lf 7315365933) (lf 5436448843) (lf 1144045712696983758)) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (lf 12752191638) (lf 22817710148) (lf 14093884496544365527102)) (node (node (lf 2214830101) (lf 138550545711156) (lf 2214830101) (lf 2214830101)) (lf 139100905971869) (lf 1135028616763703452) (lf 3162395)) (node (lf 10773132750418740527108) (lf 125907840311491) (lf 1612345298024710182) (lf 3260747))) (node (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (lf 7449485359) (lf 8707854109071898132676) (lf 811059)) (node (node (lf 10256777031044682629126) (lf 17046757502) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416622745) (lf 1540282755446259734) (lf 3187075)) (node (node (lf 2214846491) (lf 126457259802696) (lf 2214846491) (lf 2214846491)) (lf 12819325087) (lf 69825364451407) (lf 3309863)) (node (lf 1368227) (lf 56630687899719) (lf 136904835899593) (lf 3440987))))) (node (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (lf 11745419427) (lf 98531217785703672605851654) (lf 131407546245323)) (node (node (lf 1302663) (lf 139269) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 7449747535) (lf 25233924152)) (node (node (lf 14429642899) (lf 12482723857) (lf 14429642899) (lf 14429642899)) (lf 34638710399027) (lf 14967054551) (lf 3285391)) (node (node (lf 4228112411) (lf 117661971955796) (lf 4228112411) (lf 4228112411)) (lf 17114325151) (lf 140202699612375) (lf 3309867))) (node (node (node (lf 172037) (lf 3342701) (lf 172037) (lf 172037)) (lf 1044936280432214152) (lf 1477220814650114056) (lf 13429788191944442740780)) (node (node (lf 1204243) (lf 14630469637) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 16040845519) (lf 8523833435)) (node (node (lf 6789122479188201341064) (lf 16643981329) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466222637210) (lf 136903761928345) (lf 3244301)) (node (node (lf 1318945) (lf 126458467762266) (lf 1318945) (lf 1318945)) (lf 4765294659) (lf 6913040483) (lf 3309885))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 1486237360290627659) (lf 8523735087)) (node (node (lf 46730922074131) (lf 1105937) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447589) (lf 1761493) (lf 140754468700348)) (node (node (lf 120409073885339) (lf 138548666662936) (lf 120409073885339) (lf 120409073885339)) (lf 8389107757) (lf 14967070923) (lf 3162391)) (node (node (lf 6644129827) (lf 17047568510) (lf 6644129827) (lf 6644129827)) (lf 46734412128323) (lf 128108474179749) (lf 3211591))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 7315497029) (lf 7449976913)) (node (node (lf 6641530511650192507012) (lf 15301640199) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3825639449) (lf 14832836821) (lf 141304358756543)) (node (node (lf 10537361557) (lf 119859250413626) (lf 10537361557) (lf 10537361557)) (lf 1135011022027194524) (lf 6376087631) (lf 3408159)) (node (lf 99517413499043) (lf 125908377247941) (lf 130857454854342) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (lf 12416508069) (lf 127007486189767) (lf 130857723322570)) (node (node (lf 1695903) (lf 10200743941) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 6375989319) (lf 141303956185273)) (node (node (lf 18143619768341) (lf 14227767313) (lf 18143619768341) (lf 18143619768341)) (lf 67624193450027) (lf 14430036119) (lf 3416479)) (node (node (lf 6375858207) (lf 15705210964) (lf 6375858207) (lf 6375858207)) (lf 4228325425) (lf 140202699579551) (lf 3391797))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (lf 1342097980676988962) (lf 119310502125705) (lf 139104127639757)) (node (node (lf 1812127763) (lf 15435874309) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 5436465229) (lf 2072701)) (node (node (lf 7969822190145161576584) (lf 17046683665) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094124085) (lf 1794139) (lf 3162383)) (node (node (lf 2214830105) (lf 139652607492186) (lf 2214830105) (lf 2214830105)) (lf 6644359235) (lf 6913024035) (lf 3408193))) (node (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3020251173) (lf 129207314784459) (lf 140203773485287)) (node (node (lf 46731190542357) (lf 12080021511) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524820) (lf 1794263) (lf 69827243663455)) (node (node (lf 120409073868947) (lf 116560312827956) (lf 120409073868947) (lf 120409073868947)) (lf 95509714816837451367415836) (lf 139103053766869) (lf 3326231)) (node (lf 11476983971) (lf 55530505183301) (lf 129757741613220) (lf 3408201))) (node (node (node (lf 1417373) (lf 3539325) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 15906480331) (lf 202317522370640)) (node (node (lf 1237015) (lf 1916935) (lf 1237015) (lf 1237015)) (lf 1405189058262892568) (lf 14832803989) (lf 140754602934462)) (node (node (lf 12684894365) (lf 136351925076026) (lf 12684894365) (lf 12684894365)) (lf 8523341883) (lf 8523604055) (lf 3457315)) (node (lf 15369347237) (lf 8412670172895966150788) (lf 130857387475110) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (lf 15637733513) (lf 127008023109831) (lf 1941613)) (node (node (lf 139273) (lf 12482723845) (lf 139273) (lf 139273)) (lf 12819226791) (lf 14027448519) (lf 140754200363192)) (node (node (lf 10330428900450345598996) (lf 14630469649) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 94905178124558541550600218) (lf 136903762043093) (lf 3547567)) (node (node (lf 14966595743) (lf 119861129461846) (lf 14966595743) (lf 14966595743)) (lf 4094107681) (lf 1144036915530023070) (lf 3522869))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 8560262142083443769540) (lf 1067481769849749676)) (node (node (lf 10134659219) (lf 16643981317) (lf 10134659219) (lf 10134659219)) (lf 29140480991253) (lf 5436448841) (lf 1711436586065690684)) (node (node (lf 50031738724379) (lf 109961363914776) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504365) (lf 1558312547386998810) (lf 3293455)) (node (node (lf 88521290514576) (lf 138553766936676) (lf 88521290514576) (lf 88521290514576)) (lf 13624713411) (lf 55531981545509) (lf 3547567))) (node (node (node (lf 237573) (lf 3187075) (lf 237573) (lf 237573)) (lf 7315267629) (lf 981897982156300482) (lf 140203773485231)) (node (node (lf 83418980732527781374738436) (lf 13422362631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819308711) (lf 1794195) (lf 1720444884832075870)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 139103053717661) (lf 3473689)) (node (lf 55528357404707) (lf 97926681079912863791333380) (lf 1612349146651181126) (lf 3162443))) (node (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (lf 3288719403) (lf 14832738501) (lf 202317387923504)) (node (node (lf 10256524826167014998022) (lf 16912449543) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1515673) (lf 1761367) (lf 17249059064)) (node (node (lf 14832607389) (lf 117661166649416) (lf 14832607389) (lf 14832607389)) (lf 69823216705567) (lf 52232909938767) (lf 3326245)) (node (lf 1368103) (lf 56629748359235) (lf 136904835915977) (lf 3539287)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (lf 1044936280432230564) (lf 1646665) (lf 8389501005)) (node (node (lf 1187977) (lf 14227767301) (lf 1187977) (lf 1187977)) (lf 401455) (lf 14966972619) (lf 1153058409375531192)) (node (node (lf 84122774184073) (lf 15435874321) (lf 84122774184073) (lf 84122774184073)) (lf 105016045559963) (lf 136903762043033) (lf 3227913)) (node (node (lf 12819095703) (lf 136353804124246) (lf 12819095703) (lf 12819095703)) (lf 1441185969645944864) (lf 23623090208) (lf 3440955))) (node (node (node (lf 1122439) (lf 3473779) (lf 1122439) (lf 1122439)) (lf 129204361715875) (lf 8560262142083443769480) (lf 8523735143)) (node (node (lf 1237139) (lf 17046683653) (lf 1237139) (lf 1237139)) (lf 11363464596172608782356) (lf 114912858317001) (lf 141304224522429)) (node (node (lf 10404368998033204142098) (lf 125354526933016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860061) (lf 122610379350171) (lf 3178773)) (node (node (lf 2885984291) (lf 138553901154406) (lf 2885984291) (lf 2885984291)) (lf 1663171) (lf 1603336999258325028) (lf 3195205))) (node (node (node (lf 630829) (lf 3309947) (lf 630829) (lf 630829)) (lf 90673421238059478307651620) (lf 5167996997) (lf 1144045712696983726)) (node (node (lf 99516339658901) (lf 14362001415) (lf 99516339658901) (lf 99516339658901)) (lf 12349390998) (lf 22817710100) (lf 1720444884026638398)) (node (node (lf 4093911069) (lf 139650057355316) (lf 4093911069) (lf 4093911069)) (lf 851282596235411612) (lf 1135028616763637916) (lf 3195163)) (node (lf 10773348923200854310916) (lf 125908377182403) (lf 1612349146650951718) (lf 3342667))) (node (node (node (lf 9961593105864873607174) (lf 57349) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 1695823) (lf 203417839222834)) (node (node (lf 10268893331) (lf 10200743953) (lf 10268893331) (lf 10268893331)) (lf 16711622837) (lf 188022797295638) (lf 3195139)) (node (node (lf 2214846487) (lf 15705112648) (lf 2214846487) (lf 2214846487)) (lf 17114325179) (lf 69825364451359) (lf 3162411)) (node (lf 15503515811) (lf 56630151012419) (lf 16712016101) (lf 3490139))))) (node (node (node (node (node (lf 548883) (lf 3473761) (lf 548883) (lf 548883)) (lf 127005338427555) (lf 118210990497987) (lf 131407546245291)) (node (node (lf 1433735) (lf 1187845) (lf 1433735) (lf 1433735)) (lf 91277957943850287122169894) (lf 5302214727) (lf 25233924152)) (node (node (lf 14429708439) (lf 12483436602) (lf 14429708439) (lf 14429708439)) (lf 34638710399003) (lf 14564384967) (lf 3293443)) (node (node (lf 6375596059) (lf 119860995244116) (lf 6375596059) (lf 6375596059)) (lf 1144019321196232862) (lf 140202699612367) (lf 3440941))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (lf 1400875) (lf 1477224663142154248) (lf 139104127639781)) (node (node (lf 1543675923) (lf 14630821978) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 8781650092566125297862) (lf 8523833403)) (node (node (lf 7969714099905612644488) (lf 16644186232) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366643761306) (lf 1117012018962530504) (lf 3260685)) (node (node (lf 2214846489) (lf 15705260122) (lf 2214846489) (lf 2214846489)) (lf 5033730115) (lf 6778806339) (lf 3309887))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053944579064430763) (lf 120410416455883) (lf 69826438291535)) (node (node (lf 46731190509587) (lf 1187975) (lf 46731190509587) (lf 46731190509587)) (lf 101716973625493) (lf 1794261) (lf 139104060407996)) (node (node (lf 102815008776339) (lf 139648178307096) (lf 102815008776339) (lf 102815008776339)) (lf 8389107741) (lf 14967070875) (lf 3211543)) (node (node (lf 87650737709102135901454371) (lf 138555109113976) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55530505150531) (lf 129757943210180) (lf 3227975))) (node (node (node (lf 1286277) (lf 3441021) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 14027432139) (lf 7449976881)) (node (node (lf 7822122132367603810436) (lf 15301927012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8120639541) (lf 14564368581) (lf 140203773386943)) (node (node (lf 12684861595) (lf 125356808634426) (lf 12684861595) (lf 12684861595)) (lf 1564735) (lf 8523604059) (lf 3522847)) (node (lf 125905692565667) (lf 7822338331541218279556) (lf 130857454854310) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (lf 11208532105) (lf 127008023060679) (lf 130857723322538)) (node (node (lf 1695919) (lf 10201636888) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 7449731143) (lf 141303956054201)) (node (node (lf 13745439023113) (lf 14228267092) (lf 13745439023113) (lf 13745439023113)) (lf 94902964506261946789871642) (lf 122609976533143) (lf 3449251)) (node (node (lf 86441664369572614550798358) (lf 136353669906516) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228325409) (lf 1144036915530088654) (lf 3424565))) (node (node (node (lf 1351813) (lf 3441009) (lf 1351813) (lf 1351813)) (lf 1342104577880981547) (lf 128107132035269) (lf 139104127639725)) (node (node (lf 3422740499) (lf 15436128358) (lf 3422740499) (lf 3422740499)) (lf 31339638579221) (lf 5436465225) (lf 208915598884972)) (node (node (lf 7969822190145161560200) (lf 17046839422) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094124077) (lf 1558312547588464714) (lf 3211535)) (node (node (lf 2214830105) (lf 126459138850916) (lf 2214830105) (lf 2214830105)) (lf 6644392003) (lf 1876069) (lf 3440961))) (node (node (node (lf 237585) (lf 3506553) (lf 237585) (lf 237585)) (lf 7315234859) (lf 129206509461699) (lf 131407411994831)) (node (node (lf 46732801155093) (lf 12080701492) (lf 46732801155093) (lf 46732801155093)) (lf 101167217803412) (lf 1761475) (lf 69827243663423)) (node (node (lf 837756402579759250) (lf 117659824472116) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665325) (lf 139103053766861) (lf 3375385)) (node (lf 93469629776035) (lf 55531042054213) (lf 1062977070777794724) (lf 3424585))) (node (node (node (lf 1679517) (lf 3359103) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 14027432133) (lf 202317522370608)) (node (node (lf 47830433718291) (lf 1917063) (lf 47830433718291) (lf 47830433718291)) (lf 1515701) (lf 121510599237781) (lf 140203706269886)) (node (node (lf 14832378013) (lf 138550948364346) (lf 14832378013) (lf 14832378013)) (lf 8523341871) (lf 6376054815) (lf 3178789)) (node (lf 15369412773) (lf 8412670172896167501956) (lf 136904835916005) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (lf 15637880997) (lf 7896134315035445444742) (lf 8389501029)) (node (node (lf 270353) (lf 12483338298) (lf 270353) (lf 270353)) (lf 16040452263) (lf 14966989007) (lf 140754200232120)) (node (node (lf 10330428896601853558792) (lf 14630920282) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 94905178115550791936065562) (lf 119311441764505) (lf 3383707)) (node (node (lf 10671579287) (lf 125358687682646) (lf 10671579287) (lf 10671579287)) (lf 3825606689) (lf 1144036915261587614) (lf 3178809))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 7969930299079227113608) (lf 1135037413930401964)) (node (node (lf 10403094675) (lf 16644087928) (lf 10403094675) (lf 10403094675)) (lf 31339638464533) (lf 5436448841) (lf 208915598770236)) (node (node (lf 50031738740763) (lf 116558433779736) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504349) (lf 12765696389844702937114) (lf 3326223)) (node (node (lf 88521290481808) (lf 139653278580836) (lf 88521290481808) (lf 88521290481808)) (lf 1614019) (lf 59930162274341) (lf 3424579))) (node (node (node (lf 368645) (lf 3195259) (lf 368645) (lf 368645)) (lf 4094009381) (lf 1053955576194228418) (lf 140203773452495)) (node (node (lf 99516071190675) (lf 13422878792) (lf 99516071190675) (lf 99516071190675)) (lf 12819161239) (lf 981902380739608722) (lf 1720444884832075838)) (node (node (lf 1946378261) (lf 15704948788) (lf 1946378261) (lf 1946378261)) (lf 139100906021021) (lf 1135028616763703500) (lf 3490073)) (node (lf 55528894275619) (lf 117111478853827) (lf 1612349146651181094) (lf 3195211))) (node (node (node (lf 385041) (lf 3473791) (lf 385041) (lf 385041)) (lf 3288719399) (lf 15906480325) (lf 1007715)) (node (node (lf 84023517438318590189256710) (lf 16912539772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 2039993) (lf 52232641372183) (lf 17249042680)) (node (node (lf 8117414157133615939732) (lf 119860189937736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11732696719070832476190) (lf 69825364451415) (lf 3162407)) (node (lf 56628003266595) (lf 47834058006599) (lf 16712016103) (lf 3359067)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881714614408) (lf 44535120453701) (lf 8389500973)) (node (node (lf 1319057) (lf 14228168788) (lf 1319057) (lf 1319057)) (lf 401453) (lf 16040714443) (lf 8523849851)) (node (node (lf 119307817394327) (lf 15436226662) (lf 119307817394327) (lf 119307817394327)) (lf 103916399583387) (lf 136903762026697) (lf 3326217)) (node (node (lf 14966579351) (lf 138552827412566) (lf 14966579351) (lf 14966579351)) (lf 1441185969377509408) (lf 193520355377184) (lf 3522875))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 8560262142083443753096) (lf 7449927759)) (node (node (lf 1269907) (lf 17046741118) (lf 1269907) (lf 1269907)) (lf 11363446580124630417428) (lf 114912791199888) (lf 139104127525053)) (node (node (lf 102815008792731) (lf 126454038577176) (lf 102815008792731) (lf 102815008792731)) (lf 4094074925) (lf 14832853195) (lf 3195157)) (node (node (lf 3422855203) (lf 139653412798566) (lf 3422855203) (lf 3422855203)) (lf 1613893) (lf 1603340847750348836) (lf 3227973))) (node (node (node (lf 9887797121271134814212) (lf 3342715) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 7315497035) (lf 1076488969238724782)) (node (node (lf 117108525703317) (lf 14362402902) (lf 117108525703317) (lf 117108525703317)) (lf 104465954029718) (lf 186922681532436) (lf 14093884496544365527102)) (node (node (lf 4093878293) (lf 109963645616186) (lf 4093878293) (lf 4093878293)) (lf 1135011022429913260) (lf 1135028616360984732) (lf 3244315)) (node (lf 11611185315) (lf 117111747322053) (lf 131407277777095) (lf 3375445))) (node (node (node (lf 1302673) (lf 1105925) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 5436465227) (lf 2039929)) (node (node (lf 10671562903) (lf 10201735192) (lf 10671562903) (lf 10671562903)) (lf 136901614280857) (lf 188022327394326) (lf 3219847)) (node (node (lf 4228128799) (lf 136352864600136) (lf 4228128799) (lf 4228128799)) (lf 140200551866543) (lf 69825364418639) (lf 3195179)) (node (lf 1433767) (lf 56630687883331) (lf 15638241481) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p2467308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15607680250046060c0d983070dfe015427788b480ab296c3ad86fb0f4201541728b07112228cc553820303ea22b411888bd06fa1bc452e423186ce1a9c118863d0ada1b7202ac1310cf2015c02a8027004a008c08d87510ea61c34387878d0f5e0afc4488aa706ce0e6c195830b112a0d34506869f11791bfe0c1830714b61d7437f8747000221f407d4aa994f628aa52fc5710db90c1e0d9830715f222d24ebc029004e297a442c3e30b8d13be1758ad0860f06cc07684ef06ce2a9c18388908f07275c3c7430786ce04c41728aef06560c1c55e44ef955206cc0c180ed09de1e0c45e8885160f0b8c014802305ca224451982030d2a22b4300889914932c1c1fd8a4910452216277888710fe008437888b905ca22445198aa7040607ec0ff838506fa22b4048889508fa0ccc44287170fd6206c5838a6f15d2227428f889907f613e44fc856311492ba65748a92962b275c3f1488580aa2214000887d0f5620041ce829d00fa1cbc37f875d027a2c4e2b1859c8f0706cc3c18aa8962318f4587c5a50ba92c1e0fa82030c0217f4456889911520fec55fc5a50bb528f628f8a3c8f071e0c5844a57952622723c1c86f0e2e20042b6859c8e0b169431e85d6846321bc38b87ab00aa2214000887d112a04ec52b875d0ec211f437f87050e5e1e0c03e864904620a741ce439387f613e2118c8770e221e2402b8003072608c414344ef82160094011811b0e9e1d4c3aa87170e1e1c4443787af0fa22afc556889115de2c1c27788bc961b080c2f34aad8052008c51982f30d2a1804556889889df13d4098832b141a2254199832d117222441798ae10d8a1a5416684ef0c0214a2583c023004a046c3a7871710de1d4c38787af160e0e7a585c8bd161315b436c4abf82620e6c1cf8b07117a1bc445c8abf06660df444a4b0780aa2214000887d0db21b5c2bf857704f62aea554c1b315522be61758af8960b1b5c581c86f16031c5c422868095ff162c57ec6570dd12bee20785e495f300940118ad095ef080c5404aa980aa060c000887d01f61d1c37f875d027606cc07688b515520d9c1838aa711220b945774af58daa2bce534880095df009c012802302360b0c573cad70ea12aa645a80550306000443e80fb0e8e1bfc3ae813d027622840d98aa915ce2bba578c29501212bbe014802505ca224457085150a32227444c84e309762bb63f185a315d71c3c4024ae78052009457388bd0de222e42628333113a138c574c7e70d661c4c4354ae780520094262889d0ace1b6427189ff93fe21ba554c029004a008c08d87510ea61c34387878d0fc21ebc4028a5111222b9c570851515512b9e1cd833311721bc445e8ae58ace1672571c3f10ba92b86179869695bf2b5c3d64add8eae2b6e389884f0d092b662b885a1090b121436a4ad790ca1e3256aca6b0da92b4e432881095a31a1408d8acf909e2b36405875694db1a0c31e8a6c95971a0c564c70f10912b1e42a875a958b212442587ae958718045374ac18db2124436b4abf86560ccc55ec32511292aee03e813d0e5e2ae642c875c94b701540008a5a956f185c5144ab589f2123c36a4ab38c861b52558c6a30d3e22541be88bc955f0d4c1924aad884a0fec10188ac9557284c2eb4aa989be2272553c2f305b52a9619986b2954718cc0394aa18d0e2a7e3598a9d908e2a6e432886295330bdc54a4a978a2a1a5a54ac20305b92a4e014802509bd2a4628c8692951f159c36c4a8d946e0aea545c32d06212a2638a8794950f1f843868a85908e1a12535ca6b0d092a0e343884710ca1e3415f4a8185de0b7253fc7130fcd29f625d84290f9a1c3440885bc94f7137c53cc81510661f9253bc2bf0fce202c3c94a758f9a29ce43287e094e318f421486d714d21f2a537c2fd0d3129b636b8a6b908a29a6438886e94cf1754532ca2f1089298e424884b105d28d651a813c94c30fe42ea4a5f8b4a16f252ec8950d4622e23bcc8430ef1296e09d86a90279296638b879894af221c43f837b06f2024252ac71714a721143434a518546293e0138025057d29361f1843e949717bc3494a49884a1f4e38987d2948f189c3614a458a3e1a4a521c40109f212442ea4a418fde212c43a4a3f881e17a23e3c8430f8d28f644c8a3b87f6109251cc575080213e251bc687142b28543c64a358ec21c143c1822c94670bcc16e4a3185460ce415d4a2f90e2206a516c47500e528ae1e785bc945316942dd4a1988d62862513c5cb0b9211dc1f34a1f8946287a512c65909460242511c2410c2528860fe85f70bd1287e14c8090943b07d40e74a1b85c20b6417c8108943311b43604a17902228564328846942720cc4104a1181821372507c3810b1a1bba506c37d0649282e1e485b894131c4440a4a07879e136a502c9ff0fd5280e1be86ee9403032426e49ff8e2e1f7a4fec5fd0b8d27ee38b87eb09f1279e00581d913cd27e626a84d3003d27de2a7807293eb0d5c4f149f38c1e184c137846d00e527c61be832293df1cbc4f6c05f0dfe1c8a4f5c6f9001527a600589e780be1be442a872093cb206c2ea49e38c5e18b403949e18c2e277e1a186b093bb002c03e86fd10b21cba4edc72f00f9276635789d78e1e219a4eac67d0d0620dc438884493a70ed430649d1899e134400f49cf840617a24e6c4c90996038400f81e1059d) (ReplayFast.packedGroup 6 0x2d3612b825107412d2e5a5890b079e243c28a891313cb0fec25d866d105621c44f24b4b814202743008b4985ee08925a3c2fd04492d1606582bc9687033c26f4b418366168259fc63b167b07d42eb4b3b85ce0a8c19682ba96731c8402f49d993b2212259bc52511fe2cd606784dc94f70f3c2dc49eb94f616e237dc6fb13d52cce34080cf1663213c597ca7f09b92cb606782bc965310e44854b27879e16e4591ca7909b52c7e1de8ae90a7e1b0236dc36d0db52c6642a87d486c30ed423483ec86bf0d84036835e9617080c1114ae994321152541c47507cd29f623a83ec94e3268428a899293ef15444fb4a5d881a179252dc2e70d0928ee50b8680939b07ec16e4231800208c444e8a930fc21c343f3c8470d011f4658186d88f2f2b24340478d90661f42118c00104621e3417388908f1b0b8c02a888d10fe00844e642318002009c012823111221e3433c8a828f1b00043f38797000208c444880ed098a22843428845108e1c5c386886f0f1a294444a82db06ce0df4585479780aa0bd444647118c2a171a387c20905b908c638782310002015444687970d0a211c426870d0e221f843e88a93113a148444c8a3b115a295e0768a94947700a40118a3a8f2f015444688a10a2e22743cb800093ff1e84423487d94e6211a387c2310002015444680ed05b60d9c342884710921c3438787e10f5e2a4c44e80e102520b340d2832b07351f9e44e8797950e2a4a3aec26b00e508c602a82f11119000645a80010cee00a40138023046217f430088a914fa22623abc7cd085113de17c8696871b0bfc34b42ed85fe1a52118c231116a1a64014802500aa223445a8523113a137c3f0870d0f9a147445085251132008c5918a7084632c7c45a4001916a08c40008055111a0bb458c43079642176a176c02900461d72000c231116a000417685fd0bee180445488ad1132275c40888130e1a1c3c416886713c222e437888bd0c7a12ec339838d0ead0bb61718055111a0bb445086990a461494183889d11321f84386880309ee22e437888bd097627fc2b6838f0b4113de1a18ae8884729a443042ed80aa223407cc51d0d3100064488231116a0004171842301da13da000c23100aa000443e80f90e8a1bec3cb82ec8847015444686990a3a108c4504231916a08c402a888d05f200a401186970ebb149418388990fc21c343e68a5a860f148c52b4231916a2974183889100aa22340138025164e148c292889d11322a4c3ae82310fce1c3445c871310061bc43c988bd058612ec4ff856d07161682593cb1f060e224434c8b270de22ca445e4b2b8e2e21bc5844b2981da0b6c1b3875694bb22d402a888d1142147458f8a5c964f08c445c4a5d898a22743ae870d0f9a00a401186990c0229723aec029004a1d72118c34304612c860fa82dc8463009c0128230963f015417c888c963b0d0c3594b078ada2c24577ca4109f12b4642587ee9563281427c4aad90e21faa538c5230a4a227444c8a93149312ec3f18aeb0b350c1e1838055111a0bfc0768a490d2e148c44e8a930fca1c445564a49860e03b421184f78d162922211c055111a0bfc01480230d32148c292889d11322a4c25d87e10e1a1f34401842309ee166a4ffc523113a2a4c4ff8b08860f228402a888d05fe147434c8697060e22f437884c51172227454987e30e1e219c35786170bfa22a2183c8a100aa223417f851d0d3203b443f8021154e28cc1b38601113229c4183475b945e203a3abc5fd0bee22a445689d70c7a205436b871110ed1cde1fd85d480ab015445a82eb004a008c342884f0e261d5c37f448589061212385c07d0e161cda02ac0ed0eb60154558889105ca2ac44488679004e00940118aee95632ac4583802500462b44556c7d115592ac633c8027004a008c558889105ca2bbe15f8b1d0f192ac643f8021154e28cc1798ab111721bc445e86a70d4a2254452835305961e660e489f88eab0e7c33485a080ab1d6c02a80ed0eaa2c1c3cc8b1e947b12ec2d0479995de2a9c51981f5040622b41b3879911721bc445e8b0914e221bc44c87170a3e1f7c52b479986ce28f444a833315d2227428f889907f62c8438b879910360c4c33d85da964300a401187cb084928f61b3802900460df445e8b0910de1c5c3e587df152628f444e4aef95de2c7e172889095df0b8c34c8a49946600a40118ac30bee226452488ac8eab03b43ad8055163e06cc01480250046046c3a787510eaa1c5c38687110fee1f843e88aad11222bbc590832b11721b14271889d0a9a2294592c5630a652c8e27b842496430d0c5774b1f963e1a3c0d98023004a046c3a9870f0f5e1d3c38b886f05b60d9c1cd8b09117a1bc41be88b90666225258fc1b30046009408d87530e1e1ebc3a7871710de2c7c4488aef068622e437888bd0ada1b641b382f705b52c7e5538a3305e60d9c34c839b065608441654b1d8e1a1d4437f4b1b915a27464eb88a88eb7228407689d10eb52c661718696962f0d9c5534aed95da138a57cc7e110ca200a538c029004612ec53849d190fe00841728891146607ec4e84ad18e221d5437f4abd86ce0b6a52ec89914b712ec214475b8eb622740148025004606cc08d87510f431c343aec7e109c51d6e26288a08dff06cc08d44ef86a61b1a185c6470da90c1e456820913a108c616187830d65)) (q (ReplayFast.packedGroup 6 0x2ca2641c2410c221afc1934799924632042728c771116231c641892b0a9a189c48785c70b920efc26d87df10e21fac647864d125e15b427c83f10f3217a2647c7990bcd320e272806100ca1ab46414a4d8a3e2932646c617079e1abc645cb1509b5322642587e2990f19dc3574c819902321603284e500c2320e263855e990317d448585ef1236248c63b84e50a7a153448783cf09b61f84432880318fa31fe3788c7098fb24bc2b68bc298f729e42dc48139096204a3a9c84b0ea52ffe34f861716222ffc35747cf90961f3a63cc15d0b3931de2728c75899a244a639c669073d31c632686e8984f169430b8a7a97d3185431d860e90130f3c27144e580c201942ac84e5122e028c04f809d1012249c26289130ac62f3c3408c271216211447f88710fd613e427e83f101da2fa2637c3fb18db13e42ea8c1594261fc21ebc0a3013a231c041843d087e0f5c20d4a5594aa206a404c80909ca2ec25eac2e3073606cc18088fe97630bdc34b4809988e2ec448b86f1125e159c35e84e510122f5443a884b0fde2f0c4858c5b18d92f5648b86a5182a2c22404c5670d4a200c404886510161fe443c8533161204c45ea4c6d81460274635c601087931a62fb869898cf185c4ec412781da049c47f4c658bee07f42f34c6395962a92630c2ef0449317e2f785e698bb212c3f784f8949b17ec5264bd586ce0db45ea4c1586ce0db460a8906949b028c04e8a4c98b70fc427c4c59906620c262bc3fb18ab12ec2104c53877a115258fc06300c2020c37886c30dda2b841ae831b163e1842628c08101061ae43138a4b0cbd313e1df8c4d8d0221f643e84da9897158c41a4c49981213e2623c4c512252fce2b386a517e531160f785f30b95310e1df84da98830db436b4c3f8dd218ec60b891f187b0fec5874c3b8c7a0fec57786d49873006400e84d6986f14f4374808100c6020c06080cf12060bcc16682cf0d2a1afc0f485ef163e090c308865e986b17cc2e347318e6201f24ecc9d90d0130ce1fd84fe94cf299c3404c31953a1a02617c0ed02491f5642a87d508851396030806509ca1562616c80517852bae5758bc28e9701f439988270e9603d2615c4bb185306cc2d14c279092212c4028c258ac62e7a611c59d16120e3c3444c2195e6167260fc2e90d09305e326892295d72bac3444c138d02249a603c5a3180b202c4044be78ac62eaa5cec43712152e3654e86b68e1b185c2dc455d898e157229ec07f118e15845ce8be7180a2e34493853d05e6306460386e5154e305c084880301b61c3416688631825301e29e8b8d124e2e742728ae08a7b3014603806500c601841b28c1f120e283429e855c983f301c4958b8d124e2e742b08aa510c61c34401859b0b3a12ec0d9890b11fe147c60ec2f91837180434c4c19813e027417f852317f9305e04f809d0b36167425d81b3121623fc28f82ff17f9304e1958b9d180e24ac60886b297d32fa40934b8d9826218c3868847171a296c4814b8d9826218c386884717ce2e742b08bcf17561a1448588ff0a422e325d8c06500c215725c6c2eb176223fc07e80e11719304e603892b180a2e740418065154a241c60986af0d6618541958923098e305c30684c908a9305e3738c1597260c92609cc0712562e74608c6a1098e245a552c6a31549303e3518b1c981b03b427e4c0b86fa1baa604caad1001301e5f38b9d010601fc2a68590980b2f9c041807f0b2d300e31e86d498031a0c30b89d897ff28bc430482b90e220aa5fec0e1025d2fee21186b297f3108c36a4bf793b21a0a565cacb10cd2fd631e8bf396061b525f8c59d0d662fbe54d880297db027c04e810117d70be40964be989e210da5f3c4c517392f96098853297c71bc45704be186562f7e30a86c28e271c4c4044bdd8c761baa1c5c38b0b392f6e266855897b314741c64bd78daa1b74353836717ab0c944834bd38bde198a5e8c6150b712f3e5e18bcd95d61a025e5c0a3013a103c2fa851908792f2628c8698978f0bfc5cf88fe978b033c15f4bc38976166a5e0c875177f212c40f4bbd819e2a1a5ddc63b0c1a248a5dcc2eb0d0920d61fd8717897613e43f587171002166a389cb5b0e2620d25dbc7ed10ca20e25dac3fb079e2ece27c8a05940a136a5d8c09f013a0b8c175812d11fd2ebe1718bad81822a1a5d5c2eb175306cc342859d15d72bac4244ba786561aca558cab109b92e963f58717100216725d1c0cf09ba1f843868ba190062e7e0d9859c971b027c04e807f118e2e340844b9d80ca018429c855897372ab44224a87950e13725ccc0c1019e2e5e1668902972b1a1c4934b9380fe018405f8150972301fc46380bd02112e3e27e8adb95b61fca5c6c2f1025d2e2e030888b017203aa5c4c37d06b92e1e58f860c970b136c1e7890b166e0bf44814b8381da2a9a5c0c0a1013a0bdc5854b7f89aa053a5bec3f108712dee2b08b798c761ba25bbc2f705b92dd617e869496e728ec2dd4b71814202741718b0a96df285c2dd4b6d841217b25b5c2090bd12da60d98a3c96cf0db43d9c1b307351c5638a87b296cb15b436a4b6389ba2c5435a4b61836604525afc2f305952d7625d866c96b712ec33a4b49814202745a44b5987f6176a5abc5d7123d2d561e685b896a7146428a890b079e243a5a8c36705c11bf642c86fc969f06c44f7c9ef00f9) (q (ReplayFast.packedGroup 6 0x3316065834b05791ca602f87ff0e51330e2bb84f8998318542e64831906220cc4034cbf8d3e1ac265ec5a5131132ee38d86fd8dfa002a3dfc8430f7d32ae0e88caa8f7b21643de469b8c02149434d4cb9839607ca65bc04b024932d60e683229967012c292812c99631a84357486390ca218c3584caf8a4a1a62656c64d0ddd1fae3f58680995718542e74ca98c02146434d4ca784820c8a652c3d90b8d328e14d8ca183ea086a64fca650d01327630b8c98905719b440dc82b1035326e3008bc88fd7211443887eb09f9326633786b1192f2a6c4164c9587c2171a642c3290646059c4f947c390aa1f0a63fc98b0c9a263263ec20305b131e610482e098d701bc036863498a31a045cd85009893219c4028c790d6530fe2c086d8986f0dec50f4a8d8cf22a325f1c5550aa601ca5eac48109f12ede037807106b92e660c982da972f06841c34b858d0629942ed4b4b859e0b2c0b880e6966f0ccc4b54a27944e00c42e54b278b4a2c9a41cc8390cf92ca60f185c895e301045784b1f85ee1a52580c3830dd5286e1c286ec93f30e142c686ec9093033c3cac2bd0f2a1ed43f484dc904323cc048481f8a960ef422b48118b4a26e2396c8550e591f861da84568f3326a428f89768eb717543ad85b88e5f19f45db84f88e431bdc374453d92361c8448f8c7709ca15344878127124e1a046268845077e0f3c43887eb0e5e15b429e892e8e5f242c48f80a3013a13e41f885f9087114f6272853d1246193437486b90a7e1832390cc7709ca153448784f5024e249c48d88c3012616943cc852b02161c843408847109a2114432883310e21f8441087eb09ba175452185db09fe13e414180a70ade1d2a390c127124e1c84391cb010fd51c8663b812709ca153427a890f0a7a249c3cc852b123631341e8809d0d02211c43287e109ba286c49780c11092212c3d7884d1066208441888110802169446180a10126221c40f84fd0ade1c8c2eb81f50e5e0bd410d81d10b76186c02f872110aa1cb403e829d0ce616640fa85a51186028404e8093110e086c0e885bb0c3619ac02f872110aa1cb403e8281073e0e74173832b172d1cbe0fa80a1013a222c46380d112060bec10d81e113f11c8e06086811092212c40287af109a20cc418884710ca20444618093110e18ec320807d0e5e21643918b1f0b4619943348a2903a22ca402f815f01a20e8448182e3059d2ca612b839d06ce1bba58fc093110e16640d8805f14eb186c14f8674903f030404f809d103d286e060809f013a15b427e881f81da0bd4092481585460aea3f7c4db14f216f23ccc91b121e174427a80a3013a231c0418c4d077e0f3c485843709a6106a2a1c37d05c1049e3cc891f0fde246c2d2854318ee1394642854d0a7a0204445808300ca049c4818be3125e198c2b6863d18da2e741f6892313a61ae4570412792361694487809f013a222c0328815125e1bc463f881f173a175440e882110ca20cc3f087f109ba13fc06080cf024d207e26983ec902b1694051809d0ada18f45da890b18da0fc463547ef8a8631dc3cc891f09ea028c04e88c70106286c48583fb0fde24bc63e856d18911fbe2a18c850f3214f404080831926197c6288b1e8fc70f3c3d5c42114ea136a2a1cc850a861bc4272853d0dda0d9c3cc891f0a9a243c49187e3103a206c40f886510e2212c40887e10f562f5448d85a509b60f3c4858b3712062ca419586c30c2a2e142dd81d105951f8e64285430de214f437683670f32247c63f8c7712461fbc3f087e30fca219442588330f5a2f5440a891b0b4a30fc4858b2906561b0c30a85bb0b7207445a547ef89ca32142a186f10a7a1bb41b38799123e31fc63b854d121e248c5cc884b0fdd2f5e0e88a2897331bc4051809d0f5e2f5448d85a50baa136c26e83f107f60efc4858525087223fc3488b2906562e625eac7af0de2189c361832b17aa2e1e2fe86948fdf1394642854d121e136c1df8c850a7a31dc3cc891f1246150c3788c7f0fde242c29288ff014602745c383f10c0210e25e3c61b0b752e1e29e84e50f32247c64286f118fe1bb42a6890f0baa169426e891b06fa30da3f7c7ef0de21bb4031806107f630fc27f85dd123603b40fa86270d860df4519835c96532f54437c6010d29150e63b8799190a13942a6890f12460204445808300ca24bc331856d170e1af435c868b0a8621d44378b29109621c41df89d307ce1f8c3f7880109c6149427e859d021a23fa2a1c799123e18f42728c770ada2f5c2a1860c970f31dc64284e50a9a243c5e38903170e21d4437884b10e21f8c4008b3718fa242a5c3c799190a248c04180810cc62e1c4978799123e18f42728c8518ee15b435f854117ad2f1e63b8799123e3214272854d121e24bc2b6863d178e1b5436e86a706ce241c1a9854106492f1e04f809d10ea21bc42588710fc61fbc40084dd09fa16745e380c1021a03b409288fe99271bc43744b658d3e2d92648c69f0d5d2e76051809d07e20fec5ce4c8f8b4a1c32597c0cf165e21aa640c36705bd31fe31d863d0dd224ba50dc5fb087e10f41ec841a8f33248c29e8c8518fe248c2728c851116231c4fc853f0a82320c48387990a9a019426983ed09aa31dc64084f500fe24bc2b686a716521b641b3820914352ca6051809d10ea21bc42588710fde200427c8bc307e2) (ReplayFast.packedGroup 6 0x2f8c3604d6d897625f26b5c6330d8609ac13085cd0c1e18441ee849f15d135a665c8d2b90ea21e46448ad11a561d9a6b3caf909b53596602859a95eb18f457a8bc29ac70efc0e885ca9ac3189c36086c30b8e11d46afc1750ab1357617c85289ab7290436a4d59961233a46abc71510f5355661d89809aa726fc41a89829aa32ab44008bc29a9f2e7c4984d4d8bde17ec4bd4d4b8fee352643986d49a8f128c20b4d458bde17923f3c7f70fcd350e1ba837313dd2cae59588449a8304342ce445b88b6110a69fc52309ed34f607682da9a7704e44f44d398dfa1d1c07a4d378e821c9269ac4bb084d34ce2fa86929a63026c04b85a08fb71d843ed84429a5f265c2b189a29a5b0a643298385122f245c00b8013002a1ffa695cc0509f234442cd4d298eca211452d4d2787aa002c3e04d2587aa348e3ea87ba9a230eb424084dd09b6032420f84611a2131fe2d28c7e9a4319344d34d1f85461fda68ec4f909fa34540c187f702760a9468dc7010ebd346617c86949a2f1f642214d158b4a16a46854d138d4e1aa44d64d1187aa1eec3e186fb0b5a1012687c7490e6134363fb88729a1316a42d385a50076136c26e83cf01923422685c03b090e34262028d0780161f22682c3d109b5340e22187010fb134063fb85a5133133fe2b1896299fb25442b1894e99f7261c2b1898499f3266c326899899ef2ae44ed4cf593b61cfc0694cf38fae110a65cc36d0db123ee35386a512c923ce47988f78ace15b44ca48f39342158c4d648ef8b16163400b4497892e128421e48eb84823212473c4b9096627ba471c19b02a1237e1f285cc91b70a4c14b81ce840f081c2f648d7811e127430988570485234e351896a919f1a844d348cb894a198c463c08b0b2d164e017802d059d163e2c9808d0b1d2316351869f12e122ee0cf8108914f185c4d8488b90fe1aba441c10505b521fe35086a312c921c602180410bd9219630688570c71217e42081cd05b1217617c893090b717d434c48598bf61a6242bc60d04c6184a42ac9d307ca1154306401f9146007a425c89f1095210e45d8842908322dc420483f917e20fa41ec8b3107920ee44d883a9073224c41c4837911e20da419c8af1065209e45588269017225c40547ff914e1ffa048c88b01211ff644587fc8ff322243fc403d805600f2019c88100651ea601087a890a700bc65c404d80560132023c095008d012604a8048808f00d40234049806a0122048c8830121005e00b8090802b005404840138026024200fc8df003d212e46d801e908723dc00f484191e6007a41fc8fb003d20f6477801e9077235c00f4839919e007a41bc8cb003d20ce475801e904f239c00f480b91a6007a3ffc8e3003d1ff6463801e8ff3231400f4087810e007a042c085003d010e021801e8083010400f403d807a007a019c033003d1ea643f801e8113022400f403f807e007a02fc7a900bd002e3d4800a8eeb1ea43ba474d8f521d3238fc7a90e3d01f63ff807c8e0f1ffc3834727904e1c9a384c8270e111c0e41387028fb7209c3ed470190861c023b9c8430ee51d2642187488e83210c3a0471d90861c723c4c8590f111f5e42c87d68eff21643bf477190b21dc239fc8590e7d1e1e42a87868efb21543be477790aa1dda3a2c8550e891d9e42587668763212c1d847f790ca20e239cc8650e711fce43287f88f3721943cd476590e21d9239ac8710e691ed643887f6831f1ed40c740b38f6a02ca3cfc7b50f3d1d663da87588e77202c39d472b90161caa3dcc80b0ff91ede40587f2850f20cc14341c79066071a355c85b0d551e2642b86aa8f0f214c355476d90be1aaa3b5c85d0d5519f6420867c8ed320fc33e4767907619f23b2c8370cf91d8e41e867c87631edc1d8473b8f720ec2143c789050d09763c3825c838f1db40e347398ed6071a39ac769038d063e3b3818e8e671d940c741618ec60582059c73b01651cae39c80b280fb1cd403e47278e6601f202fc72b00bd1c96392805e8e131c9c02f400b8e12002a383c70700151c0e381800a8e031c04005475b8b4a1d6a37cc0270df12e162d28b848db71a9c36d469b86021a6a61bc043186d32ce1808cb2944b010c51240f7806e03da06ac02501a9076e01381da83bb009c0ee40fb806e03ea07ac03701e907e601c81f8880700ec2014405807610121eac02907a90f4e01483d2808f008c023404980460122069c02501a533c634f89de99df1a7c36b4ced8bf62f2265cc25f19712fb628e8bec950700c45414b818bee2e0253ec03114f9130605184c08837010c20d44178086105a20cc04308310fae01883ea8987028c26144bf814612fa072c02d01c903a601680e881cf00b407340eb805a03aa0dbc09f036d013601e804c943f010c50f4109807e04221f3c03107cd0a8605082a0836b027c0da43ed80620fb21f4c03107d10fbe01883ee83e700bc0f947e188d21f821b0c03106c133ae2fe86988df316942d585ad0016077437c88550edd33a60d982e50735339e0ba855f19cb01c41b24ce388a21842670c4150bd9337e228860c99bb1144327860c99b71144253486390c61a1266cc04b025d335e5358b648f1f212c3c74cd587c2173a431c863108d334e0cd832499a3278c3614ccf84720c8a396c72d00f9333613182449997096415d4cc986961aca663c5730db1)))) (q (q (ReplayFast.packedGroup 6 0x8fc1bf83289df309141934d8d86823632562c685158a0e6a77bc57f07ee13e25cdcb9b072521261a188489cdf185c35b455d80ce01ac2ae8e6e9deb02a409d4e438692390a779c4b713dd3bc65cd84fe9ddf159c35286d90a660d9c09883248f471c243d14e4d8d463932776c5610ddd364e1b58d929d9703b40808eca9dd71a9c1ba8cc69dd30ba47364a5f8c86297a0aec39f02ba0e62773c46109b53b96771839b02b61372771c15f09b93b864278c05109a316433983910b453b7e32185710da93b762b18bc29db719640484eb18672218a018c031005e3ac276cc1d9067e0aea76bc23f0c1d31063538c409dab2a6c3578ed394e61fdc2d884da9da31a7c58e4b6f96de1a0a767c0ed1d9b06940924ecb89fa228a764c1b307361ebc5648bb89d8f169c2d486fa9d8b01a4015802f0442089414482a099331a7c31e8c989d872a6c760c3430d6d370e016802b1b853afe17288369d7b04bc095819103693aee048865511653ae64358c0518513ade2b086ec9d6b28040ec81d701a23ace1e883c913d13ac630a86170b9a22aa757c76510c13ab60da81249d57188c1a286b69d5318ac31480729d4f03841664ea586560b42751c4ff182b30542ed4ea187fe10044ee4e9f86b20d6c0394a2d8d861b041ac835b14591d7636186c10b9205d43ae4e9d8766106a74dc32504c20ca274cc66d14c7298c3414e97864a0c9c1488ccc9d2b07bc2e44e9395a620b2748c8130f1e3a3e2dd8e8d8cf60aea745c2f314660b6405a837b02113a2622e83d29ca7394c2dc4e8583de18ac31482cb059e05c40394e838b520a943b349e783ae279a740c3490c461ac25ffc5a9054a1fda40dcbff0d3e185c740881a9cff0bcc16c4e7d807639f240dc69f0c7a39fc36a848d1d0600ec36b881b031a169430b8e250e161f247428e878b72282443486ae9d0b12341d2856d080539fe34f86171cfe21ca741c63d0c2e2d7434f86171d0320b473fca9b0d5d39f64f68e78903718f430b828104f21c1440d866e9cf7162c32b86ee9cf312340c689da9cef080c17b8220998b332433c8cc49ceb030c15382bc9ce7005400b803e9ce315ec1854e6f805a00c42794e6d819e307c50aca15057939ae61886b09cd31d643fa4e678b561d9a732c6170cd9398e43087b50a5d1e7e3cf886c9cc304e409a80d49cbf29fc3b44e5d853a0e62596c2e51659396e137835c9cb30ee424d84169caf1b5472ac63d1371366e1888d9b0d05394e50487629c4b026c7124e518d4e0dcc32286d6954718c45514e4f8c4e00bc01885cc9b7700ec01b84fe866f0a8c19b8dba9bcb0db43538de50db139367228e4b9c8e2ce4724c61d0d5d391e19e86b29c8b0cec721c61f0d6104365688c8909fa043426e4e4190ea21e46448ad1180a13746a084fc90bb24c442e8e2e9c7f186c3374dcd9b9a303a71ec71d0e4938ee1fd8e3989f2387e70f84209c6f166c0c085a29c6b12e4232866c87e70fcc27c40f7814e03da719c5a5137d38c626389ac9c5f149442c4e2d8c3a19b2715c5c90b9a17ec1f347838f060af2714c4c51c4f131c4794e25813219ca711cad10a0538866078bef0b35239e04d88e69c3f2ab43e545018a021fc43c68d349b430b946d04e1d825604b40b581b490b7149442d4beb820214745f54e1b8a4a17d470cc2f90d31385e1d6840499731a9c65c4e15897619ca709c7b51001384625c859a9c1f21ec38a8e0a9c1b12e43394e0b86da38261968ce89c0f04d42994e0581ea140a701c7f30a6d380610585ec9bff081416c4dfd8bca26626fdc48f084134d601d80351a6a23526fcc5f115f52aee15182bd06260c440648187157537de31386c69beb109c4844df3865a0c4a6bfc2e9183e033c4238ad71afd37c631385cc968b0a8c19b8b449b430a8c6d04def808e109a6f6c36d1bd537966f288729bd70ccc3d94de99206004c00b80151071379e4238de595362a9262ec3fb18b9378e544886d181d378631e898a9183110c3ee805f1182002a6efc183015a04f26eecacb181d376e0c4817f023137660c6856b13b509f613e822c9baf2ae409e4dd5946e0af26e9c5230d2d374600a88409a6f34dc06a4dcf9536303a6e6c86b180a16726e5c1bd049a08b26e4c74501e9371e05384fc9b8b009401186fe9b8704040954dc1815a13f26dfc0c9058136f606884dc9b7703441604ab58afe2ad26dcc48f09f136de6188c0e890b15c42424db5879e36ce64484da9b6318f44aa4daf8d8a1b0c31989f69b5b1cb44ed8a8709b60f441e48b39018e1bf26d5c3cf084936a62d485a70df9369e2b684fc9b4b07341214da38f2629fc59a4da1865a2b7a6cbc5251b2d0f16342884714e60f126cfc72d16720f4427143c58e5a1cc459c83c50e0236760648a86878b0f1426d4d9b95921e72242c4850b352fb647f8bed122536661e785be9a6714646994d978bf61a4a6cac5251a652b7e0678ce915be0af26c9c32d03560e6a6c8c1b10b39363e15183371b1b034415e4d8b802e004c0204d898c5617326c3c619097219b26c2c4c713252aee13f8aba9b071e7c43d4d81819e2cd43f48a891aff0cb415e4a77819e29dc59a4d7d978625da6bdcbc312e513de28e84f69af314543494d77923a23a44f74d758b4a1d926b9c1d1167512d625a859a9ae3040416d4d6f8f861eea6b5c6271ad6) (q (ReplayFast.packedGroup 6 0xd4c0fd8243059e184c1de80b909d2151428284d69e5718542d2863b1e553cce16780b916953cae2eb8f29977e20bc5ae4f258142027410f869104353b6e14f89ee804307640104ecb874a13e2764c08100fe020c26384f90ac6245a5d4c08100fe020c26389170ac62ea2516c32b074100360068a2c9d3f003474f4e73801a39ca551c00d15453aa60068ea899a300346684e85801a3a123aec00d0eb936be0068dae9b1700346c54d6b801a35aa475c00d11d5021e0068086810b0034042403f801a00fa044c00d011101060068040808700340214871801a21c25f1c00d17c532160068c84969700345a549f7801a27da039c00d00e527ce00689f293c700344f149f5801a27d275aceb509b93b1635285770da93afe23484549d77099c1504e6d85d63b226f1c167029d2f9e12f8242940b0f3c62649e782d2054245fc00d008200fc54048b7801a010401f8a3291670bf416648af8b020dc436e48ab8ada166a44fc3d10792279a44dca4307fe111439d489789fe123427e4893801a010401f82a30a86202a447c1d7054a0afa444c10705b51bfe6f18a308b27194476b43498c1a110429740678c9a1baa015cc4d108100867408349151900461b38ce8801f065c084400d801a0044007802b05de20e417b884105ea20dc2c9889f116622ac45b8681108e29cc4278acd15ae033c44780671b1a1e8445988ab111200841e883cf13da1c6c02486fe80cf033c45988ab1112008426f83d1079e0f240338719167201240d6811a911f0cfc0ec82c291030fec3ffc56309f1164e008800f001a3c940068011001e131c3ff802b05ea20dc17b8be71081157607682e08a7303c429c418f826e0dac0c745398af213f208fca7309b902461a386b280d7041c17040698afe0c2a033c88100420a9c15286fa805700ac7624031895210e2017c3790ddd00b62bb84fc805700b40178893116e0044007800d00ce21043448845155a21345098031113e22cc03588330c0600ac16d82d9116622ac2d2800d03ea07fc2eb87050c7622fc3778561033e3b2c048858b117500ae008800d001e01ac41988510e2a213450988b3115601a4016802b005e0d9c790821b03ea0b5c38288bf06fa225c151832d1cda0e6c44781a5196d01ae034802b005e3ca2033c00f001a00442c98839116622ac018889f005a00ac2ae88bf140a223c75f8525023e226c09283cf01fe019c421834309b632244338e6e80cf227c2c988b3115601a4033806b0de23aec1ae86c30d8a18542ac8b27115e3b6c29c86e89d771bc41be8eba940b157445f800f001a00442c988390062227c45b80cf0366281416d80ed022a3ab63a88abd94e62cd2502c36706fa368444b48a3865633a22aec8b3115600c444f802d005615744518abd111e3afc292811f113604941e780ed140a369a6e1ca7309b52af62ae88a30ada00c444f8011001e00342c98ba310711576008800f001a164c41c8031113e22dc45988ab1b8620dc06781b3157a20143a98bbf022a03b416e81f50e0a157255ec011001a003c6e1883703660044007800d0b3a159c28bc4cd0ffd00c6008800f001a145c01888bf1d5a20dc26288a3036615b426387ff0b3a20144008ad114d213f479380ed157900c6008800d001e145c7568837098a228c2c98839036600c442186f1098e1a5c3ff851f0ac6226c79588050b393cae56883930abb3cac45740318d5a0d0c2ae851f113600c4798c1b310d63014797c4bb0b453cb61b889ee9e4f1a942bb86d88a2f0044006800f1082145c41b84c51146131c5f387fe9e4b131400f4517801e00340088593107200b40158ebf0a2e228c52d8845155a047c09280ed1732131c3ff4b998ac613f208fc067023e2e640da4ebf80ce00b40158ebc916f0044007800d05c622dc4258ebf1082164c17388389d7f0b8c008800f001a164c41c8ebf1d5b019c016802b0a463af245bc2e30022003c006859310723afc45b88bf1e5a1fb47928eac9b8714746e14f2585c6019c016802b1e623c9a756c2e305b603b40808da7114522de007800d00220b8c79288b70b2620e4172888f1e5620cc7568f2f1e66180441d4ead80ce00b401583851e4e0b5c7564f2780d200ac0178f269e6722cc45585a505b60b64076810103ea228c1fd8ea29e630b5c092819303693cb679288b705c63cb47624f2f85c63b12796c8b311560044006800f1e5620cc2d28a7315a60b8c300889b079e28ac2c98839056e137a795c02b005e39de2fb8e769e4b0b8c016802f1e493ca61018c7d1e4f3c8410d4f2585ce224e16788929e47194c2c386ee830305fc0c086d89e430a2c15048b3916622dc17b85fd1d893c7e54d87ac9e3b1a244268f1b98b22d723d9c3670f653c6615387f6985f30bc27f48b3801e00340088f1910720b9c4594f19805a00bc727c2ef059d22ce008800d001e00b40178e4f06560b4441c834311653c561408f149e2f07040dd82ba9e2b09dc1cc4e4f802200340078f151167210c72788b29e2b1a144238a9b00613c4e1e089e8806300c435b4f118b463c3e33583a09e1b0d4c1684f0b8e020f2426d4f098d421aca75dc6eb0dda129475d806900ce003c035808b0b12066c2ac83290d82181c1224f07867e0aec782c25107313c0e11f83289e0338f40234eff891a175276dc6571db53bf654d8b1c9df7) (ReplayFast.packedGroup 6 0x177c48f8681109a284c2d285d507e23f1c4878c590cfe042c051809d145229ec2dc866d0cde3f6448583bf079212cc12881db086e1dbc29587c309ea100a286c90f0bbe247c34088510e2a19fc1eb892f0b5e14f42d2810b014602742868fe512062dc47b28a290b7207441df84370a56248c60387b31fc30bbc16547b386561aec3d986ea980f0204031808300ca1b1c307860d06a6090c00e8c069ecb16bc29e810b0102018c30a86c712460d4c30782430032072c1778b4a96e3177c48f867f0b5e14f42d280a1013a0204031890b0c0629ec51589230c2a074430786c706a6369410f450d921e177c48f8681109a284c2d2808100fe020c1f885db03ea2dc42868c17966637a2603c4cd08a914362868a8096e3020c1dd841a8bbf042c603890b1fc22e0460b85df16e23d947f14b71980e242c60b85e316e13f8e051809d0bda10dc29582091f53134426787fc9ecb16bc0328f648bbf17842ef8fa8982f2e047f08c0712160f5c497810b0b5e305c7f14fe59666243a7f1c0a3013a01942f28afb081214ac1f6843e9fc3248c26483d7125e1934603890b0106019426384cb08aa1ff430981cd16e13f5e1e78e86980f301c7eb4fdf9b4a183a603c4bb03660bac3448c07109d3f765bd85a09fb7131476489129fb316a40dd85ba9ea33d443254fd79702249a7eac0c106560b325b8cb7107ae24bc7ea89270d0621144288aad0e2a3ea47eb80ed05c20d9c1be89071c122a044814fa987ae3ea44974fd787e2103c27f89129fab0f5c49785f5182e179a7e9c64919de0a047e34fcd83a22dca1f4c4f309920fa2257cbc10db90f5e1eb84af170218f448f44af895e247c31e83d69f770f446264ed384aa096c1d04b5788c6168a257c3d70c8a2d5c48989270d022114534808100fe020c2578fc90db237ee2b38f94895f2d5c48989271f760dc41eb86d30d9e18ec340884f180a21343c68c59108e230c04988871b223b4c7e6890b079e12d4257872d167209641288b5a895f12bc6fd4ed39da63f2c4854ed395a628ac6cc867b1da53f4617a82da9f9f0bc41654fcd87ae18ec7e5c5f915f52d5e49383d70c761a044228aad0ada13e41f88ae5840617b21ebc3d706ce2b944938681109a284c4228a6916ad3f1e2d285d696af020403f80831f8e020403f80830ada1fac36a8bf301da19dc48b82e11f7e07d463c8b5695cb0f5c1b6890706ce020403f808318ea243c7e5887510f22b446028ae50ada369c0768aa705b637a417c8fcc9f97020403f80831f963f1e4898fc9099a3f1a7e5c6cb010201fc041856d0daa1a9448b89231f7e0904194854914462e043314ae592262fb40d98ae498eb131463a4fc7922e3d9e2b386d498eb01fc26384cb09922e4c3fe8329039a0b6417082f902110f5e7e3891f0b4a31d44938fcb122615b436e887515a22efc1c985d703ea242c489891f1ece243c28f860107ad3d9e485856d0b5e020403f808309b2369c0768f67146614946f48fcd974623fa7e5cc75124e13d45f681b31f9621e46028ae5810201fc04184cd15ca245a7e4c08100fe020c7e44fcb810201fc04186d71f931a947ca4c75810201fc0418c749f8f020403f80831702249c63ac681108a29a463a4fc58c2e324263ac6d70dba1a942b68c75122d3f0e30d8b389f830cac1998ca7120d3efe26a84d30ff93ef61128223039207ca5b8c5f916e13eee262890e9f730a0c4ed4fb78aee0e4a7dac08300ca131c26584c908aa288c3fe4fb38db2062427e4fb18796136a05ac09f013a0184097812d016a03aa7d7cb0319dd3eb64618093110e3eae14e8eda9f53305c2f64fa78c3e0a7c3374fa586fa0b6a7bec5610dda0df47be4fa395a22e0c27e4fa1868a187c4314db9892236e255acaad14d22ad27cfc4d509a6039c3fe8f9d83d20b427b6c87510e6322454d8f6d09b51c461df87109f371a8c19986b08907120c248866c9f3319144ed4f978486184a4e7c5f3139d3e5626689169f270e5c5ad4f91879e3e1a7c7cf0f0b413e3616780b516953e2e12a83989f130b8410982da9f0f1a0450b85bc89cb15342724f85814602741f184389f0705341934cc58df6331459c4f81951a1aca7bfcb9b0d013df655289069d0f185c7434f7b947616e27bccaad0ffd3dde360892a9d2712ec1e7866d1d2616e27bacd0d1e4d3dce2648f689def2ab477b4f71898e245a7b7c3bf0b8d3db61df8f6b8e221aba7b4c4cb0ff93d9e03284f9173a3d961db83ec9ec716f433d82be9ec301f47afc77b03f13d762f986389eb70d4c1914f59848218427a9c2cf059605c47a94f5785960d461a7835100e53d5616782cb0b92172c0b884771ea709bc0394f518e1620a27a7c56d0daa13e424784049e9b1ee443c4f4b88f205d40394f498fe61a9429785330db2122c0c280a902ae0a14393873113b61d843808da902760aa43fb4f4786aa1b0a7a2c9e306b61b12100c2010bcd3d0e3108b549e8300a401385be9e7f179c2f284090412010a79ec5b31d193cee06d80e302a13ce60688d911e6f2be426e4f35817a22ea41bc8ff002a005c00988369e5712e44554b8985b20b740ce810881d302e407444d783ea17f448d85f7123e18044858f2b09ad151635487f689af049c345806300ca17f431a86390d8a08443488c930dd6135c282c06300c22e2226bc08100c6))) (q (ReplayFast.packedGroup 6 0xf5e19580e512362a1c06083d705a128c60728a31123502d604f80e51236020403f808305c602d465886b7122e0cac518c2cb07af07a47df40b590ce2b242048c12813f049c487809f013a020403f80831bd20f5c1718a311d820b9443388ff17da2e046448ad1016a149426e891f121603041fd8c2e9463020c040807f1bd20b9c49343d787ae020c040807f1bd2322435a43d78106020403f8de907ae1ad64338ec087af1ad448383d7124e020c040807f1bd2049c4878ad114622cd426e88ff018229ec48986ad013e027403180611f7e0be409280ed1b4e24bc1be8365196a0b6253dc913013e0274040807f0106245c5cc80ed06020492518c083010201fc6f48127121e2cd427a83d717da249a35ac3d7124e020c040807f1bd2049c48786a306721ad44338c890f1e28c40e880e51236136c1df85fd0b95240e3518eb087af020c040807f1bd2240c34242c98106020403f82e71bd1049e040807f0106049c072891b0592249c262891307ae247c526890b07f6020c040807f081237a47648efd0fd9225e2fe83e88813039448d85fd0142027420447b38ae20c2a274c0e109af0bec16743d789920f5c10180e5123617cc04185e9098a105a204c1ef168d0fa62918e1887af039448d85f307c63e142e5840903c63da2164cc1113b1049e3508f7081cb135c4348c5910ce204c1f482c907ae24bc09386f112561ecc2d7806300ca18e427480e511fe028404e808106021a6430085f71216247c25d8a290cda0744491863b04363ed47ef44d78106020403f80e511fe0fa41648c191bd20f5c49781270de224ac2748ec085930f5c49783e9024e1bc449587b309d2039447f890f09ae0bfc34c86010591135e1eb892f07d2049c378892b0f66225a093c3e901ca23fc69f812712560fa43d984d7112f039447f830101691ece27483e901ca23fc2918525121e242c1e78c8d09b619dc63d44d789d20fa407288ff18320bb41c6890f0a4a0b264858b270bee247a093c2c907ae24bc1f481270d821b1407288ff06021a5c34a84d70a0a0b62164c3e909d2039447f82ff18320e34487852512160f3c16482cf03a22c8c6cc42c987d2039447f83d7125e049c17f86c10d8a0b2453d44e987d2049c30a84e90c2e3dda274c3e907ae24bc378861712550fa603f80810106039447f8ae3013e027427489270d022114556812501da04044898b99122e0fa46f4884714e6230c0498887098e3efc48781b90f66034406488970c32186c7858724912f020c040807f07d237a407288ff15c6027c04e81250202244c07689270d02211455684ff112e211c5398ad31186024c4438dc31a123ad42dd47b381ca23fc04f8ae3013a13a409281011226249c3408845155a03b403f808101062e6448b84c71662243a274c9270106020403f83e915c61a044228aad01ca23fc04f809d171613a426384c5025a245c48985df81da2e62274c4e917150fa657189270d02211c53980e511fe0fa42ef82ce87d31ecc07288ff124e2b8c3408845155a027c04e808100fe020c164812501da04044898b9907d2245a3d9c0e511fe249c5718681108e29cc1668ea70f652b8e07282f511fd1e8e3d1834c886f2b8c21b43fd87fa17522efc0c101c2177a5c8c2e706862a825a9c2410c1d2d261958e6a95131a04481cec3108d20660fd82d88f6703042efc4dd121d14f6060850d96621a021f4c2cf03c23efa10fc047019232ea072c21f1256185c0728a0910d20fa4357832b043e24ac2d7808100fe018c04180650d421a8c4918917120e18e47df82411eb2152419343e9843e24ac30b80e5141221a435b421f81ca28244268681124e1ecc1f483d7125e0394504884d0d02249c40c8715036616bc29e86c10d8a240c195839b06ce2a24040807f00c601840418de906ba087c16180cf18ea243a10fc3e907ae087c49743e981ca282442683d7125e0fa43788c1287d30394504886907ae24bc2d7806300ca24ac31c86171f36241c040807f01061abc35b89230d42245c7df82411f821b8c30740e58bbe247c1f4892b0c2e2adc2d285b90a1a1bdc5a98913024e0efc0e8810b175203940fa8b49077e16943458601173a242c2ed83cf10462e444874ba98216028404e82fd044a086c167868b03ea02e45ce85db1696208c5c8c7b71fb52d4e1df85df123e028c04e8b53098a243c593890b16e3180421f450d8a1a249c1f4892b0d02211c54d83d7125e3df45d5450d8bbe247c2d283e91256185c2dc8ab703a2042c040807f0106049c2868de903b2075c07281f505ee1a5434b860116a6242c4898f4307860fec2ed881d15362b5c4618093110e0b941a18e75198914362ef891f0b4a0fa449586170b722adc0e881b307ae24bc2d280a1013a0bf410d86950d2e07d43008b531216244c25d83fb0bb6208c7948c051fb90fa61eb892f0b5e14f428689270de21b0430a85df123e0f5c4978a29043f074417b8a7a81cb16bc050809d00c2019410f8f250c02242c1e7890f07d2132c0724a7b8142027434a869709ae086a3d9c3d7125e16bc29e86f10d820f5c497810b05e62b843d9869492071bc408582e30d2a1a5c17289030f67135c519850917211436175850d1752311a286c08100fe020c4878c170d02143431d88510e2a213c60285af0a7a0ab43d986150d8e0cac0d98f108f67) (q (ReplayFast.packedGroup 6 0x334a70fce1f09fd12be31e84af0e09391671f84d509a6210c34f883e9c7f34b44e586a1135934b634f86a51355345669682ef1a29381e33b8b6e9a5b01846968d1d1c0e278c313896702e61afc30a867711660b447e6896c9c0f018468e86c306b23a7c1a9846b1c0e38ee308860d0526090a703c0611c0e34b436183531a3a35dc47d89711d3e11ac1ac8be30c22183414986531b161bb42c68c389c0f018469686c306a634746bb88fb12e23a7c235860d053237ee32983851b15369614f8e3e9b17018400a8013002e202a696c0611a3a35dc1568d130d52362c1ac8e9f0d7e2f8c23589871b4a26a46fd8d2d0c1937ee68986eb0d52344c32a8653122e1a044238845109e29cc5568c0509ba1bb40bc85610b1a2eac6c8899509fa1cfe6e380f501a61cfc3a34da580c234746bb8d130d52362c1ac86bf1d3e11ac6d286ed0dd6129432a8917033e2a9a6d2c0610606184430682931b46194c1c280149b470a441214d8b80c21aa468e8d7719a21b0c0b98a471346185433b82d1059a07441798b73135135de030854f0aa23a7c6684d1d80c23d143604d1580c20d4c66886c502e60b32685c8230f6e33162b68392997715b461d4c7789360ee422a444f803a113c12241338bee179a059c9ed0dfa031c09980b2947f17e451f4c75820a0b8262ac1e311b5311e045808f082e30be00d8108983319643774c17828a0c9a184c3090a65304e259866c98230e141c18de8980f0a7c1cc44b7896e0f342104bed8a6a14bc0c38ef484e3089c1384be78356239a3adc3cf07f61d6a5e5c5630b352eee75786ae975301b42af4b9d8c2e259a5cdc3cf18a92e564a68955184e252a5c9c061002639ca5c5c5a50b712e064aa8b35127d119e2498467097d2d860d28cb2969f07fc16c4b47819e0b945b04b31836a06dc0b5804b02552c8e113861295c70e0c5714af18b16194c3744ae38caa1baa53dc2990cbd297632989c2949b018400a80170026210a518c43b087a11bc1f6492f9fae25ea495c19d143d249e0e88ab69247194c4cd491f852e01fa477c849127101fe030807e8cbb01842c688ef002a004c020803f05c1196e6dd891e8ab7196c047865c8aaf155c037855a923f370468e489f804e227a48dc03b1d41244e4568d7690930b94424490f8d46391a485c6a31c89241e3548e0691ff0eac68548d7875e345243ec4a511ad21563528e708fd700ec73c47a18c9a17b224ac3a71d110b261478da481cb072c5f340a38876125421f40a180c2005400980171065027e52e809c801f02ec007409d80c2004c00b801510e1020e10189ba81030184578407f802a362a031c9cb1b4e267a030c0e51236018448585ff0106020403f80a11bd2018c17382e5124e1fac47f40638106020403f80a11bd2018448580e51236028c04e8063124e29343f5890f11fe033c04f892f10aa244c28c8bcb099a3f2421f891f122e0efc31e85670f42352204fc063124e027c49586f105912156072891b013e24ac03189270106020403f80a11bd201844858a4d121e1fac47f82c90de224bc2b68ba28593018c58f892680c70b2403144e590fa1a121eec7590fd1027e04f861507ba243c072891b0b92074427288ff0106020403f80a11bd21fac49382e715961ff23f5c0611216039448d855d85f238ba272c083010201fc0508de906860b940678da30585018e487806307bb018448580e5110a246a05ac0ed0fd5028605a82e300c2242c072891b014202740f785ff044902d61ee80e51236018448583e300c602d42e643dd81ca246c030890b0bfe0f72204c55d09fd0f762048927121e0b26072891b0d0a211c53984db077e0b221ebc01903d22d2a030c0e5123628c44838063083a018427286c10dea29ec2f785c9098a0f5a032c56d1c7501864958923120e1bcc072891b00c228c41ee80630102020c0328b2308aa21545dd866315c6249c2738a4a9647131c5184ae3920e24bc25d86811dc23eba483c0631246241c53dc91f097601841df8a3114f6244c1fd84210f962ab47644a7b898a28c6030841d00ca0edc1f3490780c2107404180650c9a274c30683e7098e1152461c1ab169d221e57988aa8ffb0b9c1a18f808a0b141c34943d78106132c26484170ffa07242f4406180c2039448d82c980c6171a030c061124e03942fe891a80c3039448d85f300c102d6072891b03d23dca031c06312450186072891b00c2248c2e6806381ca246c30a862700c50186072891b03de0b240308913123e020c040807f01ca246c0f78de90d02211c56b82170422074405a892f024e2cec483412786fa0b6205ac56d17361a22049c10105e20b72030c0e5123601842fe892680c31e5c0304063813e24aa030c67f097613d463b80b50c2a018449786f50d8224ac30e861f0125018605a861509ea31dc072891b00c6018409386c70b9a13347d48b9303d2072c1ae85050651049e25d80b5105e201433f892b0dee18745e1808100fe020c2b086e90c7619cc7ca85650ad2168c0d88fac8127020403f80831bf621d434f8edf100a230c04988871892168436a89ed03023e6205ac82f0976027c336892b01ca246c31d89230c4e183c2e681cb1f51027e05a812710ce2b245ca8409013d049e05a809f024e243c03080e51236020403f808319621adc48b832b14620f5c49382ff1f3d) (ReplayFast.packedGroup 6 0x1e9e0d881b31e010dde3d3837697cf2f9c1cf4a6394c62d6a81fc5f30bcd34ee09a8d3aa07b0d8421c4825879e322a312c05f104a1892813c4d50109197637286e10cba143e10582e1204e143c103503b85ae17b281cc78f04b940de0ff82e0a06b0e0c1c28016a06707fc16f503185ea40b2817c38502060b827b8c6571ee140b61c2902b81fe0b7a814c1071845409e03582e118ea308c80f803e80d70e14035502586860e6a811c415186e0de41bd809ca03b406480e5021923e17a280fc4130bd940760d084a50532406e0098017107d406625281a10532005280bc6510c9e2e4a80ac7730e49404e083838518f2133c2688084a023114c71d500f85de31f2806c64d1079402e10480150cae3382804c0170026005400f50078662239a802c72d0e320122801c6f70dd94006111822104ca0a827ffc6530ddd3ff61778b4e9ff72a6c6584acf8d122b3c08b4ef184160e0c16c4c238cae19645c943959de21a021c5c56d0d3e308c35983950d0a21144278a69180a0e2c58443958ada0e241ca8c211611308e34f856d10ce21844358ac914d230146114ff98c26215c1644ff789a613544194ccf86aa333a7fac6010a3e3fce17b86989fe30bbc7a94fef85d625027f6cb8903f601027f5c6c30d82154c74f4fe9879e359c5e54fe3839e0b2c7cac261048d0cf61c18c1886330c6418a82a905560cf419d89e89f03078c2e54e4b83c20b2a6a3c5e71a8e17a21efc1e90b990dd63548847108a2a6c5348e511c960dd4321857b0da90dd61ba890b0d520f7a725c84514d239444238a9b12161aa436c8ac10afa0f7e3968e4a822713147c08113133e0f7c4b18333098e26545658f4a9f0b0e0c00a4d01847a005267cc2630d85044e7f184c5098e26541ef89630d52132c264801f0226268467c894f05460b9c19681fb1b36089c0e74cf9898a0f7c4b1811313423f8c67c8683108a29a47148cb899f313147ca4113898a132426583df12c6131c4ca86a90226265c7f18cf9129e007c0fd84c509960bbc16780e1171133e600f82a305ce0cb468081cf044e13ac341879d108e0c443fb83670b4a26644cd8cf91f0a1e842f38fe78bf2105a7f1c4c507be258c0e88fe3129e3f961738a3716753f8e26284cb0992078400f4fdf8f3a0c42680c2a30d06211c0fe8d009fbb07941ac82d09f2b0b8c17582cf01c224e2275cac914b5044e26284cb0992007c0f184c502263e542754fdb839a3f6c12344eb8d8e13ac2e64fdb811e236c7e6c5ed0bce17c420b4113898a3e5408948df8cb21baa089c4c507be258c7e0894f11be0b9c036815506560a8c26389950d52132c264801f0372244446e88a109b217341df83e312ea07ec0e782271b36268425d8689108e21344278ad70f361e3460282bd06220c5c214842106d204e41f8811307ea26643d085ed0cb2091a089c6fb0dfa1cf43f580d5022616826cdc36d1b35237e26284cb0992007c46f82611f9307ec0e74fc19f820d641ad88de9f830b4447184ed15461b1a7dfc1c905c13e66193819902a13e2e1bc801491c7038c16843df898a0f7c4cb8f8b108e2a6c26584c9003e131c4ca88e31f32267c3508fbf0c2a1ac41958fc11f9218a44cd4fc98c6e09044f84fc180da08d41918327070205427dfc4c709961314264801f1f16211c54d83df132e238c7cc899f1f7e17341f2899b0482183c7ac865308a93efe4ca81e9129e3ed63508b1c9f3313141ef89970996132400f81e31f323eb62e683e509d63ea63638f9f86ae0d540394f99898a3e56313899a95d31b1436083571545237e0398aa311bd0f7e1ef88e39f16211453484c51342131c4ca86a50996132400f88f3151e1b541b3863b11d6266a1efc4c51f32267c7ca8f8b109a284c26584c9003e131c1ef86151336183c7ac863b0caa194c67c8ae9002a3f1c37181f50652065c17043df898a3e547cc899f1f16213462c8ac9098e237445084cb06fa0c8c1948f5b06560d5c1aa8131129e01cc471815117c61bbc0bc863b0cda19bc25d829f053a25d447383df0362058406080cb09e6148449c4f999f2a3e2c4238a9b098a131c4ca86a10c2e1ac419589f09f2b131426584c9003e09044cd4f8b9f021a127c2c6570dde12842f64f81898a3e04173894e9f030b8c26284cb0992007c0fd82dd171203847b24f7d84b63e2a782c2571e093d2e296887f0d6501860308f4a9ea701847a94f5780c23d5a7aac0611ea90036030800c9d3f018474f4e7380c239ca551c06115453aa60308ea899a301846684e8580c23a123aec0610eb936be0308dae9ad701846b548eb80c223aa00ac0610029004e0308012802f018400b4be380c22f8a61bc061186d32160308c8493ef01844fb4a2580c22892026c0610099287e0308a1e80e7018403949f380c227ca4f1c06113c527d603089f49eef0c9c19189e78332279a7b9c1d91452096c15d4f71881a17aa7b4c29d04fe19c27b2c4c909960b3c0f0803e9e8b05b47534d29854634a2794c26b03e53c961948f0b82ce054277ec2f51ae13bd61728e749d93018474f86c31d8709b41684dd180c2005c6e8482180c2161c2c488209d631bac48f82e09d4301840f78f5486a301841a84e8982ea0d8a73cc26f04da0b4a738cded1e3e3e6a723c06113c6183a495c06105ba17a449585e6992f325c3364cd38342))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc8694a7d813a081c43843ed863a43d426384d514fa0fb41f5836100de01c43068611191e38ec0a7808d0bf2198c2c490ed8292152a0a7c14f1a0212942a54e33931243b44c84c8f8c1a0a4c308470d936e38cc3864a3b9476004c52680a1002a323c41350fb9322256c5a1894483bf077c0e750f98116198a87bc6b70d661a8c5ce42338caa08cc30750f5877e131c82650f39ce642360ff82d905c20bd484650f1877e4132877c1eb059543b640d898aa1d71bdc37547e1893e1f82874c84721cf1e6c18750e586720c5a871cd010c1d438611b86108293065c0a482e1039a021286fcb5905a143764cf89bd0726260286dc2e105b20bc479a50d99382435e340884514d243564cd90c91611434e16d82d9007e08145c950d187fe13e236fcbc10dbd39ce0098e7300fe0b82867d0c90db143361b68966a1970db44b750c986da25aa863c01510793be61bc8ef8a18b08e4308470d936e1c344e550c38d3e319a66dc5870ca6336a860c9f706aa42fe37a8daea17b06745c950bb96ca258a85cc03d04351e7e35183330f3e303a29dc53b0dce183285bc96d181e256254fca9f0d0142d64c990b392ba2e8c4a3431d89a60c72858cc4d132142be0b9817505a10c76263831ca11f255c607896a863b423c18e90ab8bfe2a0a853cc4d12c1338e11b8ce300291e7e3cf8310a14b169474350a3954a259a84cc017002a4212847c4c71c560c72844c08f070d40764c48c4d1365205e40b8a0914fe213434084db131d3ebe59b86b29c57134c53e431da112423c8538bd3098e0c725e9cdf706aa0d5c18d807308d2184218ed0a7063a0d9c8558e2b09aa2f4c2fd83d9107e210c34f909897a738ac0d09089214e41cc855831d06ce425430684a5203a005c526869f17a6428a715d0ab2112429c83985c5211e0c741b384d309aa42948138089107e210c22690951c5617c46e880a10c7a3eba856c35105a1429e26390a6a1570df484750a7a11e422418e836706c241bc26a90a5214e1834373901d094a005c855861106361b1a855c56107d60224421869f213642a62fa8662a14f0a644e98086a14b152c1908610a147004c84c508f898e423a84ecc4d1095423e844909d063a0efc269909f0bf6423a84fd095213e0f9a84ec31d2112131c84e4a1592e2257434182a3142942864d989c9138e206c4dd509d86c241bc84e908706c2005c1f6909f80e238ea84ec2990c19426641f85612131426e42087d1107d426636c8b031081425e330809ca12b11a41da83e6a12718f44b4509192da256415183129b8b3714446508f89aa00ae015884a9be70a8c6f94d7f854635fa528ca511129414682886d6976314545d8508d8176042283dcb3720f5422e17d82cca1130c7426a84d31079421e26984d501114216009883ca1072714353896aa103074410d4b59816e2d6283fc8d3138541f626984d5010d41ee45386b0885f2c0c83a43ef885e11bc1f7506b80de01c41b1442b88560ecc1f544478686254a18ec4c7088e0074835831d0b8a41c483d8015029606842a587e1089a09041f3860f0be2198a83dc2950476073a838c37f0702005218ed06b088e00741b083eb085641c418e5079914e270a838c1a11f150c767ac831d0a96052c00a829906fe081c4e289b11386206c4dc5065a09e4192835c44720d617fc8385077918a1a9c4b750758db21b5c31e85e2a0e70a64148860ea0e3111c00e83ed06c241bc0378019029e152c7c284cd0b2d419683289caa0d700741f583e70b8a11a4835906f834206642a5506b802a0204834c291039d3e161c28f8496b305940a74447898e111a2c1c9a1137e2d644c14447803a41a42c1844720d527fe4ff868081d704ac096816b01d541b64b489551c1224fa826d04d1319160e2c1808f011a0e1c8348583011a007400c9067029e01bc835c5ff07cd41a62c1808f011a007400c83ed06c201bc0a7838720cf161c2a550658d3e270a830cc4d1325417e4de89bb071626622c1c4c70b05392e17e8e4aa097272c2b6899e9aa715b44cb45e38ada26622c1d04b06fa00741b3905f0bf617142f783e70bc611a42b085831eb2354c363831b039e07d44dc89c50c7a1b7443a8bbf0bba25f41fd899a9aa715844e1899b209e17bc2fd83671aa61b6443a887915a2301427c906120c70fec4be50619786353282fd04b003a417630083eaa0b320444d8504f8d3e2712825c4c706fa0d9c1df904b0b0612747ac905520b9412e827837d06ce0efc82584cd0bc610ac21785f120b2114482ec9c3133627043408847108a29cc534905b0d3e2c2282dc4db132541667ac855b094d178e26685c506fa00741f385e308d23d642a5855b064217840e7504f898e413a82bc56d1339414643a8ac90d022702827c37d077e0d847ac90510ac2413c82ac6f50d81413e4e1898d06ce413a828c3bf06fa0d842668f592096270c1b3899b20a215b44e2505385960b4417d80e6a0a32634827c4db0fbe29a44e2869f0db1413662689c0a0970c742238fa8863b152c18e86c68bc7171400e83e708d211bc2a584a7064210642f181cea0930b8c16e4c1786a2305a823c19d032e0ca252aca551f8d06a60d4859d0316046280dc0152035411630b8b7295970b9c56589e0a0870aac3b24afb8c9a2bea820c5f31e03078c513471198b21e3433687110841) (q (ReplayFast.packedGroup 6 0x1a02722c0fd007d37be83b84cd108a29a46f78cb90da641d26f7c84514d23102678c06912de1a044b4863d108a29a426690ba969316ac2ea4a1d8e3a37ba31bc4d51015170619c82a306210c862e0802a80d320cc2e183210c523aa42ff8068885f18f436e4069899a3c740aa86150c6e10bc45a88f1124a26ec4e489c712fe25644ce911b0c7a1a7c6788c9910d2218414f829d18b229a433688af00d23bca217cf1d028a185421789bf1396260c87a895d13420d0c3418863109a21145098aad143a15841c9442f969226f44c0895b133e18f452d83fb108a44c44fd85610da210ba5a4c1450c2a1a7c217856116923912217c1450a9618143048c8506ce10ba31bc14502ea0c941b38637137627244e3897f0c7a3c6a31bc6370d0243d4898863d20bd3c760a28351215e3c742b08e449e37324478d88689c8b13542698327064a09041b38e4521353c762a58609064d287633b854b099a39143048a1d0b0518de3418847153618dc4e58ec112b918de3418847153632444de89810c7a3c72190c8330b86185419084cd0c6e01bc4e084d5098e414c19589c520ca1a044238845153629a4358904b1cad18de31b8351215a3d5c036826305e23e0c26380e686cb395436b4321a0ca20cc30a85ff099a27148a1863700de11b423c847306ca450419085611cae21cc54d913f13850c8626a854b0296134c190908d0831450e131826f2283133419189c506ce39544e091310d0144fe4ef8956869f01b474d834f029a414a860c98107f6267a419c833218241527c5c37b1f1544f601f82dc9c5727dc82a483f89de07c44fb48339c5644f4893883309a6135441f513d9eb20904828844d08a2183c0f380730cc60514839912aa24f134c88ec4d5108120ce71586811066134c26a8e45224e09042288549223920ce715884514d2134c26a912708a215244198241223b44ac30790730cc520ce26984d5007e20cc31e86d706ce3e22828cf590482073c228860f052e198a715c9c5223a39548328e2b06ce4142715d13b2272078c89e832906460514715513da0fa091289dc02b03da173289cc02b0b9937460098dd0a26f134c8135131908a29a44268a130dae33bc33b9130a23b00ac26a85cd09a607a441e4ef99df20c92715c26b06c90c7670a89828057131c18e8e2b0055446e1a18958863b0c74269911c9753446c4e4431d863a00ac5d489f70a823a6a89ac0870cbd44ce25d8972a18f39544e24ba9805611d418e8ba900e605140ba83249753131c0158475175110662ad8419094e431a898c99f13021cdc4de512f84c21842896c95f106a25a2015c4d3005541ee54d907b1385407682c901ca1bf12943305063a0c631b26f1cde321bd44a64278acd20bb255c4c68b47128140764dc89c512fa266c72a8f7b9a161cda51dc1fb05b2085c0e747e189422db21f7c4a1094a17b2015c4c7005641742fe802a829f32ec4be402b829e0fbc36386c1225a131c015836109aa1f843068611224e1b8489447e187de415426a802b029e0fbc41e86c7098e0d8418e87e103f6073c215c217024d0fbe89684c7005610ac1b083ef09aa053c1df8a3b224e413251dc4c706c213541df8f7b1eb2323c66d8a3b10813dee1df9059098e270483c8f7b203944b601584c70bf20faa84bc0870112021484b5129863e152a015c4d5098e0efc01584c70bfe4254894814ea257090419451299eb243c251dc08514753f4e7e989ee8fc30c7c11d87e120ce162400a51279eb202243068c8f0cc544968768108829f131c0a748c7811e231a891c81b12cd448610582d8829f447482e814ea23f18f42ee511d8bfa053a858c68d0dd5322e64591068f57257c4b489610f56258a2afc7e519121e3443390b10d46441a1f6c2d105960bfc073414f87da053c2af854d21553f6e1ac8fdaa23725b455284231881446631e8c40a22f2314359833312e23b444a44de79bce1a022afc14f07da131c2af51078d660ccc58e8948a16326f44cf8c571301429e19983431291157e23a85c5077e157c85389c7131e136c6448867215e42da853d0a70d0242c44238a731536303c8579106a22b30c47d74fdb89aa414a0a7cfdb20aa053a889c4f5022544465328736a21f0db44af510d80fe2e4c16f510b81820b420a7c4cd029d436626a910a829f3f6c0a790d8a20b02ec01f50fd86da25a2876c19f21d9415e82b89c8a1db065c2a550d9938a41fc86c509f988242ec4b7414f829e43b418e84c719ba425484f90fd0c2231e40a4819f0a95053e8768fdb098e053a87ac2e712b943b62ff83ec829f42541f3909f0c1a1844647806f0032053c0468662830b0c5c188818502793f6e1f691050d8e0c7426384d51fb643b46f187e10b0e17fc1f390f5176d442e170807f220601023f0c6ef0fc2152a876c4c707da0c7479185ff21f93f6e1f684c7063a16247ed85ff21d9095633982550cd9441618e91050b12400a13ec31704fa0c4a884c60b046e152c0a08072a1db425487686108f5712ec1fd87aaa1cb1a8c872510789b625327edc589011602342e284c7099a135437780850cbe17c42f083e7039e01c47ed4a4f949e2242882c4c7063a0efc26a90f11e46427432a90e320f942766e880152139440e10282e0a203262c4c2839312e543fe46d907ca1fb425484f8c8f0029405680a81daa1eb) (ReplayFast.packedGroup 6 0x2b5c03182811dd645ac17488ad11d22474067888f178a461c4b4405b80d2180c20e90d7086e0a0430a917f12ae394426c8681108e21344278f5f15a6284c566805b12822e2c58882e9035e032c1d2811b07a6012438f87c0a2ff018c86b82810c2a278c0aa917f0d023d7e31e8847109a2b4c62c8a1313ae28a45c58e250cde38d438281d703b209dc3948f5ea30f27d48c3517f8b4a36c448088910d022dcc423884d15a63164509866f1b0e1c1480ac2511fb24052775c54d13ee18bc728c95712822ccc4c6428180c610dc14090d712aa45fc82a4bc585d21a9c1518eeb1ca22d1476f8ee9178a095c1e2517f927e1534599898a8503018c82a843721ae018c2d28681109a284c85688510e2a21145348c59108e153437a8d4922fe18f43828b111c4a4634140915aa31b2af47058960850312344a485730d4e0a028c4c94905d224ca6a4c54f1f3e1b0a55dc6a71a9222ae3538d1e886f2aec4e08abb137222ac19580690c06435c55d8e550096462430a895717a2131c01381d703b2296c1738847109a2114428843714aa3a645398a1314d21c5428d80391e2a026c588899b090226344578daca3131bd445590d71576018c72a895714b621145348c410d82153c7cf896a91572aec4dc80690c06435c55d905900c61bd436186151caa012c36289f70492255c52d82e7108a213c21b8a5516de29a4602851b0072009c4cd856d115622bc6c886dd06de239a55dd0d700c62aec4dd8d9b9b361bd48c689f52311463631e85a512b225b4686c6a70546343462051899f3e460e2a786c09b37018c37a8d9b13c615443624d9b8d86018a55dd0d700c614b48c4832b1b3618544fa84c7157601a430190d723061a0431e804b109a3164509866f0e0a0bd46514d9b8dea366c3608062a31709ac133821a957724744748955131643f44b482e70d4e0a8c3418dd5108e21140688ad70f3629a462086d915822aea8c4cd9b00c6461e37a86c4a30707445e889551fca25a25e8c5a516e510de31e8847109a2b4c62c8a130cda12a42d2863d17a210da8c0c9e30d8d366e86b806300d2180c4fb85512302460c1aa826705ea012c10d81f51b3621d45df8ac90e0a1a0c8c2c2e712a9366e6cd9185188225a28c2c1f5193e1c128c1c0630dea15446684d9b8c7618f46d88e4712d20b9c11386a7065a0a8c6cd518180c61bd44fb855104d6334286bd0d700c627048aec6f51aed435e03184cd0dea35dc8ae86c506a6420c86b40d989a601bc6a1835b05960b4410980d902ca22fc2a58609039d4526363908b01ba278a6bbcd771a392a261208fc88573185c3409045108e29cc54d84dd05721ada031c06300d226dc4e5861721424524544895ca293018c03489b7139626fc8508d850d02211c54d8a730b4a41140e884dd1cde030475241a9809206a2169ca1105a5450615a85bc9ec3134c26a8fec85031b5c3fb828103823d8288cc241039d018e263806299031874648406380d242840318c81136a254c34090c3953a3b42640c0692142018c640917b10361a04423884d108a2b4c56b8c59142629a4861881b0c7a361c4ad82e7125223d445c85a50cf236347b98b39099a412c8bc86dd229222bc1b7872ca18718f48a086d480c7018c640c9af218626f2031c0631152246447289b50c7a1a7c3408847109a211454d8c5914d232447d38cef0daa18741b7911080c7206c340863d109a21145098a69155a1c140fa84cd00c6412c07686dd05de32020b6d11912dd05ae0b5816d059945fe88c8932a2fb24cc5528944a2f7206c4c851799036267a8bbd0431671226e44d86faa087410c37d51759676363c44f84daa2e707d452a4185800a0aa40de8184a2e30a441924b7f96fe152a8b7c01901cd45b61518766a2d7131c4c55169856a27fa8b3c1b301a545961968df3073a06c409e5163865a0b9c1cc515d93ee153c8ae516192c60a8c4a7515f8ada25d28aece9f22a9456e65c8948921f026c04a891107f6109a19dc33b121d45667e382810dad0cee311833b197d455e7cd896aa2ab07ac7f0515385461d92808c01d202145460238428a29f2a944b4514d954a202a8a5c1d71b59305e60b80729e3b0dbc78e51498c8e10042ea514786f60de46e851458356167a8a1c09701320e7a8a0c4cd209544fe24085d49a873a7c363490f921e350a898c09b012e168a888c69f0ae215cc4ed809113d942fe11c8072a1772a6c3108c90a15b00ec01c85daa1371924846c36f0dad417e226847a9f0706042d04bd1877e2f440154f2d8362167a78ec0911e593c6e77186b299e306c42d148339fe241ac7f0406999e2272403483211e36189c41985cd12e207447158fe512b93c6e67889c49c573c6c78e4cf1864201a467886271c56173278ec1f113ee37da715c627217e09ac7154f1b84d6189c0f48e9f089a38ea678ccf113813bce62089609bdf35b43364cf18f2e21d46784db798822522678ccf1210643241b24cf180d220cc5518357028a189c72a85ff099a27046788677137225f43409111133533c6581836506ce0c92034c32119e201a41778def138901a667889cb00d225c44e48db712b93a1607682dc99e30c847798cf105de37ba678ccf100d23c6c4398a9b1d093c6e678806912da44644dd4ef399e22702742d0b7138d37be0f78e850b9933c667880691bde))) (q (ReplayFast.packedGroup 6 0x3644e041df83f6077c7ca8cf881b308b406c80630ca6195451d84d3099a13544208a5d2212427252ec9f70a7e18bc8704a3b845a03640318a158caa194c8d28dd081b308b406c89c090731374301c0d11a0d0366301822d00c6467c26384d309aa46dc4208839142a078406c89e290731bbc1b3898f12da25646d08943009620e4047845123420a843098ff905ea039410d4817902e032a41cd177231a1bba2e1c29d0c823272116ca5d107236b4190822d211e3ad47e489f70b86469c0f490ff0cbd170e52e8063107236b4190822d1d6a3f244fb84d3229601bc8b5854b02ce36bc36386e30b8643fc1238a3a9f9318cc0f385cc845b018c41c822d09aa134c7f1422d80c6297441c8681108e2b5c37783671b5a0c842d79135045a25ac4ab914b02622cec037806d103e07440479087048e3f228dacb3b12ad468e4b08949168e24ca8b5c49f08ad452e55186c70b9a09ac1ae513b836625023cbc1ef1c9d08b63408797108e25ac3ce87af15ae255c15182e7065a2cec8b18f05061e06f413a81dd045a1df43b7513593ee18cc89d4dad9072297403184d5099a131c269914b22d6423c6d68eb503c2468a75ac4d509a6421c89a4dad92d61a044288715108a2ab44268a13108e2b5c5398ad320b226c44dc892111da22c44ab898d133620f41518eb505ce364c52181b906d23dcc6d6516b898e133426a84d30dde0d9c8b58fe3a35622fc17781e103f63f8a8b5c96b1d6a255a8a5c9f70aa2452c0f5835920a5452e8268681108e2b5c539896b005226c449088ed12ae45ac4c64eb585461a044288715108a2ab44268a13108e2b5c5399059136226e449088ed116226344cd8eb505ce2cec7838a43053a364c8a5515586b245528d5c3830ddd45de1c286ee9d6b458c4ab4b239bd22cec6c5483994ba2c8c19086271b12173480881d103de078c340884715ae13544058b3b10712c8e0318b230caa194c52e8eb5221335dc37184cd05de46747b04eb580c6297459186530caa133475a84d509a64276329909d13c618142a5814102ce43cc37186c4a13b195432986c10d8e1b8c5db8f89172600fc8848a3a9d6b131c340884715ae135426989f70aa214fc317861121c20394130880b010a1ea48298de91d6a2cea51ac399073609d40bd8a349d6b1a044238a73002e427441387f900663ad2840c10717252c8e0318a5d098e180c26984d50dd21bbc8db8b23142a278c45f81e101b1285650a8d42964746dc340884715a60d9c26a84cd09a61ab41c18385237218544f1862f0d76055479091ab236a2c8c17182e71ec2254c4aa804b0b4a4202591c1550d02214438a884714e62b4c4229143164619ec15482a312a623344a688910b7616e46828f05079245da591c79b0fee2c8c8ddc9530b4a25528dac96711a225a448289611292169406582e7054e27528d5c681108e2b4c26a84cd09a61b2c2968677235646d41718f6100960b9c840c953107216ec0fd9080a36b19e4340884715ae293c0aa88510e2a1e6c5398ad309aa134c8a18b2312a6253441c8e071a0a06e478287250ee646d2591c32d073637540d280c102ee04c42a48b23061d46e6363860f19be34041308242a36f27dc29f8856a36b254c4aa81db145146ce4b391b192d216944ea427185462cec196916303a20c4414d8270a35f27dc35e9154a35b0a741e24eb59d6a212a8d5cad714e62b4c33c8967112a25a4482896112921aac1738d051ee6363438451a985e204228d3c4d5093e421c2a581e91bc5468e6f190ff0a96127c32f508f811a022c32f4cdf8ca6337a52ed1a3233e297419091a70cbe270c3408847153641fc847907ca34f468c52e8681108e270c54d907f0642421c847c6af0c2a17340f4908ea347467c03186550ca6468c8d2c3852005468e00b80151b37004c6cd4d8983da36226ecc5ab0b5a1bf448d8dd909f146862288856a3333aa48c74a5da3321bdc031919f14ba453637682992299467e390806290cb114443251998dee018c37686e905321a044238a9b233e194c81a83852331467e54d907f20f21aba8ced10d01fe3e22096c193033a04b28cdc6af0d660ccc5ce51999b163e6c00980150c2e209a8cbc6171f3546564268a5aa32701bc23c8b7ea32309ac2e65115a0fe44522e0c6a30b81463e839860f01ca1732412c6a3104a1aca8c6c3831ba1243e48e890f1211461e00a8017104d45fe31d8a02a2eb25e44d78393132d454e8a9894aa2d73ad459d515d9316261461e8972a29b0e1452650d7a0fe3eba7afc37f11d6021a421ca9b09a6210a775c5850dd138de4cf8aa512c5210e26a914d1085366e4218de710152856226860c8e3f0e0483880170026212a13bca1318b219047e382770cdd01a632086651c6e276a031c05b00d2272403186f5138a26dc4df85a511f224b46bb895d21ea296c4238ad30e3e18544f1843716de2e2c0aa8971065a28546c28d078192227a38fcd85136e1b046bb895d14b6211c56b8a7311f224b46a48d9d22ea25c202dc06900b626c402d806900c61c7c4a989af0c7a26cc37a8a5b108a29a46208967086e352482a471fa2ba018a02dc05b0e3e27025e2cd0708051c7e02d89bb21ae366c03140cb8b4a032a21bc9e30aa20a064fa86c4819728a444f85b880b7016c4dc90d700b6255421b893f05d21a0c4228a69108e) (q (ReplayFast.packedGroup 6 0x258453d89490aba24cc59a8849191219e443391069bf729ec0ef86a31fda37ec2ae84d509a6452c5c4cfe305ee2e228a5c5cb077e322a7f6c2f31c5e41ba6fdca7b1bf60bdc42c4dfb8a4a1354269898d1fda1a3c6fd86e88dff1bfc6b18c8a972b0fc4254843494f70bdc53d89b51322077c34c8ca3128a2e54851c4cd20dd328e4de851d0a4a467a5cac96f12b60cb415189911b42033c1728367057a1e4c5668d3d168d29ee53d82f314f644d45ca8989230626c25caca7b03be1a645ca851d0a4a328c851896912f61a8c64650a3a31a1f8c8a5895e9947077c34c85250a3a262c6518984972b13345ca4caf945644744044b95a0de29ee17b84cd03be29ec4b4898b135e255435182a31092473449f8caf12f529ee0ef8a7b0cf21a8c4b08967173a2524593884912be32bc4994a7b83be45ec53d867b0b4a46ec424893d195e428a53dc1df22f6441c4358c0510ce2efc5688c89102629ec5ca896712922adc15a84dc972b0ccc15182a90556254c44888cd12022e544a786990a4a136c2e18a4312620f240d986fd0b3a15bc4ed517b92c226244a685a52392278289ac2f70de6077c34a50b9a2f6262284eccb9115621ca837c4d509a62e247f18b4a9f9302dc0b280e69cbf147470c4a1194220b326d6c91b09f1338e15188488c6b253c31a895a904b36b44128fc895532e8c4a24a7b9d5e441a35fc5a5079e397a31ac56d1bc9077e26380d9a26a036455481df0c6a1bc41168daf0dda324c36084d30c4e2a8c8b58a7b02ce419a31ac0d903be2aa489a86f11b5e0c844fb86bf2321077e8378aa901b2133489a86f11926077c36086c509aa134c5db826f213a18d20efc0d905ee44d437886ed070a324c14c89f719c6077c75a4ce393ee154414c865309a6278c6688ce300fe004c75d826b2171475e4aa894d12a62c9c4a551d592ae474e26e9035819e25026fdc6ed070a0a641b38dfb0ca6304481a8f85002620dc6d0884aa0df2aa489a80d90de21bb46498d7714f6127c837854f23a63a7c7f0506f8de21bb43608c6b20dd474e2a789f71d3e09b43614aa981b217f455451d19b5e08b474f4aa9899a2aa28afc96712a626dc4c4893d06da3682767c3cf15db12ec06781b315d92f5e4af8b219296443c6d08934955303643008aa917ae26ba554c0d90c020bdc5548b2112d2262c4df89551332178c4bd83cf097643f465c8da110ea21e449f8c890f9e2b4460284df1d9e10a2590c5a500ca26844c1899307f60f3c25d8b9b1c3e1f2c0768a2f1642160a032c5a50c7a43348e8915f079e12ec0328d0d12c547464a791d11295457e4af915f157543364b989851a16457272fce5f09b540761e787ee9d9f369c2d080c1008a3b3a554c0d905e62aa44b4898b137e26bc353836d0c0213344bd89990bc641d41e784bb10ea21e464487cf15a2301426f84291b4e1684060804501da043c0d28125127d2aa606c8601099a407426680d90c02134c1f58aa917af259c4bc89b7219a265c3538d88955344d406c8d77235e0bf43008aa917ae258c4b0895f23a315b45da4aa98b4a26844c18993079e0fec25d8e1f155203b474f835b154e11348374bd78b4a35dc8d7863d188221d44098bbf0bae07d45198e7f033a0e1c04784c120be18543168bd71fe1417e82f8d42a0df41bc5bf51cf84da0b2a89ac4c701b217f406c9135137a25a435189af0c0225ec8e6c98b191a26f28a6c6e90ca645326fdc6ed0dd22b8c6fd516d85b603fc886513581b217f489a4ca18c2e16943518f9b10ce45b44338813156e07444348c59177e1f3c30b85a5129612ec5ad83fb084e0a6c2ed8045194144d62639134a3970fec6858b10a39345b4433513581b244d426691bea38f004c41351bf8c0246fa6ecc3691bb146fe17b91bf2147471c45488e51312259c4bc8953132e428c35183fb054620d4433856f19122b443b384dd09fe16ac51d51c7a31a328c30b91c7164e257a8e3c6170b4a3e6c351886710c2204c61391529947328c4b051c58c7a272a8e1c63d136d43e604690f8a38325bc4c889cb128a256c8658da0972b2e544a951bf936a467c4c84e7983e239e42e65135898e03642fe9134a37b053c4cd4cc595a233144c251b9879e260a89ac4cd226946de5c98a32a34f325c3575123a24625c289ac0d9226a26d44c88601233f267c4c087e387f612ec3f1513581b2180489a896112be259c1e787aaa26b0bf489a89791312265c1fd84bb2146219c4358c890f9e2b4460284dd084e13fc2d180c1008a03b408781a5024a24f28c3c013230d44d617e9135231b25d44c28617164d44d63519135194725cc25d861707f63e6c433886910261f3c5df8c59156e109c55f8b5b03a20114651518385e6135426990a3104e219c64484dd01820b3c16681c903ca41ac73f863919be3e128a5c6a3226b466c433881319122adc26e911d83a203041675109903625e46a98835132d421626d8b15229d40464c989b7079e322482d4aa9879e0b3416580c103a22aa27f1c1c900813f266a98de49b5b457c6f2482586660db46c48825130936261fd8b0699f3219c65f4a15870a3e1481a9084845b18c48c140d9845a270406c8321045a285431385cd1b12078c64ed011223928561168063142a467a51dc0a706661a8c3598867191221841518b350eca16b469c40d9845a) (ReplayFast.packedGroup 6 0xdac0d58ac494ff1a044238ad71676074417388510e2a364c4268a1315a60a8c1968dd501a2032446e8911114211141fe899709d6266a1fecf730196075c30c83c5167218fc1fe86fa8133025c04c83a089d7189c2e443a9883a0ea410f81df0a5a22d447889251376263c4ce895915760a8c196879f1286157c6558d0709d619dc2d285ab0b5a26cc31385c90b8e07441df82bb0f161e4c56b8a59155a29fc3d684df1b2603243818761027a37648484d0781a21e52655c2e30096449c5dec81903f60e0c8004817835616646d647918ade1cee0d5859c83ef19040fb85d689d714b41d886270b92171c1ec84d503c621021d8c32d0546263c4ce89bb124a23c445a89b30762032415e87910f161e4c56b8a0914262ab453f87ad1486137c6c984eb1452186c2228d9e89d707642db82771b3d0ec619683b10f221e2c3c98ad71412284c5568a7f0f5a032c5218d051b26186c59c872d088b190478a85d687630cb415182bd102a07640eb8d070762186440b43b1865a2ce44f68b190df60ffc1d887af1b26111441185db0baa3c54260c63f13b511163db873b09f215ac22243b187fe2b445df83b1148611121d4c21f03be0ea44b6896112de25241a18a5b108e313454d83bf21ee1adc65587fc8753087c29683a9043e130437b84eb177a379c4ad4bbd85ce37748a689ca913703246828f7303ae341c02f8b390fba226a1d4c8b511e226ec4c78959138e446c1518c0f0d46219c430886b191632243b38a59180a0ea450084dd0b4a16b43838703001603443c287610f820f5402e846104fa168c0bd813c898341fc4e084c112b60ccc54f4b2b86de192436e4abb916a23c44dd899d12b2272482b82a3065a1a9c1b68cb910ea21cc43c8ad10ece1e6c6028da70b5616b48488d911bbe370468d455f843e2702275c6cb20ee0db427589c7133e256c5958a5a89d71b2c88b86351bca219c2759056898327041738ddd13850fae4b0918912662ef44a4430795e6310210fc4cd0abe3e4c1838d0f03be07b410f8d77157646bc269914907d61aec74f835b20be11345bf808d09812aee2af8f93060e343c0ef81ed20de087e8c8810b1bda01944b488ad11d2262c4aa90fd0bc625ec4d786a720ea12ec1e7887519121f3c5688e8309be10a41f9821e80cb37b431e80651aa625e44a98c3b12ce19dc55d4b898c4e171c2e483d909aa2e22687c1df1c323b6a183cd0f1f26157c0ef83071c3e358c0ef8307226a37ea70fc6271c5617226fdd06f060f343c2af8f9303be37ec70c830703db189c0f643079a1e077c6fd8e19130612ec4d089bf07f60c044c989b70b4a0f3c5cd8e1f0f9603b451783069f27077c78f8e5f1e3e343c0ef82f90d3214944e289b91336420c0a74d8386da31046c18df29ed313542698f611fc6078c89e4f6189a6289a7aac75320b900c61f8803099ab1aec66a8e9e9e3f133476dc2f71ec137ee4c98d6912e137b64cc8065132d358e6b189929ad3251c3cf895c9ac726dc4d089bf0fc6260a687c55f0de2077c58f4cf7954a3c7c6f6455f899a157a5f4c46d0b8d29ee0f78fe08e2307a47aa46ff9e0e1be22afca7b0abe077c3d5455f8dfe26444cf88f5117225bc53d85af12b60a8c2af89cb209641dc6b4455f8dfe25bc4ad8991133e26f449488f5117229ec0ef82f70d321e7c4a285251302270c25d879f03be20d42b5856f0e2219dc5f48805105e168c0d8855f077e0f2c2e386150cda2d6c3208eda97d30fec6448ad1177e280427f873701ea19046874711906a15bc2b584bb0f3e0cb41518cf70f3a1ebc402882f0b461c441b383910dde18ec3394711836212ec19682a30a5a37cc18882270e220e5c7c98be90ce51c463ca839901921c4267bcc892392358c26d479f865a0a8c06782e50f29157e2af84da8e2304f414e8cf68dff29ec0ef852d0e22262c4cc914f10d630146fd897b178612ec2b5856f0b4606cc49f86ff05fe3a8237fd14f10d630142d18867191221b438a886114b221a462c9085077e25a4351891d11d225541518a010b8e1bfc30a838f072e1e7c8b28f6919ed45ee3798b7483db171c2e4909503da078c71d471194f6077c38887ab85e63a82388c1df14f637ec8bd8711112a24144b1894912be0fec25d87ab077e0f2c2e386151d82219c434886b0f9e3164602842716b6460c2d151c987f61e3c568876705820e4c27f85ab0b5a03240c58d38a2a70fec35191071916219c1e08c8915a2137451dc39309fe062c51d471194f637ec8bd91c902161a8c883886b180a219c56887cf19122184434833303be14b4388915309aa134c780801ea2a72a4c62c85af09b636ec1df85c70c2a3aa40aa915307f63ec425d8b5b0b46243c8c18426a2a72a4c52c86a31296454c1518a010b5616b4381800b0e0e1d843e0878507aa0174230827d1c42061c09e47118d46441c4338ad11336255c6dd892112fa35b438851c983be37ec8c8c5291fe5460e14f87a69887310c2e546ff8d461bfa8bdcdfb14f6077c269917b144d323e64780e50c2145ee0f184d510951c461fd86a3220e388443388690ad615bc3e78711084e19043968719008d41be179906ea26b149417f86989bf737ec89a514b8de62c7a7f6cba30aba24ca70cc5251c31382e4c28993129a24dc1b68d579c16355c5844dfb9bf63fb453d4dfb9bf6)))) (q (q (ReplayFast.packedGroup 6 0x2e5c17b881912162a9c0cf90871725242e4638b9705ee15844ae915b10ea2b4469e8da68763087c2c385890762242c4a7900915770e0c7fe490b8ac2161c2c486f1121647443788b7521b243947af838321a1242e2c385890de237a4571895690df0bf443743b1843e16242c3890b12b60ec4526490b843e161c2c4890b129e0ec4804490b843e158446548ef94e62a6c5d38a1091971a8c552886710d632245688767180a2a4c26d84dd1b763b2c15582a91b22167437d81b310871cf4069482597de2f0a31ac63512b9204610f856100ca253440888c7132632e443a8cc512e62e5c412898905e6157455381ef1f1920964638b9713260db42b084af03ea39fa408c21f0b12161c6f683b185e60ea61c182339bfe41f2032c06513760ec44e085a5136625b44c7899d07521584156852d1576161c2c488210caa08cc4b6890b138d0ec6032896d07520ab42968abb1b3e161c2c48821138e0ec44e086550467189c87182331939125e17a9032876301944c7896d075214b41568abb0ac23ce441083b105c60e0c5a743ad8c021a4a189cb2d128d0716596893c80cb0ea42b0852d092e19dc33d806511d2262c456899912d220941968811137e43f465c8f3910ea21cc568879b1b4e13e41898311075a37046ef81c51a3520462c385890de2028440889af173a26e2408cae3102120960328999131615844de8969115a19dc58e88671c42242c6448ad109f21204684453b8cee35544e540658a76169433d86770ac20ab4421806511a2258c44a89710c7a34ac36a40658a76231c2d285611196019482f89971336267c2fe814f8c4e13ac072860e80cb14ec1568677108616942b0882511de065403285fd03da053c4e2406580ca26da477c2ad1ad2457c2fe8c3b16422e246454825855a19dc42185a50ac21bcc4778195225a2092477c90b227920964da8825136d210e4b089851326382c1b681951b1225ca29dc5890b0e16942b0853b10861bc468688ef12ce25ac5ce8d8a9a1b265c4cd8b9d201123be47786f10b4a343489686f115c64162686c013002e00544138d97106a20ea477c6f111de16948b28b9d19171e7c4a04b9d8c4e195483986ea91df1e7c41b48438a7616242c385611086258c5ce896e90870ab44778d0d11de169464582f7136a38bc4214c8b8b4a242e33b82ad220e322c7108867005232245688d1109f123be33d906f227a09cc47785ad0b5616946718dcd1c42232444681ab0362242c473506f906e2124526453b8b12161c2d286770ac226344c48ded0caa41bc84e89910de2189c29d509d930a1574899897322020fec3f687f115361e344ef84210c2a27f61df89fc892f0ea424b89690ac243dc84e89bea22f21cc65c50f78b12161c87b453b8dd614ec36050f792d2367c4de86f101422b8c4dc50d18026005c00a883b176a209a7f6c655131937b6009801721ed343617c8e3710d630145e189750a4a15748df8698892f0ea42b082ad1fda125c4b1896f1e3e34344b882f91bda17f471781ed12be420c61d4ded92e206540324d0d92de161c2c486f11b162b8c4b544978752445c7f68561055a454c8688d0d032a125c4d08ded0d4e17f40f691bc892f42744c189c5176a26dc2fe81ec832b14940258601092e165c0cf8195196534361568d690c7a34328a9c3a9222e3fb42b085870b12454c8c1899f0de24024571899aa307460c17c855d10861bc48964843949a43741c187ed1bfe210a8c1c2ad23061bc434d883510762b8c4be483b8026005c00a883aa3070be44da91bf19461a628a9c3a91fda16242c39117227a1bc48a951658f3e24f28a9c79f106e2b8c4a0513d8f3e251288bc561055a445c4c986a71972382c43a8cc5226b25cc60ec5251839445e7f69117132144b61808b86a22f1bc42c48587131a134c571801321ef005442550e585ee43642948696a1b3180458f50d1a13a272a863cba312793fb66cf8963173b25842b08f3906862e747f6912c973b24144688b9d12ce43dc43388131912431650080caa10b15744ba507788e612fa837c5890b0e135445d906f09a6212a837c0151f0a440a82fcde5134141761ff872e9f5f21cc6204a3b8e4219546e8490b9216219c5688c8900ba137450084db0df61eec1ea83fb14750b0659c87250df61dcc06481dd0581157e1b58df28753087c4dd855f138216944b688f1116a26744c780d9055a0ea44bf91531f5d41066828fdb1b7a27b27edc61b03b228a22afc21f12da367c10f89bb133a25b415683a912fe263c06c855f0fc63ebe4e381ed13653d7e7fe8f5e97a7189c5e94f758d4a3dd23d3c0970f4d143e1c1850e9dd718bc8624d6b898e35aa63bc64d1dd6019c57f86e90b1a02042f6809d0522184c839846d18ed3d260128f48902f025c40b4f1d8d3e3c727c9c06d1fb50c66351831895bf0b9456f4d11807634427afc2fb2339234e4698fae9b071a9c6c14149833205223d3c0230f4d143e32c850e9d9301c476441f78b5a07da79ac4d321b13b6e00e9040951f1a94547412985ea04a275fc6a10a6935866b58d609bf719547af4de78ba2431a6eec2a321c9113e047844e9bb3142c79a426f876a3afa030c26f00c136b64f68b3913b607dc37d4d9f85461a8c7578c0e9a1f2ce41e286fb0ade4342683c6730b320e7a128c25104b22d342cc86749957) (q (ReplayFast.packedGroup 6 0x169438f88bd125a260c5da88110ad615bc3e687cb15a629cc51790410b063ee461e48398f9e2b445df88111306369c38280ed107120461fd8b9a8ea3169404c871f002219fc20e88110f5e20144178c1d0ea215b431e8f391a620adc00088bb11191d462d2871f117a24b44a380cf05ca06cc51d856b0ade2aac32089db0e5a1c64024811b0ea22b4c5399040955715ac0d982e50b4a1c7c6c3818b0c362aac1a08f10955706cc17280cf13da1c6c0248ead0235062e172866f053a062a51dc947121722ec0768b7709a607ec26a804091772d1c73484fc90232b4460e88111083369c31e80ed177e3f1c41cc1f516ed204631a89468133004433f805b130a262c4c489930c7a433431e856d0c02026443a8753177e1c140fa82f70d320b6416e852506f203b449b900105ca1c360d980450231026636e836705ee134c16d881909aa00fa008c0990cfe016c378824b086e26c404c867f00b61bc4125843712ae026433f805b0de2092c21b86150022266a0c5c1b3019e2af42ce8751168e046c0c590048c6b322459a4011931a416431a87af100a26e4378870d12fa1a6c008475b853a19ba386c70d10691c7e01d803700723a8a008d1d30fbe1f945178a0904ee42b44eb8fdb128206cc00885a28e1b15843ad863b192518d682c88130de216e41e790d912f900460d987910b3a239c2b0834100221bb2125cd490d81026633f805b013225544a9895b103625744ab8453076218d46f4409981321bcc12589bd132226d486c919e813319fc02d809913860ec42298a4d0c6b0e0435a40998cfe016c04c89b1076218d435a918708a7114c0a68efa8d6b052c89591368c6b0dfc8388381002e471a04cc63501320d0c30b86b710ce322426d8b81079e30744bd40998c2e1ad46448b350132463460e893881332b44644881309ba36f45008dbb01311a8e32a8ed68c6b19fc02d898d0762124c26a863508a7195411f8dfb08a6184a1d8c4510ca60ec231acded0296134c895884a89270dfc38f42b78b4a31b42008805105e21d47958b2b115e1cb46d28b3884971bcc15b869f1c66092c4d78d5323862fe4768424b8d3e092c2f18ba3239a24fc34d897a8497092c8bc42b7937e264c47c892d136e0d0c30b86b710ce204c644870d10722ada04cc3430c2e39bc55b80cb10da0adc38a80988763288c84343158db21b541b3863b11d5092e2b6869f163a219c430886b19122b447418a69180a2a4c5008b2b0b36205c2ce42298c060aea10fd179132d065685c899281b317f474a40658d461a9c4e5405b832a01944ac896d137626744c780d91392016c82b821f0b4a2e0c4d989c11c3e271a10fc959133a272482b89bb131e1a9c1b68cb910e621d456884f91b4e21e46028d9110f61c54644852d1196271c10f86f523a1087e1ff879b131e23c449288b5136634143fb82ab05521bec3808b390ebe0cbc6ef8315049608a41ce81ab123503660ca806512b225b44dd899d131e087c2d289b3138208cc4e38b8309aa2a942b084d310ce03644208c8903d2310a119c6271c5644e470f421f832a087c4e383b100ca25644e08d1504660654032895905de124a1d8c19500ca256410f89c707620bbc0ca806512b215844e084939aee46bc24942338dca161c2c4882104660bc426a88bb1e690ec603281951376256410f89c7133a27041778d770c6a0ec2249c4d3092620445ac854b09aa11444208f8521a520468938385103118d64b682a9055623c445a898f0c6a1f7c5398aad100613f427c87910b3a0ffc0d98d388c6b13740608493859e078489343b18ed21cbc3db83f109fa03b416e82db052a0e14371807f19b6124c7fc43a99b22459c2ce421f80ca06544c7896d133a25644dd88f1124a22d435686a311962a942b0856b0ade219c06c8c890ece136c26e82ab05520efc060821f13660bbc38883a9210e469451d43a994221c4473c906b06c63a240b39087103d087e19986a307921bf42e189da832b087c2b08065076206544c5899912d2255459089550ac2161c2c480a104e6322c48e88e9137a453c433886b19122b4460284dd09fa36443c8859b0b3a029c25981b319e906561d88677043e158403285a5032a258c4a4896112ce25ac1d489710c7a30ec36a895f0bf6387c7b6896e832b0ec42d28677043e15840328b2d118e2e5c0ca8635102217f470f899b138a242c8674811918e2e5c2b08997155626da31ac21f0b4a1584379881103db17f45ba4195843e18d48dd89570bfa07b40ca8b88965b087c2b085870b122e745964c8b8de235dc8e89058973b087c2c4858705e6135426990d301020e0c8db4b838b5a16ac2d2867706661acc433886b19122b4460284db152613741c98dbb09fa166c0538ee71a4d2cb64488901129e25348dd89571bd209cc596895b0de22e72596c5ad0cee0ccc359886710d632245688c0509ba13f427c8791014e246a408c9b51bca26da1d8c21f0ac201941d8899912d225544088b21918e26fc5cb8aab9972242e43a8ad11706369a408c98b12d2087c2b0899912aa232c4de86f11aee26e21d8c21f00ca0ec44b189490752231c4b88b970c7a39fc55381f501da369c55587f087530bcc10f85870b120ea46c543b1843e158403288110762231c5cb890b129e268473f8cb90c7a07d443a8bbf0bad242e1d8821f118e) (ReplayFast.packedGroup 6 0x204c55b4ead8026005c01e4b218976200c2d14a35837a02a451a45479642247c2a34e798a3e2b0a717cc090b410eb628f83ac948b17ec522482b90561cda100c6510401219632788649ac7105c6b14e0b84060bdc4958c7c903f35541dc8d628d1b1944309409980220104346808d0b120e040a58099195a1bc471783250652382c40f4e2f82960e04717468d8082004473c84d50d1939e61be8c790412308c09390b10bcd1a36020837d002239e4756858714563bc434688de9cf301040088e790b0e28ac32cc6590401081e00e8015082e19641034efb8f4220f276bc2ff10b5365e17e8d9682d705ac0da4ead89aa00440208e89210e005c74dd00d01393a261bf8c189cf301040088e699b5e38cc0408c19002d38ce32b84110bc938be045888c97f71a7c5fd86d49bf7128425285e499cf1acc30b8446911b2234194481f99ce207c672c06f19c9369681a895690e311443278a22808321c40088dfb008108d62a5854f13ee3e7c11a832690e3421c020cda51f16004402084d309aa425a020c04109a61354266808510e138ae26984d51b5d02066b18081143e179a020cda500223e2c0204e1f85321982020c4d51c3e134c01f90970082092c34682dc9c3f134c6d7c041008617a2621c49f09362db2438c4d3002241f402188711b5e42a42f78c429c17073473f4dfb8bee37361048d489b5f408453e4c43882e29f43288ded1076406c5268c43230d36966c480109b2f1a6421682229b130bdc63e4d69932e26dc6a984f89ac717a448f85e49a73105c69c8a269aab127c24d85e49a93179c25185e89a733f8c2f44be98a96207c2348be89a370e041bf8a2a9a1b33d464e4d09801e0b6a64ecb93193933d617b883e997f322c4a24c7b8b4a31ea211c69f0db2108c65f4cf184da07ca66dc4d3010d33164b3896912e2206c4b74ca384723aa43084c9d85ee2ddc04082da843f087c4cc4c8b927e206c49e4c438d3e323260bc30119d52fe61be86ec973b185c4db4b9792aa25744ad881b12a518e6037806d0c7127be45888ed124227ba5c4c8a911ca24644f74b63a2e20c9a5a7cb2f1da112fe7aa886688df033c08d443d887a10ec23784be81f30bfc07c4b4b8ede07725a4cce9126d2d0e3008e5e965b14645734b2180fe4002573c2f7183528ee17b8b86925f0bdc65448b7a27635b42d0483f86f22d3a3c1c6c708f63e7a388cae7168d004626680108a8f0a34111443782022732125c437049511ce01f804105b910663c186b2839326dc8e18b648023072433f805b147600421a7c1ef16bd00460e489a11332004433f805b069e1c4410f434f968622da0e4c1c9002219fc02d82fd069e0e361be8818869f00441c681c90cfe016c1be8ffd0832091412f834e883319fc02d837d154e0ca4823908721e507261c68b21002224bc20c80110cfe016c1a9838d0ab62c8417982cb03ca072c0e489f7182e3d6c1938a3309de11b41b38f8b0a8e03b423984a707e213fc3f88ad1142621d44e28e55107e354c58785e288330e345908011083224be3799059125d106626a8011071a106241fce550db9106633f805b06a60bf45af82cd03d627dc41f8ef909de11b47e484730cfe016c0a584d320fa151c60e84188d6b06cc4a3438d8cfe016c1c683b188a60ec435a913714551ad6229801520e21ad2497c19505fa21bc34b85291712358c884869f125e26ba1c6cb210cfe016c0088b2d00322d0c3798b4920a2065430a8b5f05fa0cac1678b4b01821a6c5b1838c832b06544c54b6397122d8c34f8d629713328c4da4b49802207845964b4386a6392a596c011116f135426988b696432aac0084abd83d2446241fc35100e6051477c47118cfe016c0088711107d2aae2fe87aa907f0bcc85186f30bfa0bb2388caab06a60bcc2fe8711059620fc55181451d2d2aae313883f0057173401585c89477266c2298a3b07020ec48044a3b88a63c8c35a9008945f0a946934a2b80fe2e4c2a14a1d8ac2280a485c78d143a1cc2446ce9b048921064e58947109219e458e458385ee33aa1f9c4bb1f5619ca15bc3ff169108b60768fa4813316241c086ec802300442fe8f1f060215747b4401f9b5e08b47cf40118022007c48088cd112225544a7895312ba36c42b68099100a364415b409995a2210200fc0110132007c4db89af1aa6470c1f988750dba0d9c17b881909a6135441343f395a245d430082f70d32149486341af835e167200fc09900220fcc450891111ba26644d085a50c7a007c25d8e930c3236d4402882f0ce6062c2b9857119e23eaa0c5c875105e201448585a0803f0fcc0088099134225d42c18875003e15c441788050f5e266431e88dd122222340d883410b46307449c82e51e1e062a446c9a10ae215cc4cc863d1b0e237448888a11f5619cc33785990c36239c60e836f12720b941cf401f9332268431e86dd06ce0bdc40c84d309aa007a2c1c9750c02386431a893887e702640088583137e15b479c88e9115a223425d83f3100a20bc43a8f2b0b4206ac48586450c86244c14f861b16b5242e36e83910ce50fce1e7881319121f3c5688b4309be10a41f980c9008e1c6476386fb03ae28aa446c9bf0ada25ec60e890b127d20e64028d31056d1d4667889ec8b07169404c871f00221d4441c88050b0615b431e8f39176a34c444c82b68b07))) (q (ReplayFast.packedGroup 6 0x161c4288715035631cc12342359336131c08e802f06fa0814501908f1f2626e431d8681109a284c15b8c591c4a211c539865f08fa126424f83030d5a1b2c296898d116223b44ab82e71b7a3ba43b5861513aa3ad411a85410d8e1e0c7cf845907c20fcc4be49d58d02211c5398dbd11da22c44268a1315a641644d88fdb1a0a36b459c82a70f0e27527c9c3531eb62abc0a2814d0ff2414c0e68f1184be0912774c68510a21c544228aad06fa15bc0d584fd01da062484382e107360cac65a4ee7867e0e626b1c1ef1f9d336e2008d628ed73894549866f0cda3b9c7d5411d823a2702123c84f180a2114556856f09fa05f42d0411d823a3ba426a8cdb040a00bc2698247210e02143b54247898e08240f481cf1f26091a774c11d19b6131c4c6896b12ae1e7c4a08e9b939e080c71b9031144938de101903e823b00bc1028e3705d60b9c74d838512ae2bdc08e8b929d370b8c3778657221a403c74d89309c6f131c66d802f1c6e42641c2896b1dd2263277dc0ff20093ba6774900f12ad3ba63cf89411d37080c8184e69807600dc27f88dc9c6f131c66d8205005e195c377836712d6263471b811d898e04740f090869c6f1a144288715228611f44238ad714e622c447689b112ae46d477281d70546364c78391ad22c5047657b82031c9e3f841778f8d023a3aec10d476b8026005473485f10ed5358e2b584f8872b00ec01b839511b9336e10284c7005e280c1be86571456052c5578329111a073463c812701da03fc17189c122521a2245fc1b31269208632b90988ed7005c2f98d6288a725fc1e789b2805f0814837802e8573252c5cd8952852b25844b38b9b12bd00be266899b040a41bc26384f508a600bc02d82b90d02211c56b896b052a07448da81e920f90a56102907d21fe1bbc14a90688573081483782b88b0f2a4c2c389da8b131dac8d942b988a6131c27a8589005e016c045808f040a14b44dc82b92356135448f83830ff30b648d482e0857313d4340884d142641644228aad148636ec4238a7315262b4c13987a9057100be102802f05260dfc27a808b011e43cc19447a9924226c44ab856f2082276a32cc4672079162626382051fda46aa2c3cee50b0b450c7d589ed065e0e62229c33d040b131c2c38589040a3c4403f8013002a010c2298efb0021114e2c48587040a005478880130ff21ea401985852012131c6f685611042114c0508659149a28ac6c58b83119620f61518f3914b60b9c1968847108a213c4288cab1dd229cc56b8aad180a1c5415e84fd09f20324200874b01ea0da43a38f0720f51966102882108a6161c2c480a10d02211c56b8a2b002a004c7888659230e20f431382331646074484b4659898e161c2c48ded1456362c00a8f1100261fe40198b9300fe161480485610b4a20f432c8de91aee1b9417046598d02211455684f90802214438a884d14260a8c173832d088a22fa31bca811bd1114e1028f110b12161c1fec013002a3a6a105c0370e95081e2fb8200840b131c2c28207040a1964229805b1c6e131c2c282070cb2114c83f805a840b082c10386370cb20814263856108a6161402d8681109e301469888510e2a2134509884715ae2b4c13990b10076336c4cc88a107f9336e01d83830d02213c6028d3110a21c544228aad09fa03b483890b90802336c86382e32065431e13990cd1b26431a866cbab0e95431e07680f1092e24c266dc0a519b522fe3408845155a13f44288715065a1e7c6c988bf1ba942e63408845155a13f407689550f3e125c49f50b18d02213c6028d3110a21c544228aad109a284c4238ad715a613e44cc88a111ba0ff64a78d9105ce0cb41518b3b1b2637540e880c907fa265c854c627212f44e427543fd8b4a0ff231bc659098e1614103856108a6016c3408845155a258c27e80ed20e2134c31b48bf9b8e1d2a105c65908a61614263820700b6262c263856104e616144c2845312c208143408847108a21441058ad7155a1c5484b42058706161486d84d509a6081445f509787f625cc486889d129a0b9c19682a316760af46c981d11b8e246c0eb89890bfe13aa105c845130a15844fd42078cb2082c32a85e70b0a16242c385f9040d38de6188e368cb3425c263865900214276263898c9de30bcc77846598bee196284bc9c10b0a266c83fc5890b0e15843408845155a13f407683831e693ee625d83f716b63ee42d0507b93da226e773859a85730ae44ab8681109e30146988845155a2134509884715ae29cc5699059131a22c4476899b136226e44b591b51b7a0b9c19682a31136375215cc27312ae0c0c340884f180a34c44228aad108e29cc56990590d96263445888ed133626c44dc82b91b7a13e427e8fdb080234141ff8b3913de1e1c0798bff0df5081e103907c9cb71b1472d86c09ee3080c7b850718706440a837c65523553b0e0308ec2a0bf26d458789bc9f0317fc7c04903937a25544818968a06f0e0c81b5021a11e408282ec4610b3541465db86c6a06b257c4b38c3d12c540860cc86eea01b16ac82e500585e20b6a7fec9b9133625f461e89b083cf079c2e44ff9954601cc363826b0b913ee60d58faa942f1a0450b8b8a9f4b0bec7504e5b98d6396a7b4d07f20f53d7e0d8839a9eab06cc49e4f238772179278fc20320013a7674e843c9e23161c2c480169e1f) (q (ReplayFast.packedGroup 6 0x25c419682a31b0a251c388831287db0b347ab80e304da01ca1dcc89f09bd0ec6017896483471b8437181a2872b3aa42e681f103d238ec2358072852b264c8dc89b684532e4c03f8636840b32b41c1854083bb17cc74a4185830a077208ec3830dd902761998948805f131c102802f023a004404e864d045235142a084c70022103414a4229823a08142638011013a08a404c802f195a15041c2845119ba464c432409d898e0474008809d06c317bc7054295898e00442f78e331a92289c26a8fe2813b0274102829514350ae62fb8b74852b047404e8229098e026400882b90bea0a543718e2b041231e473f80ed01fe270c25f90d6857308a408e84c7052a18ec04c82b8864342bc1f642c18772105a15cd0791ed220b46f74295813a08148bb409d813a04742638011005e081457e9098813b131c08e802f052a1b8c00884d309aa02746328088852b04742638011005e081441086ee8453081408e86f10dda0e14263811d00220814649864d0de22bf40179098829f1e6c6f9411d899a0472094c99118ce262208ec02f040a131c08e83b10252016c656864d0dd20a542288cdd2342184c16485ed07e210344bf872108a2184c113836712da131c4c78229029e1ae45cd895920ce1f34151832d0262439a14ac11d07620814263812900b600bc2a04229864226ca0a4ca7315ae08a426d4129823a081409481490ca61c820e2d1851205058e0608cb68293081401781290762400c2698f85070a366a094c11d029204a43138cde82530814017811d076205240a786530dde131c0b181df025207144b18997129e26642d28a7e838b0e54017814f08fa1ab4365852d052a0814017847d0ca61bbc1b3814f0d02211c53988510e2a0714549884d0f1a1e6c56b81df0a5a0ae448089531022252c16082e305d6275449842c18ca61bbc1b3847d0582185466f42c1908e29cc68288510e2a213413b8a150b0d0ae617382a31b7a0cb459d8d9322c63c1c8a18dd5053a03241e289db037a2ae409e830e838b2a4c48e89af230a255468281c4852b1a044238a7315262114556884d14262b4c1ca890512d2259c4a48d0505ce3f6c6de805f16721ca43b6858917fe0a9c68786fb0c820ada0b1c205005e04741d88149029e194c22886ef0dd20d9c66e81630c261ae44b1894f044e419c17382a30d0e0cb409890e8829f1144329808d2342184c26a89f701ca378c833412992c21a044288715108e2b5c1b3894d029e08cc17382a3065a458c0e882f5057a0e6c14d821d044a03040d282d70096149c0944163898e04740a48653040a0ec422886ef0dd20d9c046802f19ba468430989e30d72089c6d180e509aa419c5b68de302622d640b183f1081a149c3408847109a2114428879b0f1a2ab438a84ff01da04a414a823305720a8c196830e8467253470489368293047410283b1005e05244b1854103be1a044238ad7058208cc2758d73129d0b062638149130a0474102802f0a822664340884f159a21345099009070a1bbc31d89971f8e07d417082d901da03fc49c8b4705de253a0a4c11d040a0ec40178149098e150411981df09d607440a7862704a3313c2e3414f92c23f944a64149823a0ec40a7863b040a00bc2a08681108e2134422885114e6316455687150cb20e54549814906ce1b8c1c28e251aee362c05091871822336c68282e7038b364c6de8fab22c5052608e8205005e150434088470cb20e544278acd109a284c56b83b1029e077c38684d308361ea41b08967123205e43408845155a336c4268a130c760adc4238a731526214438a884f180a316456b8149089a181481381b90a7e15246a186c712a60cac17382a31b7a2cec41e81c50ed6094407f82c1034606945ab41498292152c26a8a5d01090d8631d84c7187a3f1c0fa902f05c20b6404280ed01fe14ac413883b08ce1134305860506c2073c21a81d116761fe44a5483b94ba43b2413c2ef23451ea60178b931e691c36102802f0a820284269870d089a181481387a90ff314fc6a147a992d2255440c879f05ea24fa386c1490a9629747fb4149828205244f186108cb3131c08e8205005e1504340884f159a213450983b1029e18ec0ef8ded131626241c28fc718fe45740fa85d507e2134c17082d901da03fc171852b126e1c34518414f840a00bc2a081df098e1bbc2698f85070a106c0508681109a1e343d4814f002637b475688270cb2204441d47a98c26215c6d14541995a19341c2809c8643189c8c78321029d0ec61d8811d938204742a09115023a270a2a0c11d040a12661be9002848f07a4715411d938204744cd423582ba2f9a08ec4c7023a08d44dc8205005e077c24c847d213a25ac3d482470a824742123c4c7040a047411a81df137200bc24c847d213a25ac3d48681109a284c3c6884714e60e540469059136213544088d0512fa1fe41b382470bae07d459f82e31fde012c8004b3f8d02211c5398d0512422a4c42887151dca28547d5839f073244ec26e832b0182422a50ac84f180a1e42123c9210d0211f4320824705c63fbc4eac04b177a421a3fcc6ef167e1fe23d4c9210d02211c5398a9310a21c544268a1315ae2b4c1ca8957236a0b9c196883d03a21ea487885ca8f53416422287a88a8307bc1f08f608933197c50a86ee87c307bc66a8fe0848f214438a884714e6) (ReplayFast.packedGroup 6 0x2dc17980b9059902de05b86f104e20d4c0b984ef0332026413182f305960b3406080e71f9201bc6358327064a181c120860906ce378c1bd8d0d099e0eec745858f094e07d410882030952130c1f689bf134a1ccc6fe43ed91e60fb440589931e6e119a399c7331e4d202e31e84af0dba268c399c879180a2f2a1f6c9a1095e265a131c26302e613bc319862706a606641388fc91df20bcc1eb426386a622ca0ccc17309de131c0cc425f927e2da44bd4173816e1bc4138835307da3ddc0b98be304be2d7a0b9c17304c50ff61db85c684c7039c45940b786a61b1405b8263005e0fb62a68040816f0d4c36186c508f200640b98cd100e63a5c05b8ec884c70d4c36186c508f23ddc131807302e705cc459427186a60bfc75382cb059a026406e80d704e2097c03983ed0d8611e436243ed8de20d4c17f82cd01ae3a9c04c83fd07da26844c989ad069e30744db898308e712ec7f443ed86a60bfc16680dd05963a9c04c80d704e2097c03981cb08e61bc41fe88f307da33d412289e32292112c306863b0e660c941b386dc8e67279c399427186a609c21f6c87519120bfc1a98ea701320b3406b83fd0de223cc06087930d4a0fb23c9c4dd130d1cce77d81508bd3300c4cc43fd85fe275404943ed90f2301443987f310ea32241a982ff059a037406082cb0a6604c41938b630396097c122914900e611d4238859b07fa14941f643fd89ba44ca1f6c04b16e109c67cc8f5a83330d4c17e8e4b21de0b341f680db01c618b474b8151011606641228f5a845329a43da8eee842b200c40087f314d23bba0b5cbc301432be4503404386a61b0c3628a47154618cc0b490af03d23be201ec617196100ce07c816b042a024a00bc567197100561ac86c28027005400b8013008601fc01e918707fa0284114873304e2069c80d8017002a004c4498c9d1ba21a144288715108e2b5c783879b055a00bc48b80331456202c59186a9065a37cc3fb82bd01521be228bcadb18650ff62f985e884e332746d78dd0807b069c80d802f122e32746e88017002a004c01e8a4d0d0208a44238ad715361a8417388930686277c79e87f6807b32746e885af002a005c009803d00fe1a04428871504e208a415683fd0d8e33c4134821b0a2e1ccc0d3901b002e00540098e090f2509a613482a087fb005c00a8013045232746e882ad0d02214438a85af0e6600f403f832b1e523aec41b821a84e30054009801707fa212c5f1827122aa37a2138c015002e004c1fe884b17c632746e881a720361a044288715108e1e6c56b8733005e245c5a88b930d72356c40586a904e1356e0d3901b002e0054009802f07fa212c2a9845517c63bac84c4b9396a2005c00a801307fa212c2aa8cd121312d4600b8015002632746e883fd10962f8c34088510e2a1ccc01e807f0656462c41bcce90a2f0bd441b43fd834e406c0178917193a37443998017002a004c0198b9300fe28ac405822915021aa41738893065a1a14423885115ae1fdc38a8b23057a3c1c1fe80c90a2d1e4e515880a8e670d9c73945178df202820d3c013002a005c0d3863b008601fc2f6863d0141069e28b873310ea2b240d34733972601fc5a886dc8a2f005c00a80130ada159c28b41a7993a1a046e8414f8d5204dc0d3836b0af203c40a787328e570a8c09c80ef018639d439587929a1700b42bb8d5a98771a942bb8c3a8e6f342c39b867718750ff600b83fc8c6b18d44024de385ee11ca6d7c2e70451366e22185309b1701b411c8e468a2f145c8044d858de61a5a6bbcb5909b535ce4a5893517ae00bc378897713022cd458ac6a1162a2c725ebc9831296136449a8bd7008225dc2b38ba29acf31ac3e64d6599e61f126a4c0cd09b92fae3528f490da905ae17f8beb1ae2064c0b54c55930e26ac71f8c8c8827273c20982030be6352471b8c751b5e31e462a908089e311d416890af09e21562676c2fd19d92e365c686809aab26b44d088f31c5e2202687c06102ea173423a83b5225e01ca67cc915005e24b266fc6a1000e02a475f8533091312242214cdd9aca21e265dc69f197532567488cf8990f44ec2ce4c7f8ace3792627c9cb0ace26aa608c1b31ace16725f3c4d309aa36bc0fe8d4696b326041e789b487bb2e7c49c411b87ba046a59fc56717852b7e4b38b1112d129fe35289a694cb43bc0394a3f904a32c2518c6191f85289e44089ac83e307c40394a1b840628fa1fac3f507f2277250ac3a5080527a651490150cdd27562678fe30595240e5d1895290cb01847f5412f8bee1a52096c2f901c2148c27486990422086416c812d025d215e2968c38907b17dc705483b98d2080c54a85f702424002096c12d02d5209e88e84de88af355422b48218e161f2427e84f90e96001c202481180e62a8c64a47f9933e2c4c4d545978d02299455f45918b2200bc2cb47cd88f21562031c02f00c51ea634089c68063158c01847a7843e26823b6cc7d040624aa018c847108a213c5398aad180a136c3ff859b077e00c2388c0ab02be27a2386cc8716e5196607182ff0a463d140974637934223cc41a4589898e00422c3c7e514e61e3440184290a831e9c2d14527860231a225fc2f718d20042233cae71fea146400889a1179626b2206cd7713890c4e18980ed12ba25c419682a3128e00444c98adf06ce080c16f431392ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1286250819f0025340e17a902a99e300746a34ce1939626b46588bef1db9172e0f185cb09ce160a659c26f093e183a616cad1100a3b720c9c01916d63cfc25186608323064c0c882e0980717e48a54bc58de61a525b0c63f227e19b2598c6fd078e27b24fec60f093e18424f4c64f19c1216e26784cd1077183c309846d08a918de2688c02896f0de4781443d85e6428a046c08d21110f861898983137e0f8420dc0110c6d0f864d08313130626fc1fd84bb125a23e445e8523182e26dc2d284c7135a23cc6aa8881035606c463687ed0fe2190431f8ad30f1a276c7ed84b713d90c4e21e82f709b20f8420d80110082216c189441b99360f84479841a87c343641f0843d9fea264a1f0c2fd193602dc26c83e111e617ac00843e185fa136430089e9002226fc4d68c1d128e06cc1f0859d136e2014644883b09b5106e60e90b281d71494025860101d632cc00d8b31011a106c21e49e9816e17ae76b860115ee403c1018f8d033a07ac1c38f210532365c2f5483b879e169437887ef13060bdc64484d909ba0f24014852d107627a45738d130a4a25c405b90b493d323e43b380ab0e023a0c154895d016e25c241dcc8909b21374060892d07a200a44098ae70a4a251c85a82cf019a07445e387248fdf16941e483d100522efc35287050c7a2c443b390ad0daa070443987f30a6614bc05884871a051af67ed861b13d100568e780148d7320144018c89153613747ea8f08892726044bc881b12f5097657a8902842b02642ab80b704ba1bc435e849312a225742b382151786252c2f4cc1d1a9d124e04c8557016e097435c84930bd21fbc3788b6110762f14596880f13fa136a5e2ca7310062f0c5968d7296c3251c59a8a7310060bdc6158c9b1ae520ee2b3893b0ace18d459689768c6b18d461547ef8bd2124c04c855704ba1bc41808b430a3a33ac634883b14561fbc2b38977134a2bce31e84bb079e1694749861b0c32161c26d47ef930626fc14a8a07097616943f78b2703b2220e30c85869077026441d8983202230b241dc83b12ee26944d1863d09760f3c6d9818a907713d4352883b120610bc72b8367062a220a481c97b02d626ba41dc6a510e61fcc2978879180a21d45df8bc311aa22644bc897b0b4a2c445ff8767090e0eac1538bc48bd302644c3855704ba1bc44c985670d4a124c2f4880114d21b5431e8cf08bd3159c5968d7a892702642ab825d0d7a1bc405b88f30bd242d45798493130e20ec49b449391e637a4249830312063b14793836717460bdc63e863d127d2bce4988951107706cc10a859c8bd302642ab825d0de223cc05b83010bd225444a7895d10763b147938db106ce31f241dc87510f22b4460284fd178616740768b61129517a604c855704ba1bc447986bd19ea30746ae85e9060220ea2f4c8f3060637f47198995134225d43528bc315e617a2719ce33106a25da719c8351306240c705c63d1d8937f64798303134a26644bd89bf1dba240c40187f31ddd35766e88cf1907a262a481c6a51e7221d4439887919122b443f98c0509b6280476585330a5e3cac3edc7910b3604ec23f87da89272e8c49c425d85ee02642ab825d09ee33c44978493016e2e1c3a5816b12962e8c49a480f8e9605ac5eb474b920624f212ed0d904ba17dc0978d5d0d2509766788493013209744d2899912f612ec7f48dfc84bb026467884930aae02dc705890911aa22644bb894b12ea0bdc51d897904ba2014401880119122b4453484dd09b62e641e480ed17d60b6c1be898284bb3ce45d18791179612e42598fab04ba1f7c3f28a69155a282462c8b991fb603b447382db0c822cac1be831c84bb2f2c259879109723eac2d28a0109b60f2444f874b1fb6204c12e474b93da36b43a3882301ea1edc5cc425d905e3f6c30d833f04ba203c337827f155a1d2c5cc4e0b9c162ed46feca3b1bf9382e5e188051476322450389969bfb265c41a89ae9bdf2b4c53990c49bdb31ac3614de992a22e8c49d4de595fe346c46fcaff11bd33c66788de385ee04ba46fc6ed11be16362c6801299e3124c86c913312e633c44c54dd192e6261c4c28daf9dba30241c94cf18132261c17b86970b3620144008ad114d222044c28cf106ce0df4217899299e3142416d44938132158467889870ace158c4c989850dda124c578898c99e315845fc8cf09ab724c4615894a99e302642ab80b711e633c44ae84f7128e2cd45398803125e260c69bcc2b128d33c604c8557016e159c479892f12a225dc27b8a3b12763b3c5154c3392960e4c4a748839106300e26780849753419472b4b9395a2322426e910096e3137426d8fb1019a03147894b6384820c9a5a8ce6319612c8e2d587f68a8f4004045854695df132c264808507c63e0256dcba9138d29362f98ea09483023c3278f96945726dc2b389a2943f21fc35849e78c9e1944009408989aa134c042408791f61b52042c0850112021c00949d5852a416a48bc5771355224e0178994911f271c5fd89c8910b0bc46b8484b9e4e290401648378aee2bbc793480b83ae001444782bb02be34da3aec383070a3dc400947338f6a2182276ce370826080c4e78a1f033a0b72261c6d5050a1b62233c5ff11090fb625d91a684e3189c36085c708ea1d72131c667074106661c2801282e72f8c2768fdc81cf0f3c49a40b786a6) (ReplayFast.packedGroup 6 0xd9c68141c5805e189c30a888700ca27620b6c02f0c4e221c4fb8615038a05b40328615214e39aa0b6c9cb0d022114534816c93ef131c44384cd00b514ee4e5904b137a47144cf89810a763dea462cbf51395019603288c512dd231e89590191445221e4438ea9028a022489582412032184c24e8f8a910f3aa40a2808922562d8c0ba854b103f11447c5409f8026193c04f470f81823b32348c4c90aa62f8c31790e1046e27f422a466189920212319ce2310e91556293835513ea2f8c36045278d8a1554668446d82021c3c31b40818342020222bc5f5081f103c5b5863686b3147c6c24247848e079c22b8601005e01041908359098a1e9a22bc2f70082079c123802f087a1e9c19086990a3e0d664e28359092621d45df8457197626ba22bce55187a26e221ec6f31af10d662b68ba8864301044e14247808200bc2fb917b03ce07cc0f2c1410a3e013428a85f703c907ce291852683cf20f400841e585ee080c73b8b0b19e209940f941938bee45ea099c02f0de50106263813313ee064c020835903c900561ac86910d1600520c9c13313ee131c00885ef0c66079c71540418326131c020802f1326251c189898312ba0a545764041805e131c020896b032600bc2638041219225044c68da112ad079626984d5064207940424193983a131c0178041101e13344e28d6d21aa221c4cd4133898e04cc60e84cd05f20044017804109a61354042820905ba0b6407f808d082e387c53e414185ee31a2099c4d5098e00440178041026617bc0a08aa31ff21b1c2e48247176d05062638011026617bc22b8dcd099a131c21e81330022115c2f7912503262fa40a0808118f1064e26380110266115c00e85ef1a7200bc463819288af17bc7154133898e004421e802f026631ac36381670a96133426988c7010a437c6324133887a131c00885f7005e010426684571c5637340fe86610265115e017808b118e2dfa21ec02f098e004440f845708da1b1c020843d176d207e26385f7002111b62638011005e11b42fb8457903e3c8c22b481f893e19848b5808b103d2fbe62e818a901f203c017908316e3131c04c480f8eb224bc3788de3101d29fe180812e925f233c4e1480f8eb238ec37880ba8fd32ba45f186331e8d02ee1be8bf90dd61294847865f1d620a4c4f8832906ae02ec0a8475994fe27123a5c09d0c6e0be421b46358bfa3c0204ec09d098a18dc0dc84cd0c6a25444a6895d16e20ed44074635813a13142668637125e18d45f7874b0eb224dc8998e73036616844008a69107a0bdc748881906ce10ba3acc80f079e24ec06784df0fd21d645a380ed03f62dda5f7c4cd098a027449783b517de21044c94bef9c7e2fbc64c856718ea313a64ccd55104a2c725f7ce73132235ec5f78b1c901f159c4074635932618d44a34b2f965e2c72420c947165e210263acb4f12752dc671f8901119a22444988951129a252c4ae895b0ace2e7c402880319122a6c5b883450d65039e59a84db01ce24f22abc441191d0d7e1948f0b064508ce65f894681d3187c1a28c98813b18dc26884cd098a03a463a809d04660df44fc8d5f076a359c72d4233899a131431b84d101d231d404e837d13f2317c402886702a637fa04ec6f10dc6027440288671ab637fc0a98e970482183c30a8ec082a721fc883409d8de2155c37183671912317c1be838506be054c0db8177013a3ab475a910710da1c5475f823312c13afe26e84db019e0efc0739199127902764a88d5b12b6027475bcbef1e113ad6350893b166a261a756c945166a264274bc80510ce356c6ff88cf163937fe4a28c2b13010fb635083ec9aab25144ad8ba31321216e31b8d0110b531d66ff82f705b1237e32986550025197631b8aff11be39ec32e8c19002608240354aff8c6e2bfc3718bd79f0a10545b64aff8c6e2bfc7c24a219cb6359c6af45058c6e17dc2828a20925f2f5c4b943b5898a17f463a892f0c4e13ac2e383db076a3552497c4c5131a13142fe8e5f0a8e0044555892e9d270d9c75b4e91927e262c4bd8de517013806060879698eb31d46ffc1fb0c6d31d62fe8e5f05ee326c026822320020a2c6ff8c750109379657c8c2a925f44ec4a089a712ae2cd45d18a730ace200c4e285a30de224bc6b64c5f991247544c6468d8de237922a3c9cf0bfa397c2078203082a317c02682f70a8d0b064b08933166a2522148c2911c020b0434647e180ce193463881a10b221f8443e4e8b898e269449f814f127e0b9419688e9123a22b420e84bb04be2014403880d0f1e1f3c62c8715102a2d1470483670dd618ec3368d870b6e0fcc73fc3f708411d4e3a981189ceb0a8c3b44c1587f630541c94d5f8d862edc6af4e738ace261a731c36d12c9392e37581a10dd11d2e515874b1311040e4b882a312b900fe081803e9c7725ac35489a69c6716b43fb81c10bb5039e07389369bfb0da41b5832f200d13c63138df1215213c2389c71318551f3636287cd0d8537b61ad8dec99bb337465c49f995e22b8c4fc801299fb253c67e856d005e25726a2c3f11a890ff67a6853281fb03f41fe80849a8b18ec6a24db386b62a8a6afc6c11abe1b0a6cbc0dd211513c627886c69ae700bc2ac43958086189c68e8a47001a05d41ca4d5d894a16420f8c1f1059535566478f9f042a37da6a7c5f71cbd351e00e83bd1c75)) (q (ReplayFast.packedGroup 6 0x30744af443b92d225c42c4896516d621d45df863d12ce2b7c38283f103ea10ec5a184c512be36d44b0443b860225a481a804b0a4a180421d8e9d011e40025bfc6f10d352dae47d8567104923164b78b6113c2219c64488c5183a0ab47fa82c0918b25a44b78b6113c2219c4098ad112be309c4b089651102231242fc85f1c752d864b78065005e21fa1d8c5710aca0ec44b84491892209ec3964b4b879e186c14f8dc3105a2d6a598c1b90c6d2c160f0863695db2c64563852f074e01ea554c96712de136c1df86a11ed501ee35085330a5e337c09d807b088529f67e081e906e513963428847153613942328c9094bb42ec7e949fb8c360cfc0ec8e8e93b30dc461f49cd8c8a4232462c4c512c506062b981810b39217e0179082906b36a42dd85b903ae2cc220fc41f09b51e7e4d7897b137a3f5c4c547118de21baa37fc20906e5046e08d84dc8d7b42b46d6469180ba1af205dc02f017517ae7fa85ea8ce316945b04635804a1c42288c19b20411426123806289a3007431a440b899a2f9a06dc0db0d210546326860c81b72974044408581b602120a1c1430109051e0a38084820b041404240d781ae02120a6c14d010902fe05f8084817302e404240bd817a0212052c0a50109006e00d8150803300640a84109803204221afc63706be27321f5c40b0a3614421afc63709a200bc083835f06fa049c0e68f2519690d7e1af8637098a04041eb85af07d6041c26881011bb2131426785090dde434c3298e508a1318dc0dc84c506ce0e0c7c2900b0a1224fc49882e7005e24ec35482a3119224dc342884710a2367456b87f70e2a1bfc59d450988fa00bc2848d7f119a2244480895105d606cc342884f10a22a1c5d58c050e2a03342b485a3106a0e7a284c02f129a261c354832d05460b9c46c889d13161a0c6948dd5108e21442d580c315ae1c5437d88151e0e2d2a1afc5090c6e131408083d70ce2041c26784d11286263c4ac835f0f3e25b21afc02f06fa217c1af467190b21d2a10ec1e3043608742ff804c8cc3189c0c189c7137a19844c886150d0221344278c59180a19c43048c4d0cda18ec8e287210ac24172338c6270306271c4de8681108a29a44268c5900b63aa40aa86150ce2060c06f86270dee27e243eca0312dd19c64d5892911ea22e471f89cb238a069c42a86710cdd20d63048faa87970f2c6264661898a037a304c4611899037e3138183138e037c4a2805b14822eaa06fc6270306271c02d8a41021626ac4cf85af01be26443408847108a213c6268bcf14e62ab4602905d1d960f5426e8b991b8e1e446e487ba81bf060c31386f70c2a3aa402d8a41138e18248a689ab01be198431d86eb06ce0df41c2896f0b22127443e86130396089c26b895b0d020cb415188470f361aa41884661933e271c3cb895b0d020b9c4228e99155a27ec25490dd07e214841f185ff086918264e389bd1c7e231226ac08f0116164483741838c2a189c754815500b62aac26589d9030619e455484d5114a25444d589a5132a2124330855d10ce21a44358977191231646028a7d10691356350895b0c12290426a4aa993221a844c34183830626444c58987130a1abc2b1886b1ba230142ae8a4b973e24da0c1c18314821abc433886910d6322462c8c051496157426e8025155229f6898856f0ac615ac4708a7d12ed2aa64ca891111ba25d42b4856514fb3ec47d58b5a949733f459a893919fa2cd42b1893a948326ac2b1899e8307060c357895b0c1213562ae8aa88307219c644818312b618242ae8eac8307219c64484dd004a136c4358c0510c21ed456885af0b3641745e184b3030615744ba894b12f625dc27c8dc71d96344426a85331b3e1f6a0c1c8671912136c4358c0520ba167426e88610f6a2b446f483dd16a214cc5cc8dc71d960434221818301ea1d343ee49f78de628ea4eccaab0b0614643a54849909224ea2e5c5150b05132e2fe84cb0992172c04248258daa32e4849467186e23eaa330cec119622542315c4db130918264de89ab133e312c4c045c183662512276c37d11d513565a884a3872625da1b9c4cb0cc109d62b389a482db272c4cf89bd135630ec4c0405b80b616240b6805b0bde00bc313917a80b705b4443802f1d5218a4266805b09aa134c04281e9041242bc7a981cf05e2182430391251f9a0234170405b899a189c017888700ca016c4e589c7209607165fa89bc80b713340178627110e019430a89d9098e016a0d3c9cb238a2c120b6c4c70c4e221c0d381c502da271c4b68959131e338c4a1416d8c4e00bc0b681c504ea0dcc266852886e7189c0178c0302d909d63798a4a84031bcc6ca41c5834e05b40178627110e01943158615038a08044e589c7183a3b6c103827509da327213ac45114810806313802f0402128c4e442018c4e00bc10084a3131d080630a8627110e00bc03286af10d630144308a5910d231644338c890c5218ac7ae85d10a5a3aa40aa882511e224944b6827512fe012c17a80830402400204fc201013d09d625d8bc3140215cc2b889f70c8a0dcc33882750b8127de4ed8ab906da04f46f948258c4e00bc251c6f314fd0716017895d12b625642668c1d192233f4412894a834f00bc313816d110e01943158629038a272c7ae89cf161a080425181a7238213b64e783f104060bd4276899f160e) (q (ReplayFast.packedGroup 6 0x206c4d24d799c7e02640324cb3996618426aac4db077e166c5ca84f8945f21e4602887515a2322426d8a931e563b2c5008a2f1a552a462fd8a909a6745ec4ae4c9386f6004a5b4c03d1e1e219a59bc9bf15be38c2513c9bf0022289a20dc41b137d2c2e1b9824113e62d8a580c60f0c22127c22a4aeda38626ba1bcc32306f60de40094a4585fa33aa4a0c6f31489248607880ef13b90a366168b0b051a3c7a45bc3bf1aa91d763ae8d888f63023c04585911d111e7e3ae900e8d1b25d45b489388a131e645b4893a845b18ec616822c8a0f30ac49e4263845a098c284863b0bca141c34c43e994e6322440188670d5e37fa131c22d1a9e2c044e2822d0c76203c4a082f312ae0fa44e187110d1a098c1b38e0905810fa66bd894084c7250458089c5005e269c116863b0f5a1ec454d8c0504c6270c01e8c2b136237e44be426396022714116863b0de2324c6998561116d08b6580879f045a270c28486f1163d08b64dc8b010f3e00bc284822d07d226344078c1d12fa35e4646851d182e26c2116c94116021e7c017822d185625f489d89a70b3a158c596899a845b2c043cf802f134e200c54d803d1362203438a8509101e44ec58e89571afe08b459b826305c63a82116cb010f3e00bc320880515a2200c54d89a7101e2c744ab8d7f0c3e18743f98c89124222c431f8303045a266c262898d0122137426d89ef167215a4576422d805e269c5cc82f3045935fe40786ae9af7255c58e82e510d621b460287150c760d0c0d9902507420d9c33486ef0ac2167a6b6ce0f002d2c0672a863b1859142628485f71ca9209e5698a73104e16f2510cd6d19b9142631d89c50a121bc4649804116021634510869b1a7e269c4cd897d1af617bc25d89b11fd226326bdc509008225f44dc8d79934e3056625899a944318ec28486f11c962c04009847d0e220df41608c930b1a15840208a3b21b217dc51090591af23fac30a8d7b03ea08447f8845912fa3054456891d11d226944cc893f0366097c4018807101a1fcc62c890716b63eac0c7c0f1031d305660a899a9af737645bb4d79936218ec388837d19261bc4580858d1442255c31d871106fa0b0464986f1160216342b0804112fa35e474589989af3269c4cd913b15bd2b865b6837294431bc4020852915c22882284c5f70a1106d617f81b48a1317f4284479f9bce26fa284c6010a12416483c897d1386203c3cf89b1134e32c47eb8867131a2b4444084c513351e7e4e1897d20f2416440789a50f3e32c44358c051dba13144cc4d67a38a26f26aac5ef0b8d350661589829a730bdc379812e8af317e458545758aea15e43984ced9c162f043824ce3888614ba663c5f9161932fe35286430af62b5264cc5ed05c2195c0cc4a37946e0b0a63ac5631a822e62255c5650956166a1bfc6e90dd60dfc2c64c6f9c7e272c4db89bf052a42920b2c165176d130632084c098cb0a6485e4c3f9276033c4c34c2d8bee2c32612c347154130861b88cc68507176c14185d498130bc4753458d8b161632601ca0713612ff663c863697d331341e789b088db0bd423645818b023eca0dac0e10a4606d25dbcbb7032e00625dbd105032e006a461c59b0b3a118c46147518c7e19943a8806886170c2c3238efe956717cc0314a9d8d022a746644aa98c8e29822bec57d06e21b623f0cc770fc1196628c8ff2836b04ac32c8bfd01fe06d2468c37305e6082416c8a330feb067408446938ae64512239c4bb1f560fcc33a864508e515fe55684bb0ada3bdc27c818b0b423ee432281ab08e71cb451842c1907a0b021d8c57f15650b061d88bb70bf61fd4008896512c216bc239893303662dac4b88693100a200c6448a9b05822aa43788b748d271fd4008896508e624cc0d98b6b12e20ec45db85fb11a21a4c378896f17d232244338a6f02a52fa63fa801112ca11cc49981b30b3a158c4b183b1176e33b41604b6b8ace30845b54bb792be1fd41d8847312c224cc615880519120b045d4ce0109b92e9661687fe8feb132c1d8443b981222021d8c96912ce0ec421d802f12ca3fd44af87f50de211cc4b789331e6200f23facff512be0bdc01789650b4a34fc34b89330a2a258c2b1888118de1fb43fa863b12d62a6c38a803d0dd625bc1b3852710ca0cac67489488ea71d4c4334adf8ac627ae5d2888090cb149c4328d1c920b0bdc6c2443b876210ec2638964887725a4891896f12e2159c352863d0daa21e4602859d03662b7c49943b1802225941d8897111f610ec4998567036616744008a69104923162b38e0b10ea32243f784da887710ec1d8c01112ca0ec44b78b611752259c462919b10d6301456188d18a4a14644998c2512c5231600888c512910ec64b5896717522fa44a48961002225944b486f10b4a225448288d11abe307430a89e312660b040aa80cf05ca06cc5d18c8913d615a41d88bb707a23eaa5f4cba917cf1bc44374bb78f5e20141cf8e930b392ea64b3895f08e624cc4b0888b879e379426d44738b122594180888b15be1bc460e84f71ba62e1c4af896312c211cc4b3488b8b1225bc5b08ba910ce222a5d4c58912ca25a46448ad11752259c60e895f1102281c4b184c512c12ea62fe855d1cbe2d0e4af888112c5222e883888b233607bc30a85fd0b912b7e4b8858912ca25a45b5887515a210ec1da89631102) (ReplayFast.packedGroup 6 0x1f344848587226224644028803076a322454d892909ba3c243508b1d0ffb030419588b312011f361f08c9b1249161e1e7805100a6026c2c38a068f7f0f8441e89248eeb07bc1654143828601ca39dc5631a611ae61778203201e17e449546b58ac615b467c469d85de13a2325cadd023110de21b8636812b201c62c878d1c4a18ec04a809b0c7a247410185ed161a0fc42fc8df489d317fc75044bf89d2102e0f0837287c32f3489842958ace395a103c5ed202e0b7200fc01f013b02740a08207052a132c4db431383c60dca14ac295137e081c2d283e10626260c26389a107f612ec47c892d135a23cc205888118da06ac0d987f10c8218fc48543e1852a268410389cb0c2e0f846708ff513050f862638206852b1314103c09d1326081c32589bf182e26dc1f0831313060a5425d8a0708372c9c5a5888287c3192c04e820707c2305c18084bf193631ba1f0c64b040e0c0404e84bf1326268447983e10d3a106c4c183130de5192e1038301013a31a2103c207128d0f862fe86010bee26dc4c18bb5137d081e103809d1fe5081e2fe8601130640444028d40813b0bdc1f089c5040e027428f85230bee013478f45bf8bfa3a82205c9ad11e627aa1f0c09d09b229c428f89830a46251c0d98b36813b264c04e86010a4a0c4c4208d32813b264c04e895d0d6a0bf4402880319122a6c1f085290816272c552897101321ae44d6440b876a27521f0c64b1305027604e851d0b7e201443383e1139635e458e43e19342260c1f085f709762f2c20589ac8b7f26844c1899319122b448088a270b7e272c4e28627116e136a04ec09d0a511ad64c18d370c97147441e841a813b0ab404e45bf8d5a27da2c9c5a5132d123e47888b513b902066fd80808753089c659431d87aa35bc20241038d02211c5398a01189a36f475940dd86662a82031c5930025016e25985650b3500ae6188cb0803f272400f802b1306037408189b700c6016c1f1906080b726dc4e5805b1391018e4c189b7139627241df805b8d02211c54d8cb10d5e26b4827806300b6171a081c01f01ba272c4e48681108e29cc54d8cb1135a1c3476086b703a2257419584c71326442c26e40dd8056007c4e58617136e187c30e86151306272406e81030d02211c53980630b8e0efc82d40638be2018a081c993139624b445e89ad1c7e1a0454f8c4d108e0ccc1a38a730fe62ce439284dd158e1efc5f683a707a903764e58617136e1854233402b803e272406e89b70206185418e895d03de00ac2e683bf179e3134479911313250c764e48681108e2a6c4e5831d03a21ff218ec9c90d02211c54d89cb068600ac6c2410381ba26dc4e4801f0d02211c54d89cb196226b4081895d21ea0d0c4ef8a8d138a074402d802a820703744db89c9003e1a044238a9b139632c44d68ab31f4a03744db89c9003e1a044268c59083a07bc4238a9b139632c44d68ab316b60a6c0268c6081bb272400f8681108e2a6c4e5803d135a10742d784bb109a316430b8b5d16b60a7414f80dd098e0a5206ec6170d0221343c6884715362b4c21085b9171616fc24786770b52192c4ef81db0eea20a200fc6f51392037400f831d0b5e040c4c982951899040e37a810301b9007e06e86f5003e0c764db83951389007e06e86f5003e264c081c8651389007e4e4801f12e2040c68989ad01ba0ab445e88f90d02211c4268845109e313453987f3142630141e484dd04960c7433d82ab2086002c37e873d0f9212341d489ad083a24b447c88f30ac6159420689db14360a0c4df448d8ad21cea206c403090e1234297431d9392007c4b881031a261a044238a7309ba211455687f3083a1fdc2d289bf143626b445e89a111e61ffc6e3831c849716a415487648207037437a840c81bb007c4b886f51392257487a8103065a03744c98685108e211456b87f3057a27146b589b70496107455688bd098e044c71489ad1a261ffc6e38765063b235c297424b803e27244ae90f50dea040c06e89930d0a213c60289831c522f0a06ec971065a272426c8685108e2b5c59d82bd03a2032406e89b7138a05263138a4704e237c43608d0f215503764b889c90d0a211c56b8d8f167624b447c889f1b85007e4e4801f136e271437a892d11f2092c2aa8993189a1a044238a7301ba137418e86791a2a25740a4860306562f7c703431d8dea271412585551326272400f8681108e29cc26e86b50182037418e80c9018a25744a3835321151ad62aa899302aa0344668835312b9037617190f505d60d4c166894701ba1f3218ec24b0aaa26dc4c98c4d135a0a04181892d117a23e4341884710a22b4c5398ad70fe61c546828a8701820c7419587cd02d21ad44fd8bff1b291ad619583030d5a24b445e895d0f462abc1298367073e422c35a431d93262a1c060868310a21c544238ad3189a24b445e88f9063a25741a98f0d0d861f340e8861502d216ec55785a906ce301c759431d95ae29cc56989fb02920a9475984da803f271437a8303139224b445e88f915d2007c3138d6b148e09c41ca89ad13260cac7cf895d21ea1a1422c8a1908ea31346ce8a87108e21343068df101a22b5c3f98c590c7617fc0e8831d151a0aec14f82a51b290a0614086c09b2b1c2439287610e020e9c5f64d859c7e1acc4e54d7fa24245b26bdc01d160128ae5158567189e)))) (q (q (ReplayFast.packedGroup 6 0x37f23f5c04f14611f4e01a804f1bdd1f36027880a87eb00d402783f48c6b00d402786348f9700d40278bea8f7f013c01a8f508f5700d402788208f4700d40278eb28773013c01a83b88b0b00d42c24235806a08d23b5c04f006a3ee23a9c0350ed5082e027820a8e9f013c82043f3806a013c1f946bd809e1af239dc0351a4d189602786248e6300d441c472d806a013c7d54729806a410a19dc04f006a0cea301c04f006a180a034c035009e01a2065c04f006a032a393c035009e3c72392c04f006a444218cc04f006a0c6238fc035009e34ea385c0351d8d0dd6027803506e902ce01a804f01651c2602787a28e0f00d4027889e8e07013c3f54701809e393237ec04f12351bee0278e7c878b00d402783c48df300d447346b5806a1c1a005c0350015192e01a87028c6700d437e45dd806a1c022cbc0350df5161e01a804f13b5141601a804f0e61140602780350e5911c601a804f0e15115e01a804f0e4d01f601a804f00f910f60278708886f013c394405f809e017a1d1c04f0e490d2602789ec8523013c59c4263806a34aa099c0350df1045e1fd8ab0813f0b743fa82d88137184c24e883a807717e404f403781362d8201ac03711e200d446482eb022d00d601d803511d22114556846d1cd100ee2c38037806e2ab40998e68806f00d4474803b11aa17d401b88cd05e61d740c980b70bd500de13188d90e9e00ec46a803511d200dc5a38e1b1191098e01d8ff511a900ee09988dd04c623e420e8037007615b42804263807604cc46e802f174a2382099c03511d21414131803511d204cc22b88d4826704cc37888f90ace0a44472816b098a2362131c4cd11c104ce09988e104c62cb446a426391ea1a8401a88e90bee0a44472861707da323413188d900a610f2148c0350a8e23a201ac0350b4a0d2447240398dd61ba4839858c806b42b41a488e510461f4c01c83a30522237417b8ca911aa0a4446e8039074600d401d8a971b5623621a4c3490071045e01a80370366192a01cc8f1007223e414888dd074627e447640398522237421d88c90072233460f884d1426177201cc681109e2b341758039006a00dc01d8b85022e380447243a38522237423888cd0b2e239421b88c90f2e03041d1863311e200d401b8ace886f0bbc21b463385c60d7c37a4597874623c401c803b0b2d177601c803b223d161e34088f088e30e8c478829108e2044c46c4471874623c4173829111ba00dc342884f159a2d1c464843b85ea10da1d1c29111ba00e401d834911ca0e8c47c870510461f4c26282f711b2326c5cd88d487470d244728039007600bc37888e111ea00f44338bbf157d0d262fe83490f5623321a4c29111ba0d2447c85cb11b20ed447a85fd1cbe2d3c4644349852223742fe8e5f11920ed447a8035006e00bc47086a103660a644668b1d05ca1d4a14cc2fd06bd00360f7800d0b9d0a461d188e10ba200e401b803b052223c414c88f50ac6140c3f687f10fe6284c55f85dd11ca18ec47681830d420d2214cc29111e210ec14c88ec88770e8c47084f5006e00ec37888f911e618cc7054299853200e401b803b04e223942d28ea2874700dc01d802f11f20e8c478856d18a10e8e2e8858885330a6447285a50e3d0a6614888f10bf634d43e58aad1b750a463918dba827f0e9c67940eb811a0e1c14c8290813721fc35489aa812f0e041918239064a04fc0398459194e051c1d181970262334c656802f13c61b0c378809701362f8c23884750c6e0eec3408847108a213c3f98aad180a03ac4d289991dba016c2b187ff080a359429840eb994e18dc0758987130a158c5d58fd1126d03ae65386370d02211c53984dd018203ac21ac2ef059903ae7e88681108e29cc26e884f180a14ac0758f8908690f8633b85d681d7356c5998c3f1272312c49a409b827e460204bc381064a0c8c6538147027e278c66986c30de208e40cb8cad005e26a436389bb00e62f8c23884750c6e0eec4ce8c4b12fe3f4417082db0a56084c21a4095848208e40a3813f089601ca03cc917133d01de3ee844280eb00f44bc40538c9a30b2028c0710591008e02780231c7a0122027c3e1124a1efc02789150022161c48886b51a6220143e78ff5121d013e07580951252161c488807500ee014403c804f00a61efc48983e1124a025c04d86a10d6a167c402880315be322454d89091fea24343598b350ffa1372075c8fd08760f8449287bf00222454180807500ee014403c804f00a6244c2c38911012e026c35a8bcb15be20144848ad10a4a2b0c075443b8b0e244403a807700a201e402780530f7e244c1f08925012e10ec60e8adf121110ee1f08925122a00bc2918905012b161c488843b0d6a33e404a8d3088771f342c3891100ea01dc0288079009e014c3df891307c22494414892d0de20eb4484843b0e7520a63e683e1124a161c488807500ee014403c804f00a61efc4898c3b1fea24223e6c58712220f8449287cd120202dc3df8011122a01d403b805100f2013c0298913012e312c5b58909125a1bc486c47cd87c224943df8011122a243403a807700a201e402780531226161c488809b055a1f3406788fd06021ad45e58c4b100a242456880eb981a03aa3e6c3e1124a1efc00889150b0e2434488809b1e6e2f2a2c3c3e1124a0bdc26287bf07c224944868011122a) (q (ReplayFast.packedGroup 6 0x23cc37686e90702194c08e4081810223cc2b087130bee077a389c8f31c4e0262040c713058200bc07885630ac218044ba84bb16f21e6430b899b1a5e020438b4799992e3e6a38bc91113351c4e01780f10ac6158437686e90702248c08e45eb8d02213c602884d142e09dc82e83d311861eea2b7c4bb12f5153649d896505d22d1213ac63d04e9149e68988fb12e1148e2a98be30a9a08dc6bd426585ea391416e4223933e265c3d3803d112503de07b87490a09088611082650445142617a8cd889a3159c47b84c5130d0eb61a28ed310c50c06078868113510ae64758372844b190c2c34219808e1c7428240f181e2261c1128d3f12760eb44bb84d10bee269410c89510602268c5d8899523960274615880d0e2a20145df8301134630f415c863b045a26ac388852706ce228a268cb1f044b03c44c38225135613143788995013a03c44c3830113460bdc28491cb107a2692112c4d1134a1ab411244d18602268c30b821912a203c44c38ec110ce2a6c4098bbf1fb613447fa897689a30c044d188a509a213144ca45098cfe25dc3cc8c1a89a316945908f43187a06ac0d883078692130210cc0f1130e13144ca830701e2261c73c8977097608644d580b70de20b0404e88f319b908663568219134a0c1c112c8490de5086607889871cf225dc25d830705fa0c044d188a50b4a0fec8e5809d0de226ac30b8717105615bc26082250d32134449d81b501c2086426b44d18c2e06cc3898b21053e2b4c54d8f431cde0d1c1a442258602268c18380f1130e39e44bb91cb013a1bc44d5861705fa148c345893b009a06cc3898b2105362b4c4938224860f03c44c38e7912ee0bf454b812f132a269415c89ab10ca269a15cc3011346472c04e83fb0b4a185c38b8b7b13c903c615c89ab01e224ec18089a30c2e0c1c4d28b2709a10c1e078893b060e134660e8976860f0ae44d584d90602268c62a8c8d00a6203a15cc0f112760c044d18c1d12ee0f3c15c86f1013a0c1c4d28d4f09b623cc524430786022bcc4d142b981e224ec60e89770602268c53f84f7134a1f8c4ca40f189a2254428489ab016e0bf418089a301e20ae4378888b0bd625da078c4d112a214244d580b705820bf44d28809132a326c4bb80f1013a18f41838c2a81e313444a880f10ac214244d580b70de224244d3480981e2269428489ab09a2254418089a309ea1f8c4798be712ed03c64d284d112a214244d580b705820c044d180f110ea20244ca87e312ee21bc3788cb9013920264d280f1100a13444a882fd193635f2078c30113461694268895105fa204c64480f1132a326c657897681e32efc5688c891026169445284db09ba13f46828a430792030406280cd01e20b3c35e81d1178d142626889510602268c2848977158614644ca880911de26942d28913173e232c40282c106fa3e8a489c617036622942b78913100a20bc43385a30eb639bc75583470df1244e30b8813191228a4486c4dd03a2030472748ef9012212602989a6901313444a8850912ee2b0c28c88f30d5a38fc17e88ef17411426180888b134513460678301134613444bb8de51011134626889ab055a042c59690d90de223cc6f444d1819e137464488670602268c1b0c6171d810c061808aab12a1048e0f78a450512013409184d6860328ec1b0809d0de226ac2848679101e132c4c388490bfa0c042ae84d100a624340c185c7076e02f416d48bb8c763bb2284c361013a28ec37889ab0a1226543a8893b098a2cbc4c347518a3a160a39bc5ef11e1142628484cb130d142651d8361013a1bc44d588a5163a219c434886b191231646028b351b7a1e4449d855d12ee3ec45e1856b0e5a3a6c4d28e1516b6187c3a8428983de17f417e8221044a0a2475d8b5e86c30d84217c6cb13ed0d861b085fd03de13ac4d34361876a10bc1b089a4885f254433f89950d9623cc17b85830e6e24ec489880510ea1424217898706ce34f445d4913927631743cc8ba3130d1cde31e89950d9623cc2ae873712ed24465fc8908810317bc638808100cd242657186e912121bb2487ce2f0725243671f859186fa00da143c08f011616420e1c1c103860a1a485c5050ef207e20d7c9071c2606ba484c8fd0ca60662480c63b0c7a1c4404e48fda1f20e1a418c25f10622d720b9c17306e523e630a861120f123d60f08e4e823b164408e80128257038417d852100963d9409548f186e6239626288e491db038417d81ef059d23a631d8e3691cf014c4e148e583fa33c20ccc383033123861ef837291bb323c2e648d9905e201451e88c916b523565cf893c919b1cb41cf87f5074123260d5872c918714040798596917b08b44e048b780260dec446489f914e1aba081c2dd05b607d4081475b8c821d6a0acc99d20ae158c01789a880ef1fcc54d86af0d6614cc297861f0c3a05641d5848700be01da251c4a31349220e3968ee68c97192c3b0484186823d7a41dc5fd1ac120e665e898a8b27164c4cc410386ce040a41ac59705211b7e2808290891f16947ba41038dbe3f1a027c04f091d00d601a804f020515d601a804f0ae920a601a8a2e904700d402789208ea3013c01a8750904300d402788c2898300d402784c088e700d402784728aff013c01a857e9017013c01a88348923013c01a84908ffb013c01a8a5c8d23013c34847f5806a) (ReplayFast.packedGroup 6 0xb041be82f703910fa62c984f915262f2c6e088d71a21072616d80ed0d423c245f8886710c221ac4098c8915a22efc3da8c051526136c5008dbd173214bc299805b20ba0e9c2c98999132e05ec7ed86bc81cf0fa457380e682db1a846738cb081cf01d41f4843b039200bc07884d9099e05b458a80e6899f0bdc34c8075005e03c42068f0910ce322426e80c11c9e23d41088a33099e04121f4c07507d21a3c21d8519009a1a2c5de863687d3072403a89f9114e416428c843b005e03c435086ad045a14541f484dd113e255c060886710d20bcc167881318b207445ae85bb12f1145603a802f01e21a8426c80e71912219c35744e785c60d7a12ec4db03063dba0e4c07503270bdc1af412390ce21844358c890f6a301426e8533173e364405480d280eb048c0298193039201d412e812300a6064c0e4807509b202743568d790daa36c458e886710d632246028bc30c7a25ec2ae8b8080eb136400880f1013a1ab46bc8b970f4e01d420e84e709862c74433886119122b4455a8b350b02382c3d544e789b202743568d7910e62a6c7e28828892721e46028bc312ea20a44a5425d89b21ab46bc85fd1ed907263568d3883271ab40c982f30b7e136400880f1013a048c02986ad0f4e01d460e82331c821ab43d384d9002203c4029809d1af241d45b28367154e03b46d3807915d901d6356849300ea240c5da81c88247027435684d91af2139c179883d002203c42b38c9b0246097424944e785ee326c3a5441b8152055c09d407590e621e454d8c05178601d21e0c13d1572161a183cc5f10cd079e5398a9b0fe63ec426d86b30782057c1d182910bba2c6466f416d9262252c4a6888b12a5028649a89370d7e24f2022c0a1165a05b40f3804480f31fb45688a7310ea136c26e83c90f9501164cf8079008a03c44e58ec5107a359a088c147064901e602289cb00f221e460280a10b3a1bcc34d85c0818b21cc3f98875191213740ab8532814301140b680c5136a260408880a0853315f42618586815b136c3ef8a69155a1ed42be84c3005a14cc056820a84930bdc79941b5940e2642088c16d03cd02864c880a1022105b60b685f7008a452a0b6cff5098e01140b685151209031612484c7083617040da899f018a2604022904b139603c456f859d060e26f2124c045036a106c4a28299209603144c8852914de092220dc04505321bcc68c4307900a20045688a69198635147624299836a031402285ef0a7506d60628981098a151c0228d79139626f40088c4f15e904466278bc2818b011406286f3152103160228941018a0bcc4ad80450aba25144c8904b1745031602285fb178901160da80450cb201147fa8045018a15744a2802f148217044c887f9174620144ad8c89175103160da80450cb201147fa8045036a239c70c8945133e26f401780f114821704062863f136a22e44c887f917462014406895b19122b4438a84dd1a0a13f429c80c1019a1cb40888a2d116503164da88e7137a16940da8045005e03c414c861b0c320c1c70c89451fea267c52088b9132231b420083ff173e20146448ad1177e137429c80cd018a1af2183c1b50cb2011214cc8e7136a26f42d28045060e146414c430795ce011214cc8e7137a267c0178a41008a03c428f852518da26444a28401173e20144038c8915a2316426e8539019a1d4a124cba312b506d63008045836a260402284bb005e170414c8045049213144c88dff15f235da14cca41121e267a0dac8e71379011647389bd130200bc07880451322312c4cf84bb0ea226044da8d7716b2106a022c4c51302239c4de84bb005e03c4520899f2182243c44081b103561fb43f88ad115a61e345098805084e12d402281b512b609244de88b9136a417c7ed8306849317f42738e5f128a09244c8829912b62cd453988031bfd139e01789811482239c6a890dc849317f4124802f0b96267c520898121ba2b44402802f1dba03c2124c37311ca3b6a040c5990741014e04080f10ac6014a100c167176d014e0298081049234bc2fe80f10d4208040c18e950b8e33f41df8b1d10ce32242c184e70c550926029811d010203c435085a5049233f430b89e10686219c43488610b86204c5df8c5917162adc4eb848303ae15a42c38695023a242c2ed46958d420e9431982a70ec90926029811d010203c412481d116d105960b288b2881b0cac19988b3058205961be8a0d02ca2a9a124c08101e2158c1568053023a16942d7808101e21a8447986ad0ac215a42b282230c2e2da4433886910c2204c5df8c5914b21ed43ad85050ee61f1c5af8e4f065605c412481db001206fc7ec81bd0d2a18ec1f6840d0bb11a5650186ef05820cf61b3831084931ab41248fa722fe0d8a029c08111e6014c10042df8e5a0e820efc0c901a220d20a0c5f705ee0cf410181410eba3c7c0268121185a1b8c16f4081805e020435686f2823b1c4c4cc40818ac2080438b808118e223ca040c7170e26047416081df010200bc04e869505c639c453f89388e2f1ba42c488f28dd308042b08910823b2dc42b088f30dda1ba41c0811d0ca60806389899a83bf185404085610c2e1c4c4cd899703be1a542e485c705c6080447986e9191e194c137420185821ab401784c7013a323c0089095040233dc49c47138ada158c04e802f01e1077e2b0899b16e2))) (q (ReplayFast.packedGroup 6 0x5ec4d2427f9b2211fa0bdc0f113522294377906f1ffe18ec00985d703ea242c0fc8d030ce21ddc2a687ea827b13ac2ff8f2f12ed030e05483910aba0c0c73189ad06ce213c602884d18b2030c4bb855d108e0c0c0d9893b034a03c44d482e705460cb456b82bd0182211455682f5087632dc4ca80ed01aa13f2061c4bb0ce618ec3778561178502a607889a90aba211c56b8b3b03a2373c4d582e705460cb415e88510e2a2134509879b15a60c0c783839b073209fc14e867710be030c4d184eb0c4e37c42f985ff134a25dc05483a9061d02a60ad817b015204f43b08ab908ae130453040c3834a056c19682a3114a075c0618dcb061e05ec054813d0ebe1d8456385dd087a1fac1e385b88187030445287850f021df421b87eb0b720f441e383cd130e17744bb80c312761484284427f865a03c44d482e70aba214438a839b0546211c56b82bd02b63c1c59d879b062228d46f94187865a0a8c3d787ad0f1e1e6c15e83111be609fc0c380a902ae0f022aec0f114b626a2231c6730cde0964231834881ab13d42b08965065a03c44d482e711e6296c655856b108e214456b879b0e2a03541b386ef0c7615741d085991dc115764b2836901e226a417382a3065a296c4238ad7057a03044278c0514e632ac14f83910aba05546de854d130e168c17a84bb12ee012c2908ebc8abb22940dec6f90b45035607889a905ce0a8c19682bd1676210478383991c120a7403e878501aa02a46e5830e81ab115c3b085010e7a0a8c07889a9114a035409e83c5037a0c3a2a3c0a91bad14ee0d9893a8a730a741bb452581e21a144d4451f865607447e74519908a2ab44268c591b72120c5ea8e988a2b137c4c3450f937e00bc4d244f7934600bc4db44e59b361aaa267c685108a1a7c55a84e50dbd127e308860f21f2127c48f437780fa0dda245c6151d52218c0718ea488ff1be42d044439572106a206c68310a21c544268a13108e2b5c15d8e8d054a11140fc85d682ff199c260839902fe0e821d7c43b127d07b606c898b03da01d408e89bd16fe240a0f6c98b00ea26f437884f6830719542c640d981b2262c03a89bd0de2060c896893e830701d44de83b500ea26f4378811d174607b44aa40d9912e24fc06c86f1147503664de81b300ea262c06c859d098a014a06cc02f134a1a844018a9b163a25544dc818301b10c1e25c8c288303213c602884514d2060217cc1b117e1097676888610f6a1a7c36c837106860a6455c853308361064153813a83cf15f442a850081d30a7c07441c98aee29a43da8ab5053214cc55c813a8283110c5f6412388fe122c8d340e78bba345a03bc59b07ba12a45be84f880eb01d403b80e7024630b46a782f90dc2357468c85e12059048e03b80e705f201d40918657033235fa091c07700ea048c0cc8afd00ea050403b41238dde01d2073c07700ea039c09181658a1e1632091c07500ee039c0b281230ddd059632b902903322ff20a9c64d195a048e5eb863681cf01dc03a802f01e21a840738f090d5e0cac30a81231de22d7c0b280e511a61934307412380ea039c01780f105ee054a073c86b180a014c1ee859b0b3a01d443380770976043449a85f50eb901de03a802f01e21a84073805300ee0724091886710d221844358c8915a21ed460284dd0a6616741ee805b015205ec08684fd041624fc49e861704ed048e0e4812303ce1a3c03a80e700ee00bc07886a123363c240a9832b02c9072603a802f01e209740e48f0906560d3a0e4c5af00ea039c029802f01e2219c4358c89180a07241d7425d8246079c347868b00ea039c03b802f01e2054c4338307191209720a9c02f1e12054c195837d1a122832183c4d9060d079e073807709b2048c86c852880ef048c03a852500ee079c017840d0686252a0f3c0e70246149403b897512f6042c0298075005e03c435084d91e122fc4433886119122b445c987b509b613f466d8dc70a5e11740be80f5027e1d1a03bc0e700a601d401780f100ee3adc5e1407782461494073805300ea00bc07886a109b22f0c402880319122b445df8b9315362a4c357807704b613e40f38e3313310ebe3508f0910ce21844358c890f6a301426d852f00b641745e183a71a49048e091807501ce014c01780f10d420cac1d784cf214e111c50681310a661ed4430803c899f00bc20643af865601d4029802f01e21a841d7880303921f7c3da85330262283419982c0875f0cac01780f10d422a6c3f986af0a5e14cc30a84410262283485388d314de2d7c2e288dc83930cac0298bc306862e7c26e80c1116621744a5412380ea039c029802f01e21a84784886710c221ac6448ad10f6a30142998bc3024607243b280b1099e29141d744cf8b5e014c59a82a5099e2a4c26d8ecb20ba1cea0e4c1230b5e01d4073802f01e23c244358c0500a62f0c4338ad1191207241d78b3507d2133e842893887d313e45498d1117950ebe4a7894b0bf635520e4c075005e03c435080e700a63c2443087b50a5e0ebc4358c05178614cc4338c8909b20bcc53788591a9a2e4c4ba8bf109b64174054815b17061f6a091c075005e03c4073805303921a8478488610f6a14bc4358c0510ce322426d805b20ba0e9c09187d50e79072603a802f01e21a8407380531e1221843da85330a5e21ac602886715a232245e183e91b3e) (q (ReplayFast.packedGroup 6 0x112c00980a502f2283c4ca86ef0ac2021c28c84f9130e1bf41ff8dbd054a16b478b81c703a61af20a1c2b7135a02a44b2837d028603c44d482e70d06214438a884d1426269c4d588a5078e080431d88df02f20fbc33d82a5054e11142eb85d503ea1bf4035899487df03c44d480a912ca26ac7cf8459108e2b5c4d382e7114a0aec1f78087130d0fbe12c884715ae21146c68d750c4908064d589a702860f1c10086ef028603c44d482e70d06211c56b82bb04b23754054896513563e7c22c884f180a211455689a7114a15841f78995201a371c6c883a30c4a075c2ee43ef815225941ab858d047e391a100c0f1135202a44b282e70d06214438a884f180a2114556884d142619ec15282a7088a280c2b083ef040216321f7c8a5132a13e47c781ab0df90f1e30a8383078302a41e08964828718544d389ab01522594195814307520f0604b88de87530cac1c1c0a912ca0c8c30680a912ca329c04a8a0c8677128c4ca430f810e269a163c2a70bb90ade0788b91135105ee14b89a480d318fc034415b897238b2043c08706e5036e31b824113f902d64f88a03047e163204dc0ed18f1021e04d8087016a050c4a840b5816a036c07889a9010e0d9c68e84bf127639b419581e10d8e278c35d88e2828702a41be8964816b026c04385911356061407889a9016a03744b240b581360df4043409b810e0d9c05a89a501e226a44d6809b135638fc0c28a6c8137026c07886f50aa9026e07889a91606021c1b389ad0a4e03c44d48b090225021e07889a90286268c05a89a5010e26ac0c28683109a284c4238a9b15a6026c0bd86ef0c763f1c0fa8617156e2e2c0e8815b2232287a0bdc0f11352050c4d180b5134a021c4d581850d0621145348847153622944d68e3f21761ecc0898e2916120c5419d8964810f05ec714830102f602d44228a69135a269431e808711d6329c89590f906ae00620c8c683108a29a42688cb882f706440bd823717c6050c4d180b5134a03c44d484c50d02214438a8845155a21345098995013616940dc8fff0dde340431d8607148605e47e386c706561114485419185c620620bdc17b12a2050c4d180b5134a03c44d48681109a284c04d86ef01b618ec46f8fc703ea073c16c819105c20b14163819702ee46020bdc0b5134a1b2c35681431346169407889a90372229405482e714b62594426884510a223ac6538a130e2a131431d88df06562c3c4ca8179088a100437e8457054e1aac3b24143816a26940a18965015225440f484c5132a0adc313817a856f03c44d489ab006e061424586850b9a21341df83e30f1a315c4bb4143803a329c89581671d52050c1f2823d83c617320bdc52303d2350c1f28df08137026c653912b033603be0b380188137026c31d8561016a26940dc8965061e1b8446f8183132a03bc11e89aa81df03c44d488a5030a1a14423884d108a2a6c6e78a13155a1c044a882b70b2e13f4077817a861f129487c8594847b2194187409b803a026c0e588eb12ca08f424e860d07061bac1d489e30d76238c18743a98c2a259407889a9135600dc0c2833310c50e0e262858e847b007404d81cd047a004c0cf82e0816b0a5c1c1836701e226a44d680b50d0a21145348aad022638a427c86dd07e218ec5b640b581e226a4171820905ba044c71480b4870731e410480ed05b20b8c07889a9022638a45c74297852e0594143838304060b840cf84a1184617b21c1c29706fa1b943f089a6852f080c14b896501e202a44a883a90dde0e0c0cc89a718e21e84390849b02a2184c35d80e51fc10ea605489510cae066480743798c6e082412089e906f10e46258863f0cd90c460f78c4503ba11dc7f8418d8312063427e430f81522542185d14113fd0b4e1a883e511c10a5e6908a02840308fc64241fd86e613240fe85e70bda0fbc7f341d984020ca20a1d0bf1601025611f8239012a004c224844f028506f62928185830a07644d180f1135206f44c3853d0f2d076607889a9037a261c0c282e30c2e1a044238a9b14e62e34386832b03a20b4a0dec18501e226a417584bf127506a62d2830b0ff9061607889a905ce25420bdcefb1275056e07889a90b4a2dcc0e8834312a20ccc4b28345068e206c4d680f113520cac4528681108e21344278ad318b2284c13b8acd180a19c40ad8987184e0f4428f834912761c6c2c382eb0351056e45282d101c224ec0d981bd02f23cec50640d585260a5c25b832304020b82061c201064502a618180a906d20dac07889a90aba211c56b884f180a22940618391053e056c06a89950b461be421d854c81870cb418180a91cc626b41b3855d10a21c5407889a905ce0e8406185610b321bbc31d8ee082b70e4414f813c81871574423817b018602a41818e63135a0da41b580f113522b5c59d82e705460cb415e88510e2a213462c879b074206cc49d815b0b5e229474d89a5030a0964126866f062e151c26041858df219cc33a817f15721dc40c2417b818602a41b4836b01e226a417382a3065a15744238ad7057a2cec4278c05109a316445289a303b204f40ad83910df219d42d987f6827b229413f40c3860602a473189ad0aba211c6e789ab06d20dac1b380f113522b5c59d81d105ce214438a884f180a21345098c59114a19dc42f80c3169a04f44d181d702f6158413f417b995a) (ReplayFast.packedGroup 6 0x75c39a8f73045d07c604380f1135202ac4a8855d108a03ec452884714d2308406e89a5213603542d282e7170a06f44ca87b30b0e29cc5698765054e18cc1d285bd098a0ad428a41bd9e321bf207dc0d5015625442ae884717fe02ac4a8855d108a29a404380dd134a426c3d98c211215035604380ab12a215744228a6901ba01bc4b286cb134603ec47981bd0dae0d9c4d386270c6e036c47580d50cc506f604380fb01ba09d207dc0dd134a03c44d48bf5010d037604386cb01f623cc4ca80dd06de03c44d480ab12a215744228a691842211c53982e7037a2e3c55a850509ba1d2406480cf01e903ee06e836701f624ec0808bfc81f713d404380dd06de03c44d480ab12a215744228a691842213c6028acd05ce06cc56c85050e9206f45a38d9d01f506f6187898681bb021c05589510aba21145348c2110a21c54037896516121b5c56089950c76064449d830f01e226a445280dd130d0646080863718f2408c5b640dd85ce21040d98ce9073e0cfc13d8b31078902ae07889a9015624ec1758a53015624ec0d980f113520bac04388a514d203741b7819113561a14423884f10a22a6c6028715075a050e0a1859c832329a406e836700de2594557835301560bbc16682db1f92065c79d40dd810e02ac49d80dd0dad050e3928b57192103760d980f113520bac342884f10a2301438a80d7873e19a42d140ab85e20ab404380f1135202ac0f789a301ba26ac0c28685108e211454d8a69155a035c26c812b09a21b641b3888518fa0cea06bc0d713550376178806f12ca0d4c1668c0901820c044238a730f2502ae178806f12ca02ac4338ac9037a26ac1a98fe0815702ac16540d782861aca055c06f12ca0cac1a986b3135501be04386cb01e226a403782eb12760c044228a69197210ec47940719d3e365c532406f81e226a40548951015626ac04383030d961a14422884f10a206045348c050e2a310465c863b11e6035c06e893b0126064403780710592391c4d3419185e23a7c6cb81f081bb0db445281b316ce0e7c2d1832f066209ec37c40d781e226a404380d70d0a21145348cb91882214438a8181108e261c1b688a5134603740d98b67073e0cbc198849105220f446e140dd810e1b2c07889a90d0a21145348cb911e6310405489511276024c06e89a5022b082431b40dd8ba209d206bc0f11352021c26c8190815703c44d4818501b9021e05589ab037a211c54d8aa5015626b407889a912ca0df4043893b175615848014087935a021c4a880ab135606f44238a9b174e071a055c08712a202ac4d181151d3e18c419580f11352035c49d82eb03661494428871507360d9c53e81ef1d2a0bbc7c68f8881af26b404389510156268c08a820114fa0bc41af8c3901ae1e5a100ce9f0c620f6c09ec1ef0b99047e44281990202162c1f5411583de13c44d340ab822a03c44d480ab12760bac60089aa822b0c3c4c380f1135202ac49d8bb910a21c544278c05159a213450981b305d6021c4a889ad114a047c19583531d3e0e841cd896508b209e41b3836b052e26942d2829f05de0b6c16c80ed03ea04542ed813d019a1bea08fc6ad061e03c44d480ab12762ee44288715109e30144238a7303660bac04388a5023e186476985a30cd60e841cf87f504021c2208fc30f130e03c44d480ab12760bac0438951023e07445d682d0847f16d44ff411f81e226a408f89ac838f0bc41be8d97141a2edc16d411f852e2f444d240ab81e226a4187898701561a04423808712a226b414b89a517a2074426b80c1023d02ae4d681c701560c3c07889a9130e1a044288715108a2ab44268a13108e29cc11f808712a226b4069c0f113523414452829705e226940698995012622140fa8367033229541cd83991efa11f40d581b104f61b7a069c297134a03c44d48d05114a290c069838306ce0b6c16c80ed03ea13f445d8a5487070e647be8ee50522140478a827b14a9034e0d5818d073502ae18780f11352261c34088510e2a213c6028845155a2134509884714e608fc085808712a226b445282e3030a26ac14b89a50b4a136c26e87f7079228440558353087625944ca824b04721e4452186330e7a161c069836903620ac62d1866b073908e6413824b047108fe07889a9061e261c0438951065614f4845423987921ca2100cee3130d071e2d2817a828703c44d48987030a1a144238a7309b6042c0c280f113521a144238a9b0d5e0d1445283470c420e8c3a08a730792050c00280d309b9050e54d86af0c423b5431a8a86814b41741e94087935a05ec0548965135a0df44d680f113520adc4d589a702860b9c341884715a602941e080870752189c4d185a50b760ac43fb4087878203c44d480a912ca0b9c341884d18b21d6c4288715108a2ab44528087054a0a9c50180b50ac2265427c84fd0dfa06ac0c4839a810f0f0407889a905ce1a0c4238ad715a637540e38087130e032406589a30c4e0e0a0e3c0f1135202a44b282e702aa36344f189870d8e0c8c11c8be2814b26b407889a90152259415b89ab134e050c1738683109a31643ad88510e2a22947cf8459014a18ec46f866d0cde05e4259872d06ee2102052c0a912ca0d5c7cf89f5135a03c44d480a912ca23ac22c832b05ce1a0c4268c590eb621145568a13108e2b5c53988a513e61834113823f0892))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc022806f013a1a9400781f50412073471484c50156037c18a849f10e627d43f98be516c5037e04e89b1133633b44dc40b7816e1ab4037809d0d4a003c0558a2b0de634fc64581b301be087c2ce8805100620045688a9b14d200b458e907501da2c5c5cb40fd9ff6200c64340f190ea21e45688c0517320f7205bc0b7001e2bbc39b40df898a003a05bc00f016e1ab43798d3f03c902de356800f05e61bcc69f8a9711a102ae265800e8133265c4c2816b12e901de4fe89f5064d003e04c82f719ea03c405b8215107a02ac03b828102f61a2c00783b51936397c02680df23021b1c03682691f79037e1aa8ebb1f79003e07886ad042a20f404c80ab00ee0a040bd868b01fa04840078c3901be329405e400f81e203f460e8121001e03b410a883d013202ac03b828102f61a2c08180b719ea0bdc037817706ce2064667832505423ef47cf89f5086210cc0bf8783193a112c01f4177813a1a9483a884b10ea21e44cc80fb980a03ea090c0f101fa307410a883d015602644798077050205ec345806f0206027435280b719ea0bdc16d836706f641d468681b710ea21cc64487f3024205fc4f189f509ba14cc060813102ed05fe36383551f3e3aec7de84bd089210c43c141218d5a048207ec0f10d5a085441e80ab013223cc03b828102f61a2c081809d016e33d417b852901fa0b6c0bf812181be2f4c2e340fd8d5a048480081fb05ae333c1508fbd01be03f20bdc0f1042a20f405581030132027417b8ceb15ce05ec479817f01da01bc48186a515ea18f4685897482ff01bc35282f716ee0b6c0fa836720ea21d45689175095e240a0bdc0b70e9502ae37882810155040e41e898b01e202dc4a6821505ee0264037809d00ee1a94739863d05021b5443a887710f62efc62c871502f633ac573898912e63f1c0818b5d187a07d430a898505b21b1c080836706562d220bdce73131618f403786a50daa21e460282f70d1605ec64d8e5f22662d0449b417b9ce6262c31e806f0d4a1b5443c8c0510ea2b448808c1d149504363508343163a2fec5f888610c8e06c4534825d071e1b62078c04500ea03c44c48617013201bc35082f70d5e219c5688bbf021a1bcc0978194821b011403a80f113120df46c4898b0b4a0bdc1be82db01da36244c5812703ea33d404c806f0bae18ec501858d17322612078c04500ea026403786a105ee19fc07886b310ce2b44217808706fa064c16d85df130903c603a832b06860d3c4a6407780de027435280b70ab603c42d78583076a17f461c88f30b1e395c4c68879180a21cc3f9887515a2322467a806f0d4a14cc29784db0b36124c0988441077e12a460e88b700ee10b425340f1931a02740378567045a02dc35289b90daa21d443c8c0501f61d2c07840fb813a159c17b8c1d0c022f242ce83dd021a231449e40f180ea011411680b7060619fc03786a511e6266c6858ec5000221d443980c519122b443f9849309b6281c299852f0792196c4a540dd83560dc41cd40bb804a009c16140ab8de202ea054c2c112d9021e04e89c880df01bc0348759010e26ac05589510aba211c56b80f1135202a44b282e70cf203744d186270dea4154523832b1f3e0aec23a81d11be1037607889a900de02ac4a88087135615744238ad700d21d6405489650cf2229406986f501ba03ec2aa898681f7075c01a40dd81e226a403486f500de19e40558951010e26ac2ae884715ae2b4c173867705762f842dd40d385ce3b62059c8410da23642034c069134603c44d486cb010e02ac4a8855d10a21c544278c05109a284c17380a900de19dc45287870f120a5c4d280b30fd60d0442081b1088a0e840bf866b0baa1c0c2cf40b3852e269403780ab12a2021c2ae806913461b2c0548789134e213c602884d18b209dc06a858702f206ac46f859d015625440548a1d12c901a636580ab12a202a4043806f134e1e240bd80871356189c07889a900d212ec4bb84670bfe09444c34069815625442ae884f180a2134509806f0cee01a42cd85a3053a06ac2c384c11dfd01a605589510aba213c602884d18b219d40348672815703ec05580f113520c3c4c38087135601bc33c8677114a0a5c72782ef0f2e26940e882cd13460d4c3408f8707a22594423884d10a20f245698a13178e034c1b3830d06d60b6c16c80ed03ea3f1c39c80b30981034e07889a901f60a5c4d2830f130e02ac3cb89a30d0201bc33b80871356393c0e882ef059a0d4c42f88510e2a213c6028f9112ee03741958bd103d623d406982eb12760ac40d28cb71a8e3912069c0f1135203ec14b89a5061e261c055879713461a044288715108a2ab44268a13108e29cc17782cd0656393c0e88bd100de19dc069853b073503ee03780871356149c0558353086903761a98e9f0c5a217a055c0c101e226a4187850d130d021e06e89a500de21fc3568e3f119e061433b80f113522294055863b11be1bdc1c086830dda211c4268845109e21442b0818319a62a6c62c8a13155a301438a899506561adc7d38445010d037603786ad052e38fa06ac63f182502ae03786ad1c7e21fc1be806f01e21ab48758e3e810f166c27c8481104101be055895100de0adc4d5406f81e226a4055895105ce01bc043855d108e21145698ad714d2308406e89a50f66426c2c3877f01aa169407d81f1054a) (q (ReplayFast.packedGroup 6 0x1dc65c80fb10ea21e40788767180a00042d2826307b9028602982f70142160c51d85290de2064a050c053016e003c16080a11272261417280d88143003c16080b7065a014c41e801100de1aa41518713014222744c58937107226240d982e5029e19f43b187670e2a28245098805088a3f6c13f40a180a602dc41e800f0582004403786a9054601d40228ba30de224fc86c80a080ef261449b832d00ed03661518d81127102de00a8053129a01d402280b70de200bc0b5861505ee28ec86c812f23ad02de00a8cfd129e003c160809d197221d443c8ad1180a369c0768a9912aa17a46194053802a3fd406c80b700a6253c67e894b097603e404e8db117dd03e600a894f19fa00bc6d7806880ef1a9c1b68d5880a7003c16082a3016e03647fa80f9112e014c04e84c700de23dc65c887510ee204c5688bbf18b2274403b8881221e123c4bc40778c7a25d42c989971b062aa46c38137026a11ca029c0f9112e34fc05b8ff505ee005400782c1005e01a437886a9008a014c6e78c0f100620b443380771026169465089d70c2e3a1c4ba8b5b07220f3425d80990b3d03e600782c1054602dc06c8ff505ee013407e802f00d203e451d8103025a24e4450868d12ea164c4cb82e5065a06cc4028803101a1e3c5df8a9b0e2a3bd415d82231c12364c1d081d103ae0d9c1b4829b043624041fa81f50bb104b635482a302ee24d444c8979025a0b940a781af065a40342d286190c361fac39587f70e5e0d242cb881d080207dc2c341778d5212ec440890f0f6e3d542d28e74825b1aa41518935113225e417281b3029e06bc19685a51cea394c3b3872f180a41743d7840105bd040e06c86e881fb02dc06c8ff5030a003c160809d0d4e159c0bd8d6d126903e600782c10de201140298dcf020502de06c8015016e255206ccff503e6013407e40b7801e0b041518ff5002a19fc07c804d01fa22b408e899912f624fc12f80fb065a12ec17281b3100a201c40680870a1e063c3c787cf18b21c5406c80b7035e41b44d7836717ba0aec5ae8d870b6e39fc1f940fd85ee17dc14640fb801e0b043538999127e43f46ab40f9801e0b0469f81f3023a25ec25d80b719ba027205bc00f05821bc4710804480831c7c29b40339b9e445a00ac015183a20f402080110066005400782c1016e03e4176817f00ea0114378809d11e6288205bc5fd01f600cc020883d002201bc05b822d001e0b0407e809d0ace1b6c43c8c0502ed03f641e8041002201bc00a80330de207b45ec8c1481f700cc4be40b7845a011483c807507da25ca020c12d002b03ec2628033131a00cc0db824700de20f402080fd0ad2159417e80fb016e41641168075008a1bc46f68b750d2e00540398459049207444be901d127a22a46158805100e322462c84dd019a0fca07ec033008206dc4c6897d178620146448c02816f131405b40fb806620f407e800f101e02740d090cf10f2301443a8ad1008208b40d1806f036e072c4bd80fb12e9072e4cd8fb704bd06de020804d0511068e17e85bf048d0686029832111ed03f617e8033005e01a40d0804500a616fc83c80fc834300cc116883d00820bf43788b870d2e14a47f5861513361c4c07d883112f503ee82c871320c502160178068808301042fd82fd1cf221bc3ba81ef19aa064a020c83d006626e4020808505e601d4022806f0066203c41e800f21b2326c37888f3013a209443a80fb10f10106019883d005e004402082f306b102160198e79131900ce0d082f3001e0b0441e8085002201bc3548033155602dc0d186f1008a01d48cd893722663ae20d1c69713f214a205bc01100de02742b3800f05821aa441280b710f10686179800f058220f4042801100de1aa4019819303424364378809d11e6209407880ed15022a9c0ff808d11fa3ccc0f582c9093e18b4629861283430bcc64d4193808a326c03a800f05822a944358c05126e06cc029859c810b39e4262800f0582021443286f1013a1a9c019883d1c52209443c8c0504be20f4042803310ca1bc400782c1013a1a9c17e85bf1c5205ec8878979095e07d404f837282f7209443a887918ba30143464085898a003c16080450666021404e805302f621cc54d8f4b030b131c037417b801e32e4160408585e6102c04240b7980a02da042c2cf010a2d7a071c1a311bd0216071802f001e41ac1b184c91ea609846bd8084806704b460e803302f61bc417f8bd9107a064c0c287111df6237a0c9c6f11221061614381a10dce004c24e80710c5a18320bfc98b19f637420bdc00f058200bc03486a9107a011403a898b113a25cc1998aa510ce21a4430886b10262b4462c8a59180a22044c2851d148a44cc4c48839156e170c73286171d0e3d0c31d863f16b60f0c04c859f0ac215a437785870e5a0d9c3bf81351b960c6204cc1b1119100ce555883d0b1201bc60e8033025a02742b3800f05821a9c412809910ea2b448809175118a240a0bbc04112fa2cfc037416b801e357a090c1cb1e21040e40180b78b36167425d88be80ef265c76e8978801f003c263807705ee003c1c68372815707340ec8cb480ef003c1b9800f015601dc26282f7112e027a03bc83d0156003c05b804500de027435284c51fea0bdc47982d901be3e2c43a8873177e1fcc081824117ca01da081c22d1ff9037e18a8e568157) (ReplayFast.packedGroup 6 0x8ea02cc57700f1015e02c8056834f00dc0d34003854a000a13cc85f21a904a601b812881432d4c050427580da328a137c52d0ab100662968018803714b400d42698a5a1152037c55100dd05160a2806e8297052c03742638a7e01ba12fc54f00dd0976228806e84a311340374089811201ba124c6ad006e3322123c6ad006e3002122c6ad006e2c72056c577015908ee31e873080af015c34841a7834e053a001c0030f9908be3528298845b009c23142219e82202a10fc6a116a1079e35281e6838f0b9c4fd4129825204f2017c02f038d054e0b2815283bf00940ef405580aa208a10ac6a50af9084601487a2840300a439d407185e201c20fec4c503f907fe2fc879e83e70bec2744095848202520f8cfef002107b668a803683d70b9c03441d9809617e40ec41e58a9601ba034c1e5129e01a467e82e30d0221145568e8509f90796175843b126101a627a8cfd040646140348f7f129501a6101918503ea13d467e868100d2213487a8a131b620f845fa4069805e01a4175893100960b8c3408847108a213c5398aad180a2e6407682db070a3874290894d09ba1c3c58941d9840615e41108f2118f90716080849682b300dc0e2814e800300040ac404f8002013a0e5c00115b506de000888e835f000422941ad8002400a0d1c001228d0686000911a833f00048264193800242820c7c001212105fe00090b681070004041417b800222d20bbc0010de905ae000852a829f00044e3414d800225fa0a3c001133904f6000898e825f00044ac412d8002250a090c0011375047600089b28213159c081c4cd00dd03f661084c30a0103e63598bf110ce21840d981ab19122b445348ab509ba13f46e384c3041503be1a382f881b313f40578dc10ed21ee429940b7953600bc05b8068818700044e3896d00ea1ccc55240b7a14e3d2a055caa519fd01d6000802f00d2056401b852e80a70df401780750116014c1709071051e0c8c055832880eb00bc1be80b700ea00041be881905ea376424c4075911a01d406140b786fa0b6c17180b720f200dc4e18bf7002102de1be805305c202dc65a89f1141a0a3c66681210b9a0edc05f40b786fa014c17080b7039a0a3c18f888c8157059c05540b786fa0ca40b3805305c200bc10181fb0a2202ae00d80be80a70df4017805303b20c8a029c05306fa00bc03a82931406142c143407f876e173203ac88d048a01b45db405386fa00bc029823b00e9014e823805280eb00044e18499000200bc1be80ab024e0b8c07680370ac2067c2c6810905e201d44ce8959163a219c56884fc80eb00dc3428845155a13f45c8894e80a70c8c0778328806f00dc497802f20c900de000867700a601bc71f80370d42271c03a863b11be19341c089bd00fe26d433080b701b2256c07c82e103ea175c509919481f30004029806f0d4238fc01b807511be19341c0807f136a198405b80d912b6271c07d894505d226f40768107133e03e428b83d9130103ee07f8fd081f3014c03786a11c7e01d4326807f136a19842e6805300de1a8471f803700ea193403f89b50cc2171c078c211085503661db813c816f014c03786a11c7e01d4326803711be0e0403f89b50cc202dc17082db042608342e440b780a600dc71f807511be0e0405b912b007d02de02980371c7e01d446f8197028e014c71f80750ca600dc03786a10c9a237c1c0807f136a19847ac826f1f7e173203fc0d901e2014c03786a11c7e01d432689bd006e237c1c080b70002014c71f806f0d420cac03a864d137a271c46f81790c7622e43548d2d0cee03fc0838945133e01fc52a8847109a21144288ad314262ab438a8a43088a140403e83770ef62b140fc81ad0fd63f62078c00100a601bc3508e3f00ea19344de89c7006e18ec171812703ea327c7e340d980a601bc3508e3f00ea19344de803711be0e041928197016f000431d89c705b60b8417191728143183c04a860c813b000437b407f800201bc3508685138d01d602980371c7e0df4033c00121d5019600086f700cd014e017806500a6134c0a6824100ea184c40f8c8480eb014c017806509a6053403a88870a923d6203ac02f00ca014c03f84d3029a09042a488f900e901fe00080870d3e271a03ac52d00ea00bc03280530296134c0a68677013a1a7c340884d16e6284c0e8911911b607d403f870510e226f204ec52d00ea00bc032805309a6053433b89cb208a0744544407780021ea203ac9b50d3e13da029c053005e01940448a23103e44aa029c02f00ca014c228860b0c0a0ca48398c9280a700bc03280530a960224120861100c22d8a029c02f00ca231c044404585ce375200ac001138e267c825872309f1004600089c0801f044c1b98b9903f63a12000c001165a000400a874a8003014c41e80110002003c4c28cfb226a262c0088daf00dd003e029883d0002003c1608045023a07b404e8cdd183a15ba022c075008a014c41e801100de003c16086a9016e0a8c03b80a10d7e265c51d86f1013a23cc57a40a1800230744ba407780ea0114029883d002201bc000800f05821aa405b82a3002a19fc3898c4b1e7201dc04386f10d3605ac44c861512fa20ec4bc85a50fa61d8c4018a0904ee1e445e58fdb0df101de62586a919722314414400180a6003c160883d002201bc35480b7054619fc050809d11e6))) (q (ReplayFast.packedGroup 6 0x13f406080ed09ae0b741078124808301b404780cd1336031c0aa82ef0081055600881f10d11031e00882f10d02010682c8085108e21145568b9901da08c416d819906fa11f44d8885f155a1ffc5cc87f30ac6186c30c87f7137225ac05783ff0496241c4608040811f033455d80c68117022c047865510b5031e03680cd018e41e404e89f8818f163427a8615010a041c0aa863b0cbe11f40b284c5131a004482c8681108e213c5698a73180a2c6c0b9841d136207c44dc80c714cd05ce4c6897d140e141a0b2c1650021055630a810700221634377819902aa059608084c507d626345f4897c82ab05541ad84c50c6e45bc47a4155960a3f82083c9f902aa237c371810705de0b6a0aac58d0dde280c0cc89fd0c6e18340728237089201cc8578d4280db0554066806d00222bfc042899b0d0221145568b9901da2bda0aac06d002203340aa816500da18540be818904120b6486d817318321b1c27782c51f2a073a0c4c06d06e605f60aa85d1010a2634340884f180a211455688470fe629cc0cf84dd133605ae2b18c7509fa1ffc76e8b1317963b2c0d580f682cb01b4066861503ba41e20afc09f017a0b720aac1651cf63064809801280db033430a864d00a2302c1be80a1155e0272028c64d0c1e054404287e1013a054c1de806d03320814134805121b501b6326860f02a212747ff84491886368c6a1837300da35ca066c031019a252c2fc8957006203344a5812f03d602143268afb051217944a7884507e23de207bc481080a1f143e487d70e9a03d46e0845b0a6103364ab812f03d600c42e88891010a1b2c25d8689108e213c4288a73180a1c54066809d0d5a03dc2b085690aca33f4656836702aa3df4262894d140e0f2c2d181b10c490556344884d18b2298c5ae829d0f7d03de09781eb15d5033609781eb0d12213c602803118ee33f45e14031852e033433c89570062254c09781e30d06214438a884d18b2211c3f98a7315a605ac35689552376224404280f702fa2dbc13b85b90cea0efc2548461027e0e7c1d08b4d06ce0c1419589490e12333c191832502aa057c039809513c6137423d8553129904fe23081ab0b32161c09f852e82fb03dc066803112a604bc0f1868310a21c544268a1318b2211c3f9816b0d5a25548dd8891010a186430d817d03620d2421b87a5035606c433c858709821114339834d0b320c220bec9570062254c30d86190c2a033409781e30d06214438a884714e605ac3568891073e0e841b38305065625243848ccf02be1b1c26e8be3129903de066803112a604bc0f1895523762244042829d01ee1864333866b013229540e0890b025e078c341884f180a02142b485a081ef0a7414f812f0d06213c6028b6f037e076c3b7848d0a01028e25d8a3d01463cb40d5828c819b00c44a9812f03c61a0c4228aad010a25540668881108e29cc5038298819b0a4c06680ed02fa18ec07b417d810a1aa44a4803112a604bc0f1895514aa07d42a140f7810a1aa44a48a1d010a00c44a9812f03c61a0c4288715109e30144228aad108e2b4c4aa889101ee1ffc1ff81d5014a05f40c48754814b13043de80a5171619942cd41d58d06211455687ff07fe19044278c05150e2f2c2468d911b8e199437c84c10c66075470340f792aa190431f812f03c61a0c4278c05010a044c4a68a87091a2e7c07b40cd810a0a4c354803112a604bc0f18683109e30144228aad109a284c42387f302d61ab44aa91bb0d962e6414d8b0f050618ec31f8113129a2a1c0668c4d07920f4424685610982115c55c87d708361392066c08505261aa4066429b810a0a5c0f1803112a625540978891018e0a66089894c818f1a0c4278c05109a284c5438c4d07921234201828f0f921f0c06384710fd609da14bc12f03c61a0c4278c0500b60212149c031025e078c341884723761fda147c4030f8a1f2431981f708e10a3628087eb16b5078e034812e82d704bc034803112a6256c123812e822318dc06d8d1b194d03365018948809712ec339829d00960fe405185690a0a1c742d18099036638d48a8404b897609542138111084100c609781eb0062252c344884f180a21343c68c5909760334213842100960954088ce350a81012e042812f03d61a244238a9b0095033604280311296255409781eb0d1221145568881129e213c602884d18b2211c54d83f9019a012e4ab828f0095033625d812f112219cc262894d079602642d140a38976168425a809880970214018894b12aa04bc0f58689108a2ab4440894f0c76255c02581e30b99012e3068113212900c601880cd010a0a3409781eb009617fc49881b30d1221144278aad180a028c4a78cfd0ffe2e542d040cd80620a3402580a315de05aa051cf810c6d00c6042812f051a07ac44880a30d12213c4288c050e2a17fc018851b0a2624c44a681b3150e12345d5805b0b4603342b084a9097210e43968407073e0e841b387f50656255c377894911be329c0884031909e30144228aad129e33f43ff803107e2253421c852109522d0449840a3851a028a147c61519621982051c12f03d602142ff8aef129a1a0c01880a3129d0a3609783bf07c631344a640a38bfe028c21f90770b9e078e0f1863685131a1409742879d5e3c2213fcb111782382a13dc82f0afd02b635280ac8477158c1f440798ada) (q (ReplayFast.packedGroup 6 0x542004c00315de044c04f8009019a07ac001818f01aa1a0c4228aad04821314341884715ae29444288715108a2ab43cd8085049a0cb43548b3b026e075c6ea81d11be20efc10c897b12ea158c3ff8dc7046a1fda10cc683109e3014426878d09760884214842113320fe46158218849b2d0c4b44241819a021415184c512d2257c440916082a313140a88e590dfe1e8211ac5ad0df9088613f8084839b189c233411380062bbc00187e9013e0024066808503d6063c31381cd11be1b8c1b981131f5a025c12086112256296c2b181d1065611040988847151a380a0e6c627032f2d4c1b9418f8012027c0f582b081ab002404f80cd06e6044c52d8845155a0732016c2a5058d0026001801f02ee35ac3f4896b06da027c0f58a6b0531000e001811d001204842d2809f005a03340cb80a9065a0a8c04286a902f613140a380010fee1da43b38763103a20b43dc879d1412241c09b8fdb01aa0da4141864103ee063c1ff8d870e3d03562d287f7103a035209bc6a9026e157a0fec1210b4a0cb415186a902f6051c00087f70ed21d8c3d6881d0f7228246c981d7120e3f6c06ac6f901aa18643f583490a0213042008b0e81ab16943b487b90fee20b440e8e530ce219d4396845d0a5d002604f802d019a000c0cb80a9065a174406a82e3098a020c0a38001002200243d0879d07e22b4452b84fa81ab00b400180d50fda00442628001028e17440418c5b0f41002632684c5019a0a8c1018b0d00121e842fc88531cb2184a0ebc3691cb90556110858681ab174404f802d019a000c0cb80a9065a0a8c56b879b05760744041801100130214354864d06e607f40e78cad000f089c19e4003832e027c01680cd010a13640f582b50006259c4d786a905460cb43418dd5108e2134422885115ae1e6c62c8aad0e2a2cec6c98005000e3c145a68259049a0da40d980d5062e115c3a18e60800f2cec04284c5132e158c6e38132800b1aa46944003856a027c0f5802d019a021426c8683108e21144278ad315ae1e6c5568c051636000c35482a3065a0a8406982bd0b5209f40538b99098a164a001c09f005a0214066819703d60ad4341884715a62c6c4288715109e30145668845155a2134509878d18b21fcc56b86cb09b225a42d281c7056e46c40a284c512c6001c2b180af14720294002800903ae07dc6c385bb0046097400186bd1bb619ac11a41458b4a0552003c4d90d5a258c0a28563173202bc4408a39000e37042f587eb0c322c6421e84e4856f021426c82a5054e13140a24155809619040aa414592c6158c3ff8b99015e22040a242a19a3e03320aac4bb02aa0a8412e427d8b4e1aa438586b50e7a1e1415b827c85830fc410187a0856f1c7c1838e60856b027c0f5802d0d0a211455683730226073604287ff17320fc407690710569065e0e68373005a0df4276912b11be065c0fd82e0839b0044262809f03d61a144228aad022600b40428373173203b415b808506fa0b840e68cb506520d5c2888018856f07ac3428845155a02143ff83f1173203b43d882b584123262158c113010a158c575897c84ff158c575425d82ca168a02ac75b00a908c60eb8f86831b16742cd805b09720592052c685108a2ab427c83ff10a21c544278c05108e2b4c052818d03561d52093c2e30106049a0aac61916a9051651c83ff04ba17aa057c1b1162500b600f8145005a107404f8185098a02bc097811d0152051c1b682a31ada3dd409685a503b20482057ce29015d051600f814502ee15520a2c09f005a10747148011015f06143528373037207ac0898685108e21143f98a69155a2ad426186d50b02330c27e85870a0a051411886330f8e02bc20285d30fed05161d5852e81bf0514192402d813e00b400f84c51c52061435280df02f605340978147023a02a41b68017106e21cc43b887907ee1e6c0aa8c59180a37cc25a813708e5037e0c286a506e607ac0898685108a29a45568f67151e330c31d910f07e20fec5b690fc805b007c01684c501bd00b61b98e29030a1a9404f81eb0d0a21145348315155a00b210bc44b0c19076617a81d881bf06140a3814d023a037c10b812107f609fa10bc18506e6085c43a8ad10aee082417a8c7d152a0dec076850307e2081c00842178aee1a9476283151179037e1b9801d028e06140a68c3b024223c4104815f042e2a24008409b88d23e7a022c679008a255a016c18506e6044c4e28f270d4a15dc01683670136037a14cc299003d041e2cd85630ace2682045c08b020d027e177809e8437078410d42a985c6027e2628373097e07ec04f428b82ee1b1210dc1fb10320b7410d819d05160e1a150c5a50c7e298214dc6a50ace2b5214cca8f03090a5e286814e8527399c2ee42258c8a0892107c64f041d0a36306825100e50a260a7814d000228fa0b1c4fd09ba03b40b142778b4a18f46a5425d8b2e1faa11bc63b0c19083e12e860c840b3e7c19241998c6e051a01fc5f3165238dc10189cf0b8e195c1d98a25033200fc17041e387ce2a0c82841db95d21b0c12f8f9e83ab1c945cf419f9746159c037819e837f19e42b383fd0da9067e12f807283130d4c5578fc90869045608a809282fb36840b9c43b025905960d881ab0dbd05563f98906824b0ffc1e48bb2818f1fcc3fb853305521c7a036c2f1108e21145398aad09ba) (ReplayFast.packedGroup 6 0x2b5c6de88510e2a213462c85710ae603f433c86d11e0e020414e875b1c1a1892040c0811c6a136a07ec5730ae2211c5398dbd10a21c544228a69109a316436b909b010202ce25c8ee081032e243968255067e0202049c6ad0006007c0228027002e07ac0bb816503221a0c4238ad31636213c602884514d2213462c8ac91b0e024c27a80fd0d06213462c8d87108e2b4c58d88510e2a213c602884514d215c42b980b30ae615c4341884d18b2361c4228a691882211c5698b1b10a21c544278c05142625548dd8a551622015c0ae847104ba1f2425d8a15189906460f5829b0d0621145348989020608820b2c003003e0114013801703d61a0c4238ad31636211453481771bc236c431e89af01ba1a94353896902a30a04037c06f04be3e7c6684017804e01140bb801f000609b400b8de117e5005e0f68681108a213c5348c05090a005a013c04502ee009c06ac5f304e102ee6c5811300de0a02013cb030176009c06a801e81fb1b740c58d9106e20dbc25981e48177007c01381c9008a05dc04989971aa63b1436e826d06ce07ac5c780ed04060b82049c04502ee007c3408bf3159209b40f580930d02213462c8d87108e29cc549884f180a02ec36e8d9106e20dbc0f240bb8d02213462c8d87108e29cc54988510e2a213c602857319fa02ce06e80b30da21cb468340938ae212cc0c54027839201140bb801f0c76190c340884f10a2301438a801703d602ec01388a912a6042465c896701fa024c14f833f074206447aa40fd8c8a190c07e85010d9e06ac6398692804f1a044278c05108e2b5c56986450c86054430d86190cca09740148025004e3d8c44841518d02213c602884715a62b2432286431e8207c46c8816506e21b3c28080dd0126017446c815083e31a044238ad31e821b3406e8dc3079e054650d894a8177190c31d80170d02211455685d1017635a41f8815081771a044238a731526213c60286450c8609e405d861b03e102ee340884f180a211c5398a9304f236444228aad15a62b24322864302ca0dc4367850108e2037404987c9129e017427c827b01763d3a0b2c68110a21c544278c050c8a190c36c8fbb1c0e3c140b240178d02211c3f981ed04da308400b85670a1a14cc221822e82cb05943aa42798d9a037467e426d9a3a01bc12f8e9f19a107260228177003e000c4c481c91de6088410c81eb0536040a110c89d130a1a042b688af108e2134427885115921b5436e8ad315ae31646028715031607b41b78d87096607ac4a68587038e02cc1a441c98006262400f81c90d0218ec7e58973109e301421d8c2b126d072631d89850d0221344278c59180a0724663897283e3186433281650b4107262b686450c86227405140d597e6040a05dce17141501160228010812736447088290808716bc0218829025d0116340884514d2024c00f80451caa05dc62080bb01ea25aa05dc6a50529024e340884514d2007c0228e55188225ac00f8045039239544268a1320b226e42eb81f5017607ac04981f08177035433c801f008a39544238ad31636072427a884514d20a644d8884d18b226e482c8a130bae015c5338ad714e62b2405d89571b1a28143a787c504420dc41b786d10df2062a110ca5f142a136a05dc17706a602ec6f6828b08f201cc54380c11d85035600f8045108e2b4c58d81c9108a29a414c89b106ca03540f580dd12ad072600f8045108e2b4c58d884f180a2b244cd89b1137215b46c88078808b1a040e4884514d2011400f90c903b5072602281c883b72a3c08141c9960609e400f404582ee011457481c90d863e7c23a8c34839305dc022804315d2000c551806f131a07ac342884714e6136c4278c05108a29a43f9801f0d4a27342b384850b3a04fc2cd4045808a05dc00181db017607220edc045000631ac0e482b108f22f6a0e4c98d03d61a144d8884714e6281c50d897c81bb2b4c56b81c714e627346108edf17fe36f41e24045860605dc00f829901ba1a9402280430391011614c80dd003e1a941818177008a02ec0e4c1eb0d0a255c5358d9d150e211454780d106e207244cd40bb86a61b0a022c04518d611e405d40dd82ee037407acae903b601bc55140dd82ee0114037825f1f3e1b0c05dc2990c2a0adc039826d1f3e0b445d78f52808b0a640bb82c309de1b241958f9f08b226c40f58685108a007c4ab884715ae02ec4288715155a29cc56982b5133603746d38dbd0542071c3f58221008a1d1406480f485870a6430a82b1056f26c415ac01f03d6255c342884f180a21343c68c59108e29cc56982b503b2474a15ac99b1e8225f46828dbd173615b43b542b186a60a2a150c0cf1dea0ee451b400d8bfe1e5c0f78a7b02e23354551800c8533000c4c6428d8d4a15ec243852e84ff17e43b6427d85ca09460ec812c849b161c28083490fd60f445c5415d86de0a74222815d1c1a1c22120c46509b508d60e081f881ab000c1b380d4844329a455a89cd13b227ba10cc35306f1079628081cd8e5a1fac337418f8ca2193c009814b03ca09443028fa882a32b944d740eba01e2bdc0ce80ea8227278c14640d5910a0622004c587019218ca001c003001203540e6801081ab1314004800302a2044c06a81210c4e05340a3800107261fc43c68c57077e0c4c2e641518006044c0bb8d6a8227002400840d58c4e)))) (q (q (ReplayFast.packedGroup 6 0x49401780a90d5205ec177801100aa04b403884590c5a02646c8859d00b6024c0d287eb01062c643fd8ce281331aa41568805100620046448ad10fe608e426e80d9120e210a049c017010a02a43548003027a05ec2ce805b034a026404187fb105e14bc3378441046d020e6448ad102c501562d281250d5230445cf83d1100a200c403880115a2031c62c824b1732336c30d8054808b01040228010810303040e884dd14f228a2023c0110083005c04280030082011c313808b10ae01f63cb81ef00fe02e2023c681008201f44238a730532137426d80c1077e011c31b407d8d02005c0428299108e29cc26e884f180a0ab4246899b00f3213c6028845155a158c5cc80af18ea1cfa037c84f180a211455688470fe629cc4cc848d00b101b6246899b00b3136c26e85630ffe2e645e58c751d96107c07b405182d6258a023cf9d1b660f7a020c0170006010402389890d02211c53984dd018201b40018017008e2624340884f180a02144cb85631626014446a4047802e01040238681108e29cc26e80c100b201b64fc808b0d7610d202cc047002e02140208681108e213c6028845109a284c62c802f008a016402bc6a90496016c53984db079213745498d05155a1fcc502848d00ae169439487f7055618cc2c384c105060734057828e80b3211c53984dd109e30144228aad12c6158c5898c75034a01b449940579332158c3ff8b99179631d407b4051834a01b2023c02f002e01041568085000625843408847108a213c3f98c05008e27e40a9808f0116262c5e886bb03a23f82023c05b155a1aa444e89850496158c3ff8b250b3614bc09c84b90756039a022c01709aa00bc04280030c9a014442b862f0486184c1de80bd15ed010600b800313620ab4020898d0d02211c5698a73008900be00b800306a60df40178188808b24342dd8d9920b207fc4be402794e6280453984db07922ffc325802680870284102402794e61fcc26e841b0a65005e001801f02ee011400b813d004e011c09080570c4e0e5452386c1025e016407a83550d4a159c0cf86d515ea010c096843b028d0166022817700ae189c3608a4702ea0e54001807c80af005c0238121004e000c09e817b003e047403780590d4a1b5413b887510e621dc0df80b1102632245df87ef0fe631643828b1109c214bc6c3805703820a340ab83ab1181016602c8017000604f40228177003e09b40978083008a05dc0a8406f80b2042400f4059802e011c090811d0b4a009c001813d02f601140bb801f028e00044628c6d04da0ffc200812f1e7201e44098ad1177e3f6c6d3870501da07d402c887910f6301438a8081209201ba040c37106de0932037c07915a2369c6448d0510263f6c5df85a500de06ac34980f3073e19ac065406f94021af202cc8af16560932023c04502ee0354022801702ee007c02386a50d4e02b405489e70296022414082631905011e03788751912005c08e85d1004e000c09e801f008e281c0408a1b0299011e00b8059000604f40228177008e0544097801f010702a41b6817c808f011c0378879180a21d45688873002e0164097811d008a007c0a38d911b4e3a0c076808301760db404980a8817703b43cd812f02f6024c0548df3115637046ef85a70c95024e32781a318f20222041c045002e007c041836706da037c0544083802e1744041801e808f005c00f8567000202ec02c8003027a01140bb81510125009e02281770c76009c023406f802e01140238177003e01bc36e86db06ce02a436a86a5015a19443278013029644ac044406f808a011c00b8177003e15842b380bb0dae1a9c05680a900de063a05dc017003e159c022817706da05440544093825e05f405440598ba2011c00b811d000601140bb801f03da09b42b3805910f230145cf812d022a020609e856710e61fcc297853310ea32245038879180a2b4443b817b028e0314682848d020e330c2ce84db00b6370439688d7027e23fc3b3836f0385016600b801f02ee011413685671d8a1b6c0a382190151011e00b811d000604f40228177003e18ec31e86430c8a020409780bb008e024c43a80fd06ce0db41b880a911d6016207ecc89003e05dc0228017024202b4001813d0106281c7e5814c810704840a38b0707e2020c2f640bb825e048413e82e5029a06bc041812d097617b421d83f1028e000471c4093803e05dc02280170c7602b40978003027a011c04940ad8d4a1a9c05d80a88127011400b801f0c7a1914321863b0006024c1b3836d06e202a418a805981be18dc09e8147174601643d583cf0159037e6c5811306ae037a049c6d9003d011e097863d02421914321817b0002159c2b986cd0da60544112850101521c641968da1030e011c1cc88410b0a19a450d83d1029a370c3ab4081808a005c00f863b02ee34740f6826d0ace020443988790fe630142978b9f088204b430689e300c2365a040c26d0ace07b431e81210db20d9c807401782ee011400b80270c76000c1ca81eb0c4e1b045238175003e0a6c07a807d86ba09ac0a440278c4e1b0452381750c1e18341308a1900e5005e013804502ee007c00186ad002e07ac3418847109a21145648ad314e631645348b1b02ca064404989af12a636f404086dd03162cac1b880b30966161c03e86f90e5a08b43bd833f08190206341884714e6) (q (ReplayFast.packedGroup 6 0xcac5238df7007e0154078896311ba24cc080846b04de05a40b780e3231e183c0e280e4807f009c00b800d019a07ac342884715ae001453980850036136c1df800b1be2074415d832b1676189c01f806f022225a2005c017001a03340f58685108e29cc042801b09b62a1c064884f180a123459a8ad71b7a009c5278845155a21345098c59000a16bc02d8059001601546d287f71336011c42f4059807e26e200dc00d0006005c06681eb0d0a211c56b8027149e213c602884d0f1a316401f8005010a262c14c862700360aec0e88df109d6014402c85ff03c501664e983d90c76012c4b94051800a13ac6f88627002e0df403f8051194e026c7ac4051817a3e2200dc005002e0034066808500060cac1968df712c20df45068097194e02fc0b4801a804f003400b80cd03d61a144288715109e30144228aad109a284c4238a73007e0214365867b05460a940288dbd150e2cd4549848d0566016c013829d1e2a0e641b382850bae24fc77e806e80a3005c00680cd054619ec00280850006262c4b0837d131a189c3518051130a2e6407682e105b6083410984ea80a318dc06d84ed002618ec59e806a80870a9433d8a39037a14142ed8779046900fe01680170cba021400681eb0d0a211c5398081109e30144228aad0fe61744036402d800a005c313803e804f0f141bb8c0680470904312833f19950016002811d004e005c0428003027a003406686cb0d5a008c17182e5025a00b43f68803103a10ec02d848d0242023c2d2817b028e00041c981251e7216740a681a502c6020c3f287fb14123f6c02f843d0d7a1f7406c8dc10d521392016c005002e0034066802305ca04b41718003010a047401381210b4a04f45698a731fb636f450084db09ba1f4c10882af0c2a00440dc87f70d5202a41be82db01fe391446f82170085008e0018017010a00340668005023a009c09e86cb005a1eb43f68803103a123402d8059004606c4420834100a20e841518538804702142468121011e022c0118172811f18641e88c7b1a09008e0d980cf14ee222c08d8b4d0045022e042805b02f61b2c15180a90116280c2b0858d0b3609cc25c837711060632045c63b1f8e07d403588df002101660428147000207f45d18b99015204b4076837d1fa100b600b8003001a0334002811d004e048409e817b15a629cc56b8fdb1b7a341450084db07461f4c38383c9005a185400882bb06560cb4054802f941a27c404b809511be1832013c017000a000c00680cd010a04f401788030cba051c0008edd1746009a028c0d106821e52017c11d14e62cd45038027825a07640a64005802e00340f58051000a033401380850d0a211c5398b35127a36744278c05091a26bc4228aad109a284c01786a912ce0df402a8efd132d015602d84db0ac62e641c98ecb1136082c0fb8200805f213462c8085108e29cc5498dbd135e213c602848d1b3a136c02d800b00aa00ba005c5ab0b5a18cc00584c10f8238d41f983d480ab29cc59a893d1a52259c023c37d1df900be4238a7309b636f44278c05108a2ab43f9899700aa158c5928ecb1a52226c3ed852e804f001400681eb00a2005c06680850d0a211c5398d051b7a2a4c4278c05109a284c56b8a87166a12346ce84db0e0e0f2459d802701a6011c33b805b0d7a0ebc037402794e6136c1e48d051b7a2a4c3f98679005a009c3af87d90aca0502002c00300a2262c41c800d03d61a144288715109e30144268a13002e033404286cb005e06c442083410b3a016c2228569000a0dda017c003002e003406681eb00a21a14423884d18b2284c4228aad109e30144c4808515a61e3444e898b15ae071c0a28059130a2634566808b0cf200bc04c8349011e05e446f8a0309da02d42c689f51f3e085c0829036813311646c38f9f0c7602d2047c37d0e3613047e381f505c203b408089370366012408c408b908e213c6028989010a2b4c44e898b15ae071c41c87f71a520a9c246884717fe213c602884d18b22b4c045861909561d6c0aa408b909a284c42387f305220d245638597098204ec58783ab0a69016656b8ad31312071c4c5889d010a158c5cc87ff015e029407683ff1f8e361c0fa83a3005a150c0174051801a07ac00b80cd010a174404080510d0a2a1c4238845109e033c53987f3155a301449e848d00b210ec4cb40518102005c00686ad03d60334045864d019a02140f58685108e29cc6de8d051526213c6028845155a1fcc56b8ad30ba21b2c0e38291087a2b1c58c80470d522a1c24684db00b6106c1e484e50ac2280c6568aff00a1011e342884714e636f4569804717fe1f9c15382110615022e0428685108e29cc549884f180a211455687f315ae2b4c2e881c7091a00d402c81b90c6e266a040c003001a07ac00b8685108a2ab4042898d04061e841f887ff02a62612038c05b09b6158c3ff8edd1d96226c18e4055909e30144228aad108e29cc11d8996808f19ec342884715ae29cc68280d317fe169c020c1df047e0afa017c8390a8a2582006c017001a00bc0238627011500be00680170006010409e82ad023a19740478121002227e404586bb005d01166448160805f0bbc16680811fc100360018041027a051c000802f0f2e003418880c1029a045c090402f8082000c09e811d028e005c0428001008a04845da814d0b4a) (ReplayFast.packedGroup 6 0x14a033c00300cd019600180648247001c0914155800e06020a9c0030369054600383b0829f000c31c414b800e0eb20a4c007113d050600190c0827f001c78d413b800e1eca09ac007184104c6003909a8253000c6b34125800e2a7a08dc00713b1046600389cc822f000c11941158006069a089c0030b8104460038b22821b000c0e54107800606da080c00316b103f600187a681f3001c72440f7800604a207ac007172103ce00181ac81e3001c20c40e780063392072c0030329038e001917c81bf001c8d340dd800e466a06ac0031065034e001904a80ef000c03b40d18006064a067c00320f1032e0039074818f000c87d40c58006427a05fc003219502f6001906a8177001c5f640b9800e3b7a05ac0071a5102c60038bba8123001c04840af800e3e82056c007156902960038aa08147001c72140a1800e1d9a04ec0070ec9026e00387f68133001c6244097800e323204ac00714d9024e00188b8811f001c36a408b800e1b5a041c0070a5d0206001814e80df000c4ad406d80060272035c0031289018e001899080bb000c4de40598006272a02ac00313010116001899e806f000c1b14035800626d2017c0070d5d009e00386b08037000c4b74015800600544da801b010a1a0c4238a9b02d9006e0018015136a26dc02289af12a600d42b38c7f021900560018045002a091c4de40158006001c00a80cd010a011400b84d90b4a1a0c423884d108a213c5698a9b18b21e345098aad180a2c6c0138fdb001602740a289f9044602bc3ff856307fe1fdc05282a71b0e006a013c015010a1a0c4238a9b00790056022801512aa2a1400189bd1536091200ac003008a005c341884715a62a6c58d8015139609144ae40158006001c341884514d22134509884715362b4c2d2801512b601546108058802b1a0c4228a69109a284c0178aad108e009c2628014804f009c0038683108e2a6c2d28ad300aa2114534884d1426308401b4015800e16943fb8bff054e000c00389cb1172267c00a85810df90166612803680ab001c31186b104ae16ea028c0070d06211453481e7184a0a42022c003000e01144da84471541011602280850d06211c54d803d00a100ee001803b07020192028c045002e002c3418845155a13140018085133e0b043ff404780060fc43268845155a211c3cd80cd133e396430984f9044e1584656836710fa001c1518a8a808b007c00b8185004201140038683108e2a6c6648e43007a001c341884f180a21145348847008222a41a4856705363fec11286651f05011600188b9136a1a0c14d8cbf0ace2134427863b0c8a31646028cc701462602020c0070c3a2fda01fc20f00c500d60c280168043000c4a9824712b5005e00b811d0042000c003814f027a04842d28617025e3a1c35788671026322455b860309ba04f2010c003000e005c08e814f0c2e04f43578867191232340a6812f166a094200bc0070006005c4a689891596264200bc003000e00840f58035002e00fa01ac1eb000e000c03b884f180a21145348847117200fc01a808501ba007a01ac00717fe1fcc56b8a7315a62a1c6de8d0500b6367462680350c060f245e38e8d0bba0cd43af87d9028100fe001800718ce256a01bc007035100b60018007010e053c00080f9028d00864da8b9112a5005e342884714e62b5c54d8021005a00dc0038016805b1a14423867b005900de2d485a71a0a0102017c0070c924562016c00715a629cc54d8bff0fee3a0466482a70422450426f4027800e0d2c550401b80be0a443e0859707a608c200bc687108e2ffc0038681108e2a6c7408a9d0fce0a9c10891691f0d00360038685108a2ab45348581099d002e00189c2800f000c01b400588d209a2001c003001604f400285af002e003406680850d5a006c313802d005e02a435482a3065a00fc3d687ed100620b4003804504b2093c01382e305ca04b41af814700023b742ce814d034a0e3c0418fde804f0a7c04280a9065a0a8c35481210f2a075c1cc83a114ee20540648367025a1e2c01385ad0ec9011600586ad0006005c00680050b5e006c313802d005e00fc3d687ed100620b40038085027a03340548121008a0b8c1af800b002e00340668003010a04f400d802d024200bc054803f0f5a1fb440186ad000a16bc313882d000e0114172812d05c601740a380011dba024c0a64045853e0cb4151879503ae0e641d080cf01920d9c09680270456074c81c8814804f05ec0138efd028d009e40b8bca800f0214066813d0152011419682a30d5205ec01386250972119422f8b571796166c26d81a50366051c2b087df025a27e40808a590f6a14d409880e30c1e001c3774027827a02a4022802702f6014402386f90b460e5c33a4051865a0a8c0bd879503ae033c0c6812d08760002022c32d036236f406881350089011e3ad8120807f005c00680cd0016006c01780a9065a021435480050c4e000c09e8a7315ae1fcc26d83bf11ba37c422081d10a5e20542738000805f00b409080050c4e005c001808506fa333c0178357007e171c4089095029a3d646258198807f005c0788050804f123409b8a591001006e008800b8006003400b80cd03d61a144278c05108a2ab44268a13108e2b5c53980050b5e0214013801b150e2cd424680c909b60efc00586271be2171c0e88b3b0576))) (q (ReplayFast.packedGroup 6 0x124031803300ad01260958002808f010400a8683108e2a6c3f98003005e18541788031000602147a588d301560cac04185570595010e00183e301c21484279837311c201847ce40418d06211c54d80dc8077054c02a4033823e000a018c00305e20d7a00bca9b22ad005600a805d00b202fc04a4015803e005401888ad002e25a2018c01518c6225404a804101d20dbc028401786ea1a0a00ac01f002e0052010cde11de5005e0818683108a29a431e80c4802b318c4b44007855a000e00385d1002a020409781a1002e0b8c172812d0876000c0938c7d010e0d9c018811d0c2e00042114003802a02a40038015025e005c13e8021010a0b94096843b01023a6c08e86170005008600a812f0102005c172812d0876021c0008032802f005400b8087004200ec0034021800e005400b808700da1f840084017802e0084018c007002a051c097817b010217cc586863b006202a403387ed15a22a6c43a8043009100c600a812f0102373c7d74021802e001c00a812f010210ec2098031025a0d9c0548dcf0f5a37aa00ac01500d20054341884514d2213462c884715360084023894f002a03344ae815100de22440038e370c7633bc01380f90e4d011e00a80210d0621145348015019a25740038e37006218ec6db4015814a011c03181eb00ca0114342884f180a2114556884714e600542d780070ba201c405281eb00ca01143428845155a29a400a8007009e019e71b8203139e30dc1f8840880cb029400380650cba0162032c1eb0d06040c0528007002a213c6028175167e0152023c0a5001602940f58015000e2bbc341884514d21314022806500b219340238ae080cb013c0c28ec51e4e18ec1b382b90015013e003801b11d2310201dc37d00ca014a018ce37139e30dc209402d823205ba011c06d01e5001e0168031000e028401d82e305ca04b403380a90546048404081a1010a008c09e81611f6a16ac2d6886710c232243c78a59026e01cc50080811b9e20b47d385ad0b5605ec2cb8133066e0a4430e875b01be12b402740738546190431f809b1b7e013a033c37d05b6019c07f88de8047001c0168031010a008c0a38121010202a41518dcf00e61fb408e8aef1102053201dc0a1000e02040168031010a00ec09e8fb510ce322459a812d014602a4053c37d00ce03ec46f40a3805a021400380810046051c0188fb510ce322459a886d0e2a218452c8ad1024206840bd82a301e204dc0eb8161019216ac2d681690dfa18cc2ba87471c09028600380108137020431f84c1009e1dfc09c8dcb1bb901ce2d29197013a218201dc02d010a001c0118147024202040d08031002e01cc0bf8c4b002202a4061886710d22184436814d0546110462c8a590f6a1c541f180a1026e05940eb88dd0b5616b409c86150076013a011c007005a01b4004c9f90021001e0168031010a07ac00a85af0136029c049805d00c6296c423884d108a29cc62c8aad001602cc0228a391b7a001c196833f00360df4033863b11be03ec0bc80c701461d4a003c0a7005a00c402e8a5b108e29cc042809b00c602cc6de8045108a2ab451c800b03d600544288715109a284c62c8ad7012616bc004801b06fa019c31d88df02f21d4c011867b088a001a004c02d0062296c4288715108e1e6c56b808503d60a8c05a813703ae044415e85ad001102ce01680b7014f00b40528030813700b401881eb002a021403980e70166017400d804514b60cb41518dd5108e213442288510016026c56b879b0f1a2ab438a86611d1a04dc0eb81d10b9a0efc1f180550282145c2128a39014e043c10540e7816600b405bc06d13f2002a059c02d006207ac00a807314b602dc423407380a60df404284c906e613b4653912b0ca6039c0b3826900e5012608c88af02a2161a016c01f0092048431e8081034202cc0168109020d02ce09084c50c7a02040d0800117f5012600f80f502da13140f58685109e2b346e2884514d2213462c884714e6007c0ad806f00ba044c094806300d604d408c813b022a11bc6de850101661c641f9804882b707ac3428847108a29a44278acd1b8a30144268c59153605f46d88931004e056c08c81d4814b07ac052417d83d6430c341416d803e05f407ac16d03d61a144228a6901ea36c45b2894e82fb07ac00f8683108e211454d8a691dfa0d9c04581291da236c2078c2a3067203c203dc48900f501c602c8071010905de1b3815c82eb17c420741738172161c640834882df32fc02086de8147119431240278c3e19bc12980268087028c07c804280e709d4039416d81a60562091c1fb043902c61bd8888805b00b409e40a58686029203ac0130822081a01dc4830246087a00bc015023a05b4097801709b2004403680810c2e021403a81210fc231dc01d800280eb0214040803d10d6301443087b510d231644338bbf1026185c2d28b8b0ce202c405480f3000201d45e1845d074e348c24a40f395e20dfc68d818301e502c615180b082db005408e8017010e02040d0812f06c221845348617192a074426280011972023c05488bd15120dca0b5c63b0115010e1248348800f001c0214169800e0a4a0b2c0071649000e001828882c7000c14b4161800e0a1a0acc00302b1057600387d082af000c66240ef800e03ba06cc00701b1030e00180c280eb000c03a40538006) (q (ReplayFast.packedGroup 6 0xc40058007000204f40078097029900060008005001a014c0048002801b002c00380a9006204f455288671912000426e80c100c100260218a88800b002c0038121010e18f4004814d000212ec65d80df028e001c0088615000a0432004c0670003002c00380d1010a048408e85a50c2e00f4433886910d62b445df8c59180a1d6c0048147000200343388b990f220364085820a8013001c036800901a100360038001173e04b2005c081000f001c00580530026002c042800d000e005442b8003800618a402780708027002c00380530016001c036837d17f2302c1b988df033644aa005c00b00720032005c0130016004c0948059002e01ac00680151772211453480d3011d004e00c8013001a005c171804100c9006600982e3001a001c0208071009a0cac1f28cc11719004e0068039003e0064341884514d2211c54d8ac9002622b44cc811b023202bc2f1809902e5004e00c80170d06213c5668dc5108a29a44288715180a211c54d863d0026005c66b89388033003400a89c5001a005472a8683108e2a6c048800d002a2114534884d18b222c4013802d0205005600b8007098a00143148637009e014402d82d5194d004e09881b30296050a002c1030c6e036c00e823d000a3d62006c00d0016005c006806b0062018c340884f180a21145568013010a001c011816318ea0112009c00d00b200c4031801700d62ee44228a690232214438a884f180a213462c884714e60bac01a8113026a02e42808013002a035c0454013812604a46c38d49039900360068013010a006c07b400d800e004c0068053010a011c3268373029e23ac58583810031004e00680130406001c00b803b00ae01541bd8c2f02bd004e0068681108a29a4003803b0406015c02a883f01620d9c009841513d2012481d401586ce0152006c00d010a005400dc00706061a040928c4d108e0d1c1a2802914e62a6c3f984dd005e119402f843d0fba1d8405d83a700f500560188017126e26241758246801b006c0188017002a03f401080e50d02211c54d8a73027e2b4c58d884514d200bc0928b9d0482096c0568727001a19146774015800e005431b4017804a005c034804a802f00fc0128035010a0164081804500ee213442280ad142629a40058119023614143bc8037000e005400b8203005620fc03a8264802f005c012812900ba3f1c5e881bb03f1005e0128615002e00cc025c06300c203040b140338066001a00bc017007f0094003803f00b210ec02285770096056200bc025010a016400b8063006a040c0228077109a21145098a69015a046c08c85050ef2313408085b103b20274094805d046a3f1a025c17700a9011e3268196807f029c029402d842a00b2012c02508da00fc003806d00de007c3408125108a0cac114403f804a00dc003803f0112010c104804b039e0c6c16c403f800e0094015846d00da01bc00f8681108e2a6c6488615007e033a015c37b01f50096012800700da01bc015804680df0df45fc8c0b01f63572023c01f004a0e2c07e4025804a00ae023806e804b01b40039113020600940798052804b007c07285670a1a1a040ae80ef024a0554015802506de0e2430f816e800701f4001407194f6000a037cd63000501a6476800280cf1a7400140659e66000a030c7970005016e55e800280af2bdc0014055a01e000a028c3d70005013e1a88002809b3d5c001404b8596000a021c1e9000501060f7800280770bbc001403785e2000a019c00305a6302200ac00303c22a22003c003000e0b8c00a803303de1e5c53d80d502e200dc133812300f900ce0198015000e0bac0354015800600540f781f311da29ec06a80bd0b9a01fc1f340339862037200ac015002e1a044238a731536037401d4017897e000a00ac003002a07fc3408847109a21144278a9b18b2284c60280dd006500560018007002e005402082e303de3cca00ac003000e005c17180210406403c57b808d18ca06741c3804b0086005462382070015012e003801700420b8c13f402185d6045a00bc003004210ec0ec8203201e2bdc0468c650bda0eec20b40158006001c1718a4d0d02211c00a80168043000c020804b03de1e5c06a80c10b9a0efc00f8681108e21145398a6909c60082025c157003e1a041b6884514d2032c00f800705c635c41b381da809305ac4e2403b807600d2023c32b0249010600182a9000d006e6188148800f006c02080070d062114556865d008a000c101900f15ee0e140768c2309fe0fc42f6404380060bbc1018af70876407c026821b0209006e020801b0d06211453480591972042406940418006001c0208685108e2a6c017861503b900e61888002802f229c00b4031813e000a00ac0eb0005003e35c8002800f005404280070062024c00d806b0d12211c427885114e6301438a8113001e018c2468d4900b6168c30488cc801f00543448845155a000c04282ef001d00c600a8085000e1a144238a9b11a601b44fc8685108e2a6c07180ab1755001e00a8085008e024c02e806d0092001c02a8689109a21144278c590f1a2ab4602804b110218ec00580450cc200e2003c007010a010c031807702c6213c0188c05008a123403c4049808e01740498015010a00d43418847109a21144278ad318b21e345098c050066015425d8a75028900ce01a801b010a) (ReplayFast.packedGroup 0 0x401c8007023a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467308 : (runProg 6 (evenMask 217) (s2467308,get4 s2467308 0) p2467308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h53 h56 h58 h59 h64 h84 h91 h96 h105 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u27 := (R u91 Z1322 91)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467308 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z931 84),Z1763,(R u84 Z2693 84)⟩,⟨⟨(R u71 Z302 71),Z3897,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1127 7),(R u7 Z1965 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z510 91),Z3983,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u84 Z1421 84),(R (R Z2195 u44 44) u59 59),Z3321⟩,⟨⟨(R u7 Z695 7),Z4111,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1576,Z2401,Z3521⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,(R u84 Z1001 84),(R (R Z1820 u44 44) u52 52),Z2770⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3919,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1213 u96 96) u120 120),(R u71 Z2002 71),(R u57 Z3111 57)⟩,⟨⟨Z562,(R Z4005 u53 53),Z562,Z562⟩,Z1468,Z2264,Z3372⟩,⟨⟨(R u71 Z732 71),Z4131,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 Z1613 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3841,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1048,Z1852,(R u56 Z2813 56)⟩,⟨⟨Z421,Z3939,Z421,Z421⟩,(R Z1294 u58 58),(R (R Z2062 u112 112) u120 120),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z610,(R Z4027 u53 53),Z610,Z610⟩,(R u32 Z1493 32),(R u105 Z2309 105),Z3415⟩,⟨⟨(R u1 Z806 1),(R Z4159 u53 53),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1695,Z2579,Z3641⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3873,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),(R u6 Z1918 6),(R Z2856 u120 120)⟩,⟨⟨Z463,Z3961,Z463,Z463⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3245⟩,⟨⟨(R Z656 u46 46),Z4079,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1530 u96 96),Z2382,Z3446⟩,⟨(R u84 Z873 84),Z1731,Z2627,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z939 91),Z1775,Z2736⟩,⟨⟨(R u71 Z310 71),Z3901,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),(R u7 Z1973 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z522,Z3991,Z522,Z522⟩,Z1434,(R u105 Z2200 105),Z3327⟩,⟨⟨(R u7 Z703 7),Z4116,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1588 32),Z2424,Z3540⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3825,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1006,(R (R Z1825 u44 44) u52 52),Z2785⟩,⟨⟨(R u1 Z373 1),Z3925,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1234 57),Z2011,(R u57 Z3124 57)⟩,⟨⟨Z576,Z4011,Z576,Z576⟩,(R (R Z1480 u89 89) u125 125),(R Z2271 u112 112),Z3378⟩,⟨⟨(R u48 Z746 48),Z4137,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u1 Z1650 1),(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1057,Z1881,Z2824⟩,⟨⟨Z431,Z3943,Z431,Z431⟩,Z1312,(R u121 (R u105 Z2098 105) 121),(R Z3210 u122 122)⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,Z1499,(R u105 Z2320 105),Z3425⟩,⟨⟨(R u65 Z821 65),Z4166,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1701,(R (R Z2589 u113 113) u122 122),Z3651⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3877,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1099 70),(R u70 Z1938 70),(R u56 Z2869 56)⟩,⟨⟨Z471,Z3967,Z471,Z471⟩,Z1391,(R u105 Z2147 105),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4084,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1536 32),(R u48 Z2386 48),Z3477⟩,⟨Z880,Z1742,(R (R Z2644 u113 113) u123 123),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z981 84),Z1784,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3907,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R u7 Z1978 7),Z3098⟩,⟨⟨Z530,Z3995,Z530,Z530⟩,Z1450,(R Z2221 u123 123),Z3335⟩,⟨⟨(R u71 Z717 71),Z4121,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1595 32),(R Z2430 u112 112),Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3829,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1029 u5 5) u53 53),Z1840,Z2796⟩,⟨⟨(R u1 Z385 1),(R Z3929 u53 53),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1274,(R u56 Z2017 56),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z580,Z4016,Z580,Z580⟩,(R u32 Z1484 32),(R (R Z2298 u41 41) u46 46),Z3385⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z4148 u53 53),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1661 u41 41),Z2547,Z3618⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3864,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),Z1892,Z2845⟩,⟨⟨Z440,Z3951,Z440,Z440⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2106 105) 121),Z3227⟩,⟨⟨(R Z628 u69 69),Z4054,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1513,Z2365,Z3433⟩,⟨Z845,Z1710,Z2594,Z3656⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3881,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R u70 Z1946 70),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z481,Z3973,Z481,Z481⟩,(R u91 Z1404 91),Z2161,Z3291⟩,⟨⟨(R u70 Z676 70),Z4089,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1544 32),(R u48 Z2390 48),Z3489⟩,⟨Z889,Z1746,Z2676,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z993 84),Z1796,(R u56 Z2765 56)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3915,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u71 Z1994 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z552 u44 44),Z4001,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1454,Z2257,Z3351⟩,⟨⟨(R u71 Z726 71),Z4126,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2444 48),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1039,Z1848,(R Z2805 u120 120)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3935,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1286,(R u56 (R u48 Z2025 48) 56),Z3198⟩,⟨⟨Z599,Z4022,Z599,Z599⟩,Z1488,(R u105 Z2303 105),Z3408⟩,⟨⟨Z792,(R Z4153 u53 53),Z792,Z792⟩,(R u65 Z1679 65),(R (R Z2562 u52 52) u58 58),Z3629⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3868,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),Z1905,Z2850⟩,⟨⟨Z453,Z3957,Z453,Z453⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2117,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4060,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1525,(R Z2377 u112 112),Z3439⟩,⟨Z863,Z1722,(R Z2617 u52 52),Z3665⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3885,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),(R u70 Z1951 70),(R u57 Z2925 57)⟩,⟨⟨(R Z498 u27 27),Z3977,(R Z498 u27 27),(R Z498 u27 27)⟩,(R u91 Z1411 91),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3317⟩,⟨⟨Z686,Z4106,Z686,Z686⟩,(R u91 Z1571 91),Z2395,Z3501⟩,⟨(R (R Z919 u20 20) u27 27),Z1752,(R u84 Z2683 84),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 (R u84 Z933 84) 91),Z1768,(R Z2694 u120 120)⟩,⟨⟨(R u71 Z303 71),Z3898,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1129 7),(R u7 Z1967 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z512 91),Z3984,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1428,(R (R Z2196 u41 41) u59 59),Z3323⟩,⟨⟨(R u7 Z697 7),Z4112,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1578 91),Z2419,Z3522⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3791,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u84 Z1002 84),(R Z1821 u44 44),Z2771⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3920,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1223 57),(R u71 Z2003 71),(R u57 Z3112 57)⟩,⟨⟨Z568,(R Z4006 u53 53),Z568,Z568⟩,(R (R Z1476 u89 89) u125 125),Z2265,Z3373⟩,⟨⟨Z735,Z4133,Z735,Z735⟩,Z1640,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1051 u69 69),(R (R Z1875 u5 5) u53 53),(R u56 Z2814 56)⟩,⟨⟨Z424,Z3940,Z424,Z424⟩,(R Z1295 u58 58),(R (R Z2063 u112 112) u120 120),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z612,Z4029,Z612,Z612⟩,(R u32 Z1494 32),Z2311,Z3417⟩,⟨⟨(R u1 Z809 1),(R Z4160 u53 53),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1696,Z2580,Z3642⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3874,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),(R u6 Z1921 6),(R Z2857 u120 120)⟩,⟨⟨Z466,Z3962,Z466,Z466⟩,Z1375,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3246⟩,⟨⟨(R u70 Z661 70),Z4080,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1531 u96 96),(R u48 Z2383 48),Z3454⟩,⟨(R u84 Z875 84),Z1733,Z2630,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z942 91),Z1777,Z2742⟩,⟨⟨(R u71 Z311 71),Z3902,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R u7 Z1974 7),Z3095⟩,⟨⟨Z527,Z3992,Z527,Z527⟩,Z1438,(R u105 Z2209 105),Z3328⟩,⟨⟨(R u7 Z704 7),Z4117,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1590 32),Z2425,Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3826,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1009,Z1828,Z2786⟩,⟨⟨(R u1 Z376 1),Z3926,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1235 57),(R u48 Z2013 48),(R Z3129 u53 53)⟩,⟨⟨Z577,Z4012,Z577,Z577⟩,Z1481,(R Z2272 u112 112),Z3380⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4138,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u1 Z1653 1),(R u57 Z2502 57),Z3614⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3861,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u6 Z1060 6),Z1884,(R Z2832 u53 53)⟩,⟨⟨Z433,Z3944,Z433,Z433⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2100 105) 121),Z3211⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,Z1500,(R Z2326 u125 125),Z3427⟩,⟨⟨(R u65 Z824 65),Z4167,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1704,(R (R Z2591 u113 113) u122 122),Z3652⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3878,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1100 70),(R u70 Z1940 70),(R u56 Z2875 56)⟩,⟨⟨Z472,Z3968,Z472,Z472⟩,(R u32 Z1394 32),(R u105 Z2148 105),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),(R Z4085 u53 53),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1537 32),(R u48 Z2387 48),Z3479⟩,⟨(R u84 Z882 84),Z1743,(R Z2645 u123 123),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z986 84),Z1786,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z315,Z3908,Z315,Z315⟩,(R u71 Z1152 71),(R u71 Z1988 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z538,Z3996,Z538,Z538⟩,Z1451,Z2251,Z3337⟩,⟨⟨(R u71 Z720 71),Z4122,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1598 32),(R Z2431 u112 112),Z3569⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z1034,Z1843,Z2797⟩,⟨⟨(R Z391 u41 41),(R Z3930 u53 53),(R Z391 u41 41),(R Z391 u41 41)⟩,Z1275,(R u56 (R u48 Z2019 48) 56),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z586,Z4018,Z586,Z586⟩,(R u32 Z1485 32),(R (R Z2299 u41 41) u46 46),Z3386⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4150,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u65 Z1670 65),Z2548,Z3619⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3865,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1071 6),Z1895,Z2846⟩,⟨⟨Z442,Z3952,Z442,Z442⟩,(R Z1321 u122 122),(R u121 (R u105 Z2107 105) 121),Z3231⟩,⟨⟨(R Z632 u69 69),Z4056,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1514,Z2372,Z3434⟩,⟨Z850,Z1715,Z2606,Z3658⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3882,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1110,(R u70 Z1947 70),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z487,Z3974,Z487,Z487⟩,(R u91 Z1405 91),(R Z2169 u122 122),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u70 Z677 70),Z4102,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1549,(R u48 Z2392 48),Z3491⟩,⟨Z896,Z1748,(R u84 Z2677 84),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z998 84),Z1798,(R u56 Z2766 56)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3916,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1163,(R u71 Z1997 71),(R Z3103 u123 123)⟩,⟨⟨(R Z553 u44 44),Z4002,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1456,Z2258,Z3352⟩,⟨⟨(R u71 Z727 71),(R Z4127 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 Z1610 32) u64 64),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,Z1849,Z2806⟩,⟨⟨(R u65 Z405 65),Z3936,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1291 u58 58),(R u56 (R u48 Z2028 48) 56),Z3199⟩,⟨⟨(R Z601 u5 5),Z4023,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1490,Z2304,Z3410⟩,⟨⟨(R u1 Z795 1),Z4155,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u105 (R u65 Z1681 65) 105),(R (R Z2563 u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3870,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),(R u6 Z1909 6),(R Z2853 u120 120)⟩,⟨⟨Z457,Z3958,Z457,Z457⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R Z3235 u64 64)⟩,⟨⟨(R u6 Z644 6),Z4061,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1526,(R Z2378 u112 112),Z3441⟩,⟨(R Z866 u20 20),Z1725,(R (R Z2618 u52 52) u59 59),Z3666⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3886,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1120 7),Z1952,(R u57 Z2927 57)⟩,⟨⟨(R Z500 u27 27),Z3978,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u84 Z1415 84),(R (R Z2192 u41 41) u44 44),Z3318⟩,⟨⟨(R u7 Z688 7),Z4107,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1572 91),Z2396,Z3505⟩,⟨(R u91 (R u84 Z926 84) 91),Z1754,Z2687,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z935 91),Z1769,Z2729⟩,⟨⟨(R u71 Z308 71),Z3899,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),(R u7 Z1968 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z516 91),Z3987,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1429,(R u105 Z2197 105),Z3324⟩,⟨⟨(R u7 Z700 7),Z4113,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1579 91),Z2420,Z3524⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3817,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u84 Z1003 84),(R (R Z1823 u44 44) u52 52),(R Z2778 u53 53)⟩,⟨⟨Z368,Z3921,Z368,Z368⟩,(R u57 Z1225 57),(R u71 Z2004 71),(R u57 Z3117 57)⟩,⟨⟨Z574,Z4009,Z574,Z574⟩,(R (R Z1477 u89 89) u125 125),Z2269,Z3375⟩,⟨⟨Z739,Z4134,Z739,Z739⟩,(R u1 Z1644 1),(R u57 Z2490 57),Z3603⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,(R Z1053 u69 69),(R (R Z1876 u5 5) u53 53),(R u56 Z2815 56)⟩,⟨⟨Z425,Z3941,Z425,Z425⟩,Z1306,(R u121 (R u105 Z2093 105) 121),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z616,Z4030,Z616,Z616⟩,(R u32 Z1496 32),(R u105 Z2313 105),Z3422⟩,⟨⟨(R u1 Z811 1),(R Z4161 u53 53),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1698,Z2583,Z3644⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3875,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R u6 Z1924 6),(R u56 Z2862 56)⟩,⟨⟨Z468,Z3965,Z468,Z468⟩,(R u32 Z1387 32),(R u105 Z2144 105),Z3247⟩,⟨⟨(R u70 Z664 70),Z4081,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1533 u96 96),(R u48 Z2384 48),Z3462⟩,⟨Z876,Z1736,(R (R Z2641 u113 113) u123 123),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z979 84),Z1778,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3903,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R u7 Z1976 7),Z3096⟩,⟨⟨Z528,Z3993,Z528,Z528⟩,Z1443,(R u105 Z2211 105),Z3331⟩,⟨⟨(R u7 Z706 7),(R Z4118 u53 53),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1592 32),Z2427,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3827,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1027 u5 5) u53 53),Z1834,Z2787⟩,⟨⟨(R u1 Z379 1),Z3927,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R u56 Z2014 56),Z3158⟩,⟨⟨Z578,Z4013,Z578,Z578⟩,(R u32 Z1482 32),Z2276,Z3382⟩,⟨⟨(R u32 Z751 32),Z4139,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1656 1),(R u57 Z2503 57),Z3615⟩⟩,⟨⟨⟨Z189,Z3862,Z189,Z189⟩,(R u6 Z1063 6),Z1886,Z2843⟩,⟨⟨Z434,Z3947,Z434,Z434⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2102 105) 121),Z3225⟩,⟨⟨Z625,Z4052,Z625,Z625⟩,Z1506,Z2361,Z3430⟩,⟨(R u65 Z830 65),Z1705,(R (R Z2592 u113 113) u122 122),Z3653⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3879,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u70 Z1941 70),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z474,(R Z3969 u53 53),Z474,Z474⟩,(R (R Z1399 u20 20) u27 27),(R u105 Z2150 105),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4087,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1538 32),(R u48 Z2388 48),Z3483⟩,⟨(R u84 Z884 84),Z1744,(R (R Z2646 u113 113) u123 123),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z987 84),Z1789,Z2753⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3911,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u71 Z1991 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z550 u44 44),Z3997,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1452,Z2252,Z3339⟩,⟨⟨(R u71 Z721 71),Z4123,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1599 32),(R Z2432 u112 112),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1035,Z1846,(R Z2802 u120 120)⟩,⟨⟨(R u65 Z396 65),Z3933,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1277,(R u48 Z2022 48),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z590,Z4020,Z590,Z590⟩,Z1486,(R (R Z2301 u41 41) u46 46),Z3388⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4151,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u65 Z1673 65),Z2551,Z3620⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3866,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1073 6),(R Z1900 u69 69),Z2847⟩,⟨⟨Z443,Z3955,Z443,Z443⟩,(R u91 Z1353 91),(R u121 (R u105 Z2109 105) 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z633,Z4057,Z633,Z633⟩,Z1516,Z2374,Z3436⟩,⟨Z852,Z1716,(R (R Z2615 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3883,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1113 7),(R u70 Z1949 70),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R Z495 u27 27),Z3975,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 (R u84 Z1409 84) 91),Z2170,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u70 Z679 70),Z4103,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1550,Z2393,Z3496⟩,⟨Z898,Z1749,Z2681,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z999 84),Z1799,(R u56 Z2767 56)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3917,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u56 (R u32 Z1172 32) 56),(R u71 Z1999 71),(R Z3104 u122 122)⟩,⟨⟨Z555,Z4003,Z555,Z555⟩,Z1457,Z2259,Z3353⟩,⟨⟨(R u71 Z729 71),Z4129,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 Z1611 32) u64 64),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1043,Z1850,(R u56 Z2811 56)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3937,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R Z1292 u58 58),Z2038,Z3200⟩,⟨⟨(R Z602 u5 5),Z4025,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1491,Z2306,Z3412⟩,⟨⟨(R u1 Z798 1),Z4156,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u105 (R u65 Z1684 65) 105),(R (R Z2565 u52 52) u58 58),Z3633⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3871,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1079,(R u6 Z1912 6),(R Z2854 u120 120)⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4062,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1528 u96 96),(R Z2379 u112 112),Z3443⟩,⟨(R Z868 u20 20),Z1727,(R (R Z2619 u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3895,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1124 7),Z1958,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u91 Z503 91),Z3979,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u84 Z1416 84),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3319⟩,⟨⟨(R u7 Z691 7),(R Z4108 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1573 91),Z2398,Z3517⟩,⟨(R u84 Z928 84),Z1758,(R u84 Z2688 84),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R u1 Z16 1),(R u1 Z16 1)⟩,Z937,Z1774,Z2730⟩,⟨⟨(R u71 Z309 71),Z3900,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1132,(R u7 Z1971 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u91 Z519 91),Z3988,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1431,(R u105 Z2198 105),Z3325⟩,⟨⟨(R u7 Z701 7),Z4114,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1584 u96 96),Z2422,Z3530⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3823,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1004,(R (R Z1824 u44 44) u52 52),Z2784⟩,⟨⟨(R u1 Z370 1),Z3922,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),Z2005,(R u57 Z3118 57)⟩,⟨⟨Z575,Z4010,Z575,Z575⟩,(R (R Z1479 u89 89) u125 125),(R Z2270 u112 112),Z3376⟩,⟨⟨(R u32 Z745 32),(R Z4135 u53 53),(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1647 1),(R u57 Z2496 57),Z3611⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1054 u69 69),Z1880,Z2823⟩,⟨⟨Z428,Z3942,Z428,Z428⟩,Z1309,(R u121 (R u105 Z2096 105) 121),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z618,Z4031,Z618,Z618⟩,(R u32 Z1497 32),(R u105 Z2315 105),Z3424⟩,⟨⟨Z814,Z4165,Z814,Z814⟩,Z1699,(R (R Z2588 u113 113) u122 122),Z3645⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3876,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R u70 Z1935 70),(R u56 Z2863 56)⟩,⟨⟨Z469,Z3966,Z469,Z469⟩,(R u32 Z1388 32),(R u105 Z2145 105),Z3257⟩,⟨⟨(R u70 Z667 70),Z4083,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1534,(R u48 Z2385 48),Z3467⟩,⟨Z878,Z1741,(R (R Z2642 u113 113) u123 123),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z980 84),Z1780,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3904,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u7 Z1977 7),Z3097⟩,⟨⟨Z529,Z3994,Z529,Z529⟩,Z1449,Z2214,Z3333⟩,⟨⟨Z709,Z4120,Z709,Z709⟩,(R u32 Z1593 32),(R Z2429 u112 112),Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3828,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1028 u5 5) u53 53),Z1837,Z2788⟩,⟨⟨(R u1 Z382 1),Z3928,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1272,(R u48 Z2016 48),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z579,Z4014,Z579,Z579⟩,(R u32 Z1483 32),(R (R Z2297 u41 41) u46 46),Z3384⟩,⟨⟨(R u48 Z752 48),Z4147,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u1 Z1659 1),Z2541,Z3616⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3863,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1067 6),Z1890,Z2844⟩,⟨⟨Z437,Z3948,Z437,Z437⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2104 105) 121),Z3226⟩,⟨⟨(R Z627 u69 69),Z4053,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1512,Z2363,Z3432⟩,⟨(R (R Z840 u89 89) u113 113),Z1707,(R Z2593 u122 122),Z3654⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3880,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u70 Z1944 70),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z478,(R Z3970 u53 53),Z478,Z478⟩,(R u91 (R u84 Z1403 84) 91),Z2156,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4088,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1543 32),(R u48 Z2389 48),Z3488⟩,⟨(R u84 Z886 84),Z1745,Z2675,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z992 84),Z1794,(R u56 Z2764 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3912,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u71 Z1993 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z551 u44 44),Z3998,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1453,Z2253,Z3341⟩,⟨⟨(R u71 Z723 71),Z4125,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1604 32),(R Z2433 u112 112),Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1037,Z1847,(R Z2803 u120 120)⟩,⟨⟨(R u65 Z399 65),Z3934,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1283,(R u56 Z2023 56),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z596,Z4021,Z596,Z596⟩,Z1487,(R Z2302 u41 41),Z3390⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4152,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u105 (R u65 Z1675 65) 105),Z2560,Z3625⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3867,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1074 6),(R Z1901 u69 69),Z2849⟩,⟨⟨Z450,Z3956,Z450,Z450⟩,(R u91 Z1365 91),(R u105 Z2112 105),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u6 Z638 6),(R Z4058 u53 53),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1517,(R Z2376 u112 112),Z3437⟩,⟨Z854,Z1721,(R (R Z2616 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3884,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R u70 Z1950 70),(R u57 Z2923 57)⟩,⟨⟨Z496,Z3976,Z496,Z496⟩,(R u91 (R u84 Z1410 84) 91),Z2188,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z682,Z4104,Z682,Z682⟩,(R Z1560 u27 27),Z2394,Z3498⟩,⟨Z911,Z1751,(R u84 Z2682 84),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1000 84),Z1800,(R u56 Z2768 56)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3918,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u56 (R u32 Z1178 32) 56),(R u71 Z2000 71),(R u57 Z3106 57)⟩,⟨⟨Z560,Z4004,Z560,Z560⟩,Z1462,Z2263,Z3359⟩,⟨⟨(R u71 Z730 71),Z4130,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 Z1612 32) u64 64),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1045,Z1851,(R u56 Z2812 56)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3938,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1293 u58 58),(R (R Z2061 u112 112) u120 120),Z3204⟩,⟨⟨Z609,Z4026,Z609,Z609⟩,(R u32 Z1492 32),(R u105 Z2307 105),Z3413⟩,⟨⟨(R u1 Z800 1),Z4157,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1693,(R (R Z2567 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3872,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),(R u6 Z1915 6),(R Z2855 u120 120)⟩,⟨⟨Z460,Z3960,Z460,Z460⟩,(R (R u91 Z1373 91) u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3237 u59 59)⟩,⟨⟨(R u6 Z650 6),Z4078,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1529 u96 96),(R Z2381 u112 112),Z3445⟩,⟨(R u84 Z872 84),Z1730,Z2626,Z3707⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3896,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1126 7),(R u7 Z1962 7),Z3052⟩,⟨⟨(R u91 Z506 91),Z3980,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1417,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3320⟩,⟨⟨(R u7 Z694 7),Z4110,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1575,Z2399,Z3519⟩,⟨(R u91 (R u84 Z929 84) 91),Z1760,(R u84 Z2689 84),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467308 ok2467308)
